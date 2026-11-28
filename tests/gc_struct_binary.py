"""Main certified struct allocation from literal binaries, also run on Core 3.0.

Field payload inspection is additionally exercised by gc_extraction_tests.ml.
This gate does not claim struct.get/set or allocating-constant support.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


def leb(n):
    result = bytearray()
    while n >= 128:
        result.append((n & 127) | 128)
        n >>= 7
    return bytes(result + bytes([n]))


def signed_leb(n):
    result = bytearray()
    while True:
        low = n & 127
        n >>= 7
        if (n == 0 and low < 64) or (n == -1 and low >= 64):
            return bytes(result + bytes([low]))
        result.append(low | 128)


def section(kind, contents):
    return bytes([kind]) + leb(len(contents)) + contents


def module(types, body, count=1):
    binary = bytes.fromhex("0061736d01000000")
    binary += section(1, leb(count + 1) + bytes.fromhex(types) + bytes.fromhex("6000017f"))
    binary += section(3, b"\x01" + leb(count))
    binary += section(7, bytes.fromhex("01046d61696e0000"))
    function = b"\x00" + body + b"\x0b"
    return binary + section(10, b"\x01" + leb(len(function)) + function)


def quoted(binary):
    return '"' + "".join(f"\\{b:02x}" for b in binary) + '"'


commands = []
cases = []


def case(label, types, body, result=1, invalid=False, malformed=False,
         count=1, error="type mismatch", trap=False):
    binary = module(types, bytes.fromhex(body), count)
    cases.append(label)
    if invalid or malformed:
        kind = "assert_invalid" if invalid else "assert_malformed"
        commands.append(f'({kind} (module binary {quoted(binary)}) "{error}")')
    else:
        commands.append(f"(module binary {quoted(binary)})")
        if trap:
            commands.append('(assert_trap (invoke "main") "unreachable executed")')
        else:
            commands.append(f'(assert_return (invoke "main") (i32.const {result}))')


for opcode in ["00", "01"]:
    for target, expected in [("6e", 1), ("6d", 1), ("6b", 1), ("6a", 0),
                             ("6c", 0), ("71", 0), ("00", 1)]:
        case("empty_struct_" + opcode + "_" + target,
             "5f00", "fb" + opcode + "00fb14" + target, expected)
    case("empty_struct_nonnull_" + opcode, "5f00", "fb" + opcode + "00d1", 0)

for storage, value in [
    ("7f", "417f"), ("7e", "427f"),
    ("7d", "430000803f"), ("7c", "44000000000000f03f"),
    ("78", "417f"), ("77", "41818004"), ("6c", "4101fb1c"),
    ("6b", "d06b"), ("6300", "d000"),
]:
    for mutable in ["00", "01"]:
        types = "5f01" + storage + mutable
        case("new_" + storage + "_" + mutable, types, value + "fb0000fb146b")
        case("default_" + storage + "_" + mutable, types, "fb0100fb146b")

# A non-null i31 field can be explicitly initialized, but not defaulted.
case("nonnull_i31_field", "5f01646c00", "417ffb1cfb0000fb146b")
case("nonnull_i31_default_rejected", "5f01646c00", "fb0100fb146b",
     invalid=True, error="field type is not defaultable")
# A real GC reference is stored in a second allocated object's non-null field.
case("nested_struct_field", "5f005f01640000", "fb0000fb0001fb146b", count=2)
for mutable in ["00", "01"]:
    case("nonnull_value_in_nullable_indexed_field_" + mutable,
         "5f005f016300" + mutable, "fb0000fb0001fb146b", count=2)
case("mixed_per_field_nullability", "5f005f046300016c006300007f01",
     "fb00004101fb1cd000412afb0001fb146b", count=2)
case("nested_nondefaultable", "5f005f01640000", "fb0101fb146b",
     count=2, invalid=True, error="field type is not defaultable")

for value in [-2147483648, -65537, -1, 0, 127, 128, 255, 256, 32767, 32768, 65535, 65536]:
    body = (b"\x41" + signed_leb(value) + b"\x41" + signed_leb(value) +
            bytes.fromhex("fb0000fb146b")).hex()
    case(f"packed_i8_i16_{value}", "5f0278017701", body)

case("mixed_fields_in_declaration_order", "5f047f007e0178016b00",
     "4107420841ff01d06bfb0000fb146b")
case("missing_field", "5f017f00", "fb0000fb146b", invalid=True)
case("wrong_field_value", "5f017f00", "4201fb0000fb146b", invalid=True)
case("missing_second_field", "5f027f007e00", "4101fb0000fb146b", invalid=True)
case("swapped_field_values", "5f027f007e00", "42014101fb0000fb146b", invalid=True)
case("numeric_initializer_for_reference", "5f016b00", "4101fb0000fb146b", invalid=True)
case("wrong_composite_new", "600000", "fb0000fb146b",
     invalid=True, error="non-structure type")
case("wrong_composite_default", "600000", "fb0100fb146b",
     invalid=True, error="non-structure type")
case("unknown_new_type", "5f00", "fb0002fb146b", invalid=True, error="unknown type")
case("unknown_default_type", "5f00", "fb0102fb146b", invalid=True, error="unknown type")
case("unreachable_new_stack", "5f017f00", "00fb0000fb146b", trap=True)
case("padded_new_subopcode_and_index", "5f00", "fb80008000fb146b")
case("padded_default_subopcode_and_index", "5f00", "fb81008000fb146b")
case("overflow_new_index", "5f00", "fb008080808010fb146b",
     malformed=True, error="integer too large")

script = "\n".join(commands) + "\n"
if len(sys.argv) == 3 and sys.argv[1] == "--emit":
    pathlib.Path(sys.argv[2]).write_text(script)
    sys.exit(0)
reference = len(sys.argv) == 3 and sys.argv[1] == "--reference"
exe = str(pathlib.Path(sys.argv[2] if reference else sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    path = pathlib.Path(directory) / "gc_struct_allocation.wast"
    path.write_text(script)
    run = subprocess.run([exe, str(path)] if reference else [exe, "--wast", str(path)],
                         capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", run.stdout + run.stderr)
    count = len(commands)
    if run.returncode != 0 or (not reference and
                              not re.search(rf"Result:\s+{count}/{count}\b", output)):
        raise AssertionError(f"exit {run.returncode}: {output!r}")
print(f"GC struct allocation binary regressions: {len(cases)}/{len(cases)} "
      f"({len(commands)}/{len(commands)} commands)")
