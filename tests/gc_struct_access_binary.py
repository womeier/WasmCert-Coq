"""Actual fb02--fb05 binary execution and validation, shared with Core 3.0."""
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


def binary(types, body, count, locals_):
    result = bytes.fromhex("0061736d01000000")
    result += section(1, leb(count + 1) + bytes.fromhex(types + "6000017f"))
    result += section(3, b"\x01" + leb(count))
    result += section(7, bytes.fromhex("01046d61696e0000"))
    function = bytes.fromhex(locals_) + body + b"\x0b"
    return result + section(10, b"\x01" + leb(len(function)) + function)


commands = []
cases = []


def case(label, types, body, expected=1, *, count=1, locals_="00",
         invalid=False, malformed=False, trap=False, error="type mismatch"):
    cases.append(label)
    data = binary(types, bytes.fromhex(body), count, locals_)
    quoted = '"' + "".join(f"\\{byte:02x}" for byte in data) + '"'
    if invalid or malformed:
        assertion = "assert_invalid" if invalid else "assert_malformed"
        commands.append(f'({assertion} (module binary {quoted}) "{error}")')
    else:
        commands.append(f"(module binary {quoted})")
        if trap:
            commands.append('(assert_trap (invoke "main") "null structure reference")')
        else:
            commands.append(f'(assert_return (invoke "main") (i32.const {expected}))')


boundaries = [-2147483648, -65537, -32769, -32768, -129, -128, -1,
              0, 127, 128, 255, 256, 32767, 32768, 65535, 65536, 2147483647]
for storage, width in [("78", 256), ("77", 65536)]:
    for opcode, signed in [("03", True), ("04", False)]:
        for value in boundaries:
            low = value % width
            expected = low - width if signed and low >= width // 2 else low
            operand = (b"\x41" + signed_leb(value)).hex()
            case(f"new_read_{storage}_{opcode}_{value}", "5f01" + storage + "00",
                 operand + "fb0000fb" + opcode + "0000", expected)
            # Keep the object in a nullable local using an explicit cast:
            # old general local matching is not broadened by field matching.
            setup = "fb0100fb17002100"
            case(f"set_read_{storage}_{opcode}_{value}", "5f01" + storage + "01",
                 setup + "2000" + operand + "fb0500002000fb" + opcode + "0000",
                 expected, locals_="01016300")

case("ordinary_i32", "5f017f00", "412afb0000fb020000", 42)
case("ordinary_i64", "5f017e00", "422afb0000fb020000a7", 42)
case("ordinary_f32", "5f017d00", "430000803ffb0000fb020000bc", 1065353216)
case("ordinary_f64", "5f017c00", "44000000000000f03ffb0000fb020000bda7", 0)
case("ordinary_nullable_i31", "5f016c00", "412afb1cfb0000fb020000fb1e", 42)
case("default_nullable_reference_read", "5f016b00", "fb0100fb020000d1")
case("set_nullable_i31_from_nonnull", "5f016c01",
     "fb0100fb170021002000412afb1cfb0500002000fb020000fb1e",
     42, locals_="01016300")
case("set_i32", "5f017f01",
     "fb0100fb170021002000417ffb0500002000fb020000", -1, locals_="01016300")

# Child has a strict canonical supertype and an additional field. Cast to the
# parent before access: raw canonical ID equality would reject these cases.
parent = "50005f027f007801"
child = "4f01005f037f0078017e00"
case("inherited_plain_field", parent + child,
     "412a417f4200fb0001fb1600fb020000", 42, count=2)
case("inherited_packed_field", parent + child,
     "412a417f4200fb0001fb1600fb030001", -1, count=2)
case("inherited_mutation_preserves_other_fields", parent + child,
     "412a41004200fb0001fb170021002000417ffb0500012000fb020000",
     42, count=2, locals_="01016300")
case("inherited_mutation_read", parent + child,
     "412a41004200fb0001fb170021002000417ffb0500012000fb040001",
     255, count=2, locals_="01016300")
case("inherited_mutation_preserves_canonical_child_identity", parent + child,
     "412a41004200fb0001fb170021002000417ffb0500012000fb1401",
     count=2, locals_="01016300")
case("equal_canonical_groups_distinct_source_indices", "5f0178015f017801",
     "417ffb0001fb1600fb030000", -1, count=2)
case("immutable_covariant_reference_field", "50005f016e004f01005f016c00",
     "412afb1cfb0001fb1600fb020000fb146c", count=2)
case("indexed_reference_field_roundtrip", "5f005f01630001",
     "fb0000fb0001fb020100fb1400", count=2)

for storage, opcode in [("7f", "02"), ("78", "03"), ("78", "04"), ("77", "03"), ("77", "04")]:
    case(f"null_read_{storage}_{opcode}", "5f01" + storage + "00",
         "d000fb" + opcode + "0000", trap=True)
for storage in ["7f", "78", "77"]:
    case("null_set_" + storage, "5f01" + storage + "01",
         "d0004100fb0500004101", trap=True)

case("read_field_order", "5f027f007f00", "410b4116fb0000fb020001", 22)
case("default_packed_read", "5f017801", "fb0100fb040000", 0)
case("padded_get_subopcode_type_field", "5f017f00",
     "412afb0000fb820080008000", 42)
case("padded_set_subopcode_type_field", "5f017f01",
     "fb0100fb170021002000412afb8500800080002000fb020000",
     42, locals_="01016300")

case("immutable_set_rejected", "5f017f00", "d0004100fb0500004101",
     invalid=True, error="field is immutable")
for opcode in ["02", "03", "04", "05"]:
    prefix = "d0004100" if opcode == "05" else "d000"
    storage = "78" if opcode in ["03", "04"] else "7f"
    suffix = "4101" if opcode == "05" else ""
    case("field_out_of_bounds_" + opcode, "5f01" + storage + "01",
         prefix + "fb" + opcode + "0001" + suffix, invalid=True, error="unknown field")
    case("type_out_of_bounds_" + opcode, "5f01" + storage + "01",
         prefix + "fb" + opcode + "0200" + suffix, invalid=True, error="unknown type")
    case("wrong_composite_kind_" + opcode, "600000",
         prefix + "fb" + opcode + "0000" + suffix, invalid=True,
         error="non-structure type")
for storage in ["78", "77"]:
    case("packed_plain_get_rejected_" + storage, "5f01" + storage + "00",
         "d000fb020000", invalid=True, error="field is packed")
for opcode in ["03", "04"]:
    case("unpacked_signed_get_rejected_" + opcode, "5f017f00",
         "d000fb" + opcode + "0000", invalid=True, error="field is unpacked")
case("missing_get_operand", "5f017f00", "fb020000", invalid=True)
case("numeric_get_operand", "5f017f00", "4100fb020000", invalid=True)
case("wrong_heap_get_operand", "5f017f00", "d06cfb020000", invalid=True)
case("missing_set_value", "5f017f01", "d000fb0500004101", invalid=True)
case("wrong_set_value_type", "5f017f01", "d0004200fb0500004101", invalid=True)
case("numeric_set_reference", "5f017f01", "41004100fb0500004101", invalid=True)
case("empty_struct_has_no_get_field", "5f00", "d000fb020000",
     invalid=True, error="unknown field")
case("empty_struct_has_no_set_field", "5f00", "d0004100fb0500004101",
     invalid=True, error="unknown field")
case("get_field_u32_overflow", "5f017f00", "d000fb02008080808010",
     malformed=True, error="integer too large")
case("set_field_u32_overflow", "5f017f01", "d0004100fb050080808080104101",
     malformed=True, error="integer too large")

script = "\n".join(commands) + "\n"
if len(sys.argv) == 3 and sys.argv[1] == "--emit":
    pathlib.Path(sys.argv[2]).write_text(script)
    sys.exit(0)
reference = len(sys.argv) == 3 and sys.argv[1] == "--reference"
exe = str(pathlib.Path(sys.argv[2] if reference else sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    path = pathlib.Path(directory) / "gc_struct_access.wast"
    path.write_text(script)
    run = subprocess.run([exe, str(path)] if reference else [exe, "--wast", str(path)],
                         capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", run.stdout + run.stderr)
    count = len(commands)
    if run.returncode != 0 or (not reference and
                              not re.search(rf"Result:\s+{count}/{count}\b", output)):
        raise AssertionError(f"exit {run.returncode}: {output!r}")
print(f"GC struct access binary regressions: {len(cases)}/{len(cases)} "
      f"({len(commands)}/{len(commands)} commands)")
