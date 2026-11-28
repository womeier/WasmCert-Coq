"""Actual main sequential initialization with heap-allocating GC constants.

Run unchanged on production and the pinned Core 3.0 reference. Valid cases,
including nullable globals/table aliases, must remain enabled during migration.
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


def module(types, globals_, main, *, count=1, tables="", elements="", start=None):
    types += "6000017f" + ("600000" if start is not None else "")
    result = bytes.fromhex("0061736d01000000")
    result += section(1, leb(count + 1 + (start is not None)) + bytes.fromhex(types))
    result += section(3, bytes([1 + (start is not None)]) + leb(count) +
                      (leb(count + 1) if start is not None else b""))
    if tables:
        result += section(4, bytes.fromhex(tables))
    if globals_:
        result += section(6, leb(len(globals_)) +
                          b"".join(bytes.fromhex(g) + b"\x0b" for g in globals_))
    result += section(7, bytes.fromhex("01046d61696e0000"))
    if start is not None:
        result += section(8, b"\x01")
    if elements:
        result += section(9, bytes.fromhex(elements))
    functions = [main] + ([] if start is None else [start])
    bodies = [b"\x00" + bytes.fromhex(body) + b"\x0b" for body in functions]
    return result + section(10, leb(len(bodies)) +
                            b"".join(leb(len(body)) + body for body in bodies))


commands = []
cases = []


def case(label, types, globals_, main="4101", expected=1, *,
         invalid=False, error="type mismatch", **kwargs):
    cases.append(label)
    data = module(types, globals_, main, **kwargs)
    quoted = '"' + "".join(f"\\{byte:02x}" for byte in data) + '"'
    if invalid:
        commands.append(f'(assert_invalid (module binary {quoted}) "{error}")')
    else:
        commands.append(f"(module binary {quoted})")
        commands.append(f'(assert_return (invoke "main") (i32.const {expected}))')


for storage, width in [("78", 256), ("77", 65536)]:
    for value in [-2147483648, -65537, -1, 0, 127, 128, 255, 256, 32767, 32768, 65535, 65536]:
        operand = (b"\x41" + signed_leb(value)).hex()
        case(f"packed_allocating_global_{storage}_{value}", "5f01" + storage + "01",
             ["640000" + operand + "fb0000"], "2300fb040000", value % width)
case("default_struct_global", "5f017f01", ["640000fb0100"], "2300fb020000", 0)
case("nonnull_global_alias_is_shared", "5f017f01",
     ["6400004107fb0000", "6400002300"],
     "2301412afb0500002300fb020000", 42)
case("third_global_sees_second_alias", "5f017f01",
     ["6400004107fb0000", "6400002300", "6400002301"],
     "2302412afb0500002300fb020000", 42)
case("independent_allocations_do_not_alias", "5f017f01",
     ["640000fb0100", "640000fb0100"],
     "2301412afb0500002300fb020000", 0)
case("nested_reference_from_previous_global", "5f005f01630000",
     ["640000fb0000", "6401002300fb0001"], "2301fb020100fb1400", count=2)
case("nonnull_i31_into_nullable_constant_field", "5f016c00",
     ["640000412afb1cfb0000"], "2300fb020000fb1e", 42)
case("registered_function_reference_in_struct_global", "5f017000",
     ["640000d200fb0000"], "2300fb020000d1", 0)
case("canonical_equal_group_ids_at_distinct_indices", "5f005f00",
     ["640100fb0001"], "2300fb1400", count=2)
case("null_default_reference_field", "5f01630000",
     ["640000fb0100"], "2300fb020000d1")
case("start_mutates_allocated_global", "5f017f01",
     ["640000fb0100"], "2300fb020000", 42,
     start="2300412afb050000")
case("passive_element_allocations_after_globals", "5f017f01",
     ["6400004107fb0000"], "2300fb020000", 7,
     elements="010564000323000b4108fb00000bfb01000b")

# These cases require initializer result nullability refinement, not nullable
# declaration covariance or pretending that a pure evaluator allocates.
case("nonnull_constructor_to_nullable_global", "5f017f01",
     ["6300004107fb0000"], "2300fb020000", 7)
case("nonnull_predecessor_to_nullable_global", "5f017f01",
     ["6400004107fb0000", "6300002300"],
     "2301412afb0500002300fb020000", 42)
case("active_table_aliases_allocated_global", "5f017f01",
     ["6400004107fb0000"], "41002500412afb0500002300fb020000", 42,
     tables="0163000001", elements="01060041000b63000123000b")
case("active_table_allocates_fresh_object", "5f017f01", [],
     "41002500fb020000", 9,
     tables="0163000001", elements="01060041000b6300014109fb00000b")
case("combined_heap_inspection_fixture", "5f017f01",
     ["6400004107fb0000", "6300002300", "640000fb0100"],
     "2301412afb0500002300fb020000", 42,
     tables="0163000002",
     elements="020564000323000b4108fb00000bfb01000b"
              "060041000b63000223000b4109fb00000b")

case("struct_get_not_constant", "5f017f00",
     ["7f004107fb0000fb020000"], invalid=True, error="constant expression required")
case("struct_set_not_constant", "5f017f01",
     ["7f00fb01004100fb0500004101"], invalid=True, error="constant expression required")
case("ref_test_not_constant", "5f00",
     ["7f00fb0000fb146b"], invalid=True, error="constant expression required")
case("ref_cast_not_constant", "5f00",
     ["640000fb0000fb1600"], invalid=True, error="constant expression required")
case("self_global_reference_rejected", "5f00",
     ["6400002300"], invalid=True, error="unknown global")
case("forward_global_reference_rejected", "5f00",
     ["6400002301", "640000fb0000"], invalid=True, error="unknown global")
case("mutable_predecessor_not_constant", "5f00",
     ["640001fb0000", "6400002300"], invalid=True, error="constant expression required")
case("nonnull_field_not_defaultable", "5f01640000",
     ["640000fb0100"], invalid=True, error="field type is not defaultable")
case("wrong_constructor_kind", "600000",
     ["640000fb0000"], invalid=True, error="non-structure type")
case("constructor_field_type_mismatch", "5f017f00",
     ["6400004200fb0000"], invalid=True)

script = "\n".join(commands) + "\n"
if len(sys.argv) == 3 and sys.argv[1] == "--emit":
    pathlib.Path(sys.argv[2]).write_text(script)
    sys.exit(0)
reference = len(sys.argv) == 3 and sys.argv[1] == "--reference"
exe = str(pathlib.Path(sys.argv[2] if reference else sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    path = pathlib.Path(directory) / "gc_allocating_constants.wast"
    path.write_text(script)
    run = subprocess.run([exe, str(path)] if reference else [exe, "--wast", str(path)],
                         capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", run.stdout + run.stderr)
    count = len(commands)
    if run.returncode != 0 or (not reference and
                              not re.search(rf"Result:\s+{count}/{count}\b", output)):
        raise AssertionError(f"exit {run.returncode}: {output!r}")
print(f"GC allocating constant binary regressions: {len(cases)}/{len(cases)} "
      f"({len(commands)}/{len(commands)} commands)")
