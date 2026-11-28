"""Main canonical ref.test/ref.cast, supplied only as binary modules.

Run with the production executable, or --reference /path/to/pinned/wasm.exe.
The same script and assertions run on both; no GC text assembler is used.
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


def section(kind, payload):
    return bytes([kind]) + leb(len(payload)) + payload


def vector(items):
    return leb(len(items)) + b"".join(items)


def name(s):
    b = s.encode("ascii")
    return leb(len(b)) + b


def module(body, groups=(), helpers=()):
    # Each explicit rec group is one entry in the type-section vector.
    # Helpers' function types occupy the last len(helpers) flattened entries.
    count = sum(g[1] if g[0] == 0x4e else 1 for g in groups)
    binary = bytes.fromhex("0061736d01000000")
    binary += section(1, vector([*groups, bytes.fromhex("6000017f")]))
    functions = [leb(count - len(helpers) + i) for i in range(len(helpers))]
    binary += section(3, vector([*functions, leb(count)]))
    exports = [name("main") + b"\x00" + leb(len(helpers))]
    exports += [name(f"f{i}") + b"\x00" + leb(i) for i in range(len(helpers))]
    binary += section(7, vector(exports))
    bodies = [b"\x00" + code + b"\x0b" for code in [*helpers, body]]
    return binary + section(10, vector([leb(len(b)) + b for b in bodies]))


def quoted(binary):
    return '"' + "".join(f"\\{b:02x}" for b in binary) + '"'


commands = []
cases = []


def case(label, body, result=None, trap=False, invalid=False, malformed=False,
         groups=(), helpers=(), error="type mismatch"):
    b = module(bytes.fromhex(body), groups, helpers)
    cases.append(label)
    if invalid or malformed:
        kind = "assert_malformed" if malformed else "assert_invalid"
        commands.append(f'({kind} (module binary {quoted(b)}) "{error}")')
        return
    commands.append(f"(module binary {quoted(b)})")
    if trap:
        message = "unreachable executed" if body.startswith("00") else "cast failure"
        commands.append(f'(assert_trap (invoke "main") "{message}")')
    else:
        commands.append(f'(assert_return (invoke "main") (i32.const {result}))')


for target, heap in [("any", "6e"), ("eq", "6d"), ("i31", "6c"),
                     ("struct", "6b"), ("array", "6a"), ("none", "71")]:
    for nullable, opcode in [(False, "14"), (True, "15")]:
        case(f"i31_test_{target}_{nullable}", "417ffb1cfb" + opcode + heap,
             int(target in ("any", "eq", "i31")))
        case(f"null_test_{target}_{nullable}", "d06efb" + opcode + heap,
             int(nullable))
    case(f"i31_cast_{target}", "417ffb1cfb16" + heap + "1a412a",
         42, trap=target not in ("any", "eq", "i31"))
    case(f"null_cast_nullable_{target}", "d06efb17" + heap + "d1", 1)
    case(f"null_cast_nonnullable_{target}", "d06efb16" + heap + "1a4100", trap=True)

for root, bottom in [("70", "73"), ("6f", "72")]:
    for target in [root, bottom]:
        case(f"hierarchy_null_test_{target}", "d0" + root + "fb15" + target, 1)
        case(f"hierarchy_null_test_nonnull_{target}", "d0" + root + "fb14" + target, 0)
        case(f"hierarchy_null_cast_{target}", "d0" + root + "fb17" + target + "d1", 1)
        case(f"hierarchy_null_cast_nonnull_{target}",
             "d0" + root + "fb16" + target + "1a4100", trap=True)

for instruction in ["fb146c", "fb156c", "fb166c", "fb176c"]:
    case("missing_operand_" + instruction, instruction, invalid=True)
    case("numeric_operand_" + instruction, "4100" + instruction, invalid=True)
    case("wrong_hierarchy_" + instruction, "d070" + instruction, invalid=True)
    suffix = "" if instruction[2:4] in ("14", "15") else "d1"
    case("unreachable_" + instruction, "00" + instruction + suffix, trap=True)

case("padded_test_opcode", "4101fb1cfb94006c", 1)
case("padded_cast_opcode", "4101fb1cfb96006cfb1d", 1)
case("truncated_test_heap", "d06efb14", malformed=True,
     error="unexpected end of section or function")
case("overflow_cast_subopcode", "d06efb96808080106c", malformed=True,
     error="integer too large")
case("out_of_bounds_test_type", "d070fb1401", invalid=True, error="unknown type")
case("out_of_bounds_cast_type", "d070fb1601d1", invalid=True, error="unknown type")
case("reference_type_not_heap_immediate", "d06efb14636c", malformed=True,
     error="malformed heap type")

group = bytes.fromhex("4e025f00600000")
for opcode in ["14", "15"]:
    case("canonical_function_test_" + opcode, "d200fb" + opcode + "01", 1,
         groups=(group,), helpers=(b"",))
for opcode in ["16", "17"]:
    case("canonical_function_cast_" + opcode, "d200fb" + opcode + "01d1", 0,
         groups=(group,), helpers=(b"",))
case("function_wrong_struct_test", "d06efb1400", 0, groups=(group,))
case("struct_null_indexed_cast", "d06efb1700d1", 1, groups=(group,))
case("indexed_struct_wrong_hierarchy", "d070fb1400", invalid=True, groups=(group,))
case("function_null_indexed_test", "d070fb1501", 1, groups=(group,))
case("function_null_nonnullable_cast", "d070fb16011a4100", trap=True, groups=(group,))
other_group = bytes.fromhex("4e025e7f00600000")
case("identical_group_projection_test", "d200fb1401", 1,
     groups=(group, group), helpers=(b"",))
case("identical_group_projection_cast", "d200fb1601d1", 0,
     groups=(group, group), helpers=(b"",))
case("different_group_same_expansion_test", "d200fb1401", 0,
     groups=(group, other_group), helpers=(b"",))
case("different_group_same_expansion_cast", "d200fb16011a4100", trap=True,
     groups=(group, other_group), helpers=(b"",))
case("cast_i31_value_get_s", "417ffb1cfb166cfb1d", -1)
case("cast_i31_value_get_u", "417ffb1cfb176cfb1e", 2147483647)


def producer():
    binary = bytes.fromhex("0061736d01000000")
    binary += section(1, vector([group]))
    binary += section(3, vector([b"\x01"]))
    binary += section(6, vector([bytes.fromhex("7000d2000b")]))
    binary += section(7, vector([name("f") + bytes.fromhex("0000"),
                                 name("g") + bytes.fromhex("0300")]))
    return binary + section(10, vector([bytes.fromhex("02000b")]))


def consumer(recgroup, body):
    binary = bytes.fromhex("0061736d01000000")
    binary += section(1, vector([recgroup, bytes.fromhex("6000017f")]))
    binary += section(2, vector([name("p") + name("g") + bytes.fromhex("037000")]))
    binary += section(3, vector([b"\x02"]))
    binary += section(7, vector([name("main") + bytes.fromhex("0000")]))
    function = b"\x00" + bytes.fromhex(body) + b"\x0b"
    return binary + section(10, vector([leb(len(function)) + function]))


for target_group, matches in [(group, True), (other_group, False)]:
    for cast in [False, True]:
        cases.append(f"cross_instance_{matches}_{cast}")
        commands += [f"(module binary {quoted(producer())})", '(register "p")']
        body = "2300" + ("fb1601d1" if cast else "fb1401")
        commands.append(f"(module binary {quoted(consumer(target_group, body))})")
        if cast and not matches:
            commands.append('(assert_trap (invoke "main") "cast failure")')
        else:
            expected_result = 0 if cast else int(matches)
            commands.append(f'(assert_return (invoke "main") (i32.const {expected_result}))')

script = "\n".join(commands) + "\n"
if len(sys.argv) == 3 and sys.argv[1] == "--emit":
    pathlib.Path(sys.argv[2]).write_text(script)
    sys.exit(0)
reference = len(sys.argv) == 3 and sys.argv[1] == "--reference"
exe = str(pathlib.Path(sys.argv[2] if reference else sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    path = pathlib.Path(directory) / "gc_cast.wast"
    path.write_text(script)
    run = subprocess.run([exe, str(path)] if reference else [exe, "--wast", str(path)],
                         capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", run.stdout + run.stderr)
    expected = len(commands)
    if run.returncode != 0 or (not reference and not re.search(
            rf"Result:\s+{expected}/{expected}\b", output)):
        raise AssertionError(f"exit {run.returncode}: {output!r}")
print(f"GC canonical cast binary regressions: {len(cases)}/{len(cases)} "
      f"({len(commands)}/{len(commands)} commands)")
