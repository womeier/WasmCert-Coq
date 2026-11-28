"""Binary-only definitions/instances and faithful any-null script matching.

Selectively reused from published 64533de; no text-module parser extension.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


def vec(xs):
    return bytes([len(xs)]) + b"".join(xs)


def sec(tag, payload):
    assert len(payload) < 128
    return bytes([tag, len(payload)]) + payload


magic = b"\x00asm\x01\x00\x00\x00"
counter = (
    magic + sec(1, b"\x01\x60\x00\x01\x7f") + sec(3, b"\x02\x00\x00")
    + sec(6, b"\x01\x7f\x01\x41\x00\x0b")
    + sec(7, b"\x02\x03get\x00\x00\x04bump\x00\x01")
    + sec(10, vec([b"\x04\x00\x23\x00\x0b",
                   b"\x0b\x00\x23\x00\x41\x01\x6a\x24\x00\x23\x00\x0b"])))
trapping = (magic + sec(1, b"\x01\x60\x00\x00") + sec(3, b"\x01\x00")
            + sec(8, b"\x00") + sec(10, b"\x01\x03\x00\x00\x0b"))
unlinkable = magic + sec(1, b"\x01\x60\x00\x00") + sec(2, b"\x01\x06absent\x01f\x00\x00")
invalid = magic + sec(3, b"\x01\x00") + sec(10, b"\x01\x02\x00\x0b")
null_results = (
    magic
    + sec(1, vec([b"\x60\x00\x01\x70", b"\x60\x00\x01\x6f", b"\x60\x00\x02\x7f\x70"]))
    + sec(3, b"\x04\x00\x01\x00\x02")
    + sec(7, vec([b"\x02nf\x00\x00", b"\x02ne\x00\x01",
                  b"\x01f\x00\x02", b"\x03mix\x00\x03"]))
    + sec(9, b"\x01\x03\x00\x01\x00")
    + sec(10, vec([b"\x04\x00\xd0\x70\x0b", b"\x04\x00\xd0\x6f\x0b",
                   b"\x04\x00\xd2\x00\x0b", b"\x06\x00\x41\x01\xd0\x70\x0b"])))


def module(data, prefix=""):
    return f'(module {prefix}binary "' + "".join(f"\\{b:02x}" for b in data) + '")'


def expect(target, operation, value):
    return f'(assert_return (invoke {target}"{operation}") (i32.const {value}))'


positive = [
    module(counter, "$initial "), expect("$initial ", "bump", 1),
    module(trapping, "definition $T "), module(unlinkable, "definition $U "),
    expect("", "get", 1), module(counter, "definition $D "),
    "(module instance $A $D)", "(module instance $B $D)",
    expect("$A ", "bump", 1), expect("$A ", "get", 1), expect("$B ", "get", 0),
    '(register "B" $B)', "(module instance $D)", expect("", "get", 0),
    "(module instance)", expect("", "bump", 1), expect("$B ", "get", 0),
    module(null_results), '(assert_return (invoke "nf") (ref.null))',
    '(assert_return (invoke "ne") (ref.null))',
    '(assert_return (invoke "f") (ref.func))',
    '(assert_return (invoke "mix") (i32.const 1) (ref.null))',
]
cases = [
    ("positive", positive, (22, 22)),
    ("invalid", [module(invalid, "definition ")], (0, 1)),
    ("malformed", [module(b"not wasm", "definition ")], (0, 1)),
    ("unknown", ["(module instance $missing)"], (0, 1)),
    ("trapping", [module(trapping, "definition $T "), "(module instance $T)"], (1, 2)),
    ("nonnull", [module(null_results), '(assert_return (invoke "f") (ref.null))'], (1, 2)),
    ("wrong-position", [module(null_results),
                        '(assert_return (invoke "mix") (ref.null) (i32.const 1))'], (1, 2)),
    ("wrong-arity", [module(null_results), '(assert_return (invoke "mix") (ref.null))'], (1, 2)),
    ("diagnostic-valid", [module(magic + sec(1, b"\x01\x60\x00\x00")
                                 + sec(4, b"\x01\x63\x00\x00\x00"))], (1, 1)),
    # Retain the unsupported-by-old-printer reference shape, but make rejection
    # genuine: min=2 exceeds max=1. Do not reject a valid source-indexed table.
    ("diagnostic-invalid", [module(magic + sec(1, b"\x01\x60\x00\x00")
                                   + sec(4, b"\x01\x63\x00\x01\x02\x01"))], (0, 1)),
]
exe = str(pathlib.Path(sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    for name, commands, expected in cases:
        path = pathlib.Path(directory) / (name + ".wast")
        path.write_text("\n".join(commands) + "\n")
        result = subprocess.run([exe, "--wast", "--vs", str(path)],
                                capture_output=True, text=True)
        output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
        summaries = re.findall(r"Result: (\d+)/(\d+)", output)
        if result.returncode != 0 or summaries != [tuple(map(str, expected))]:
            raise AssertionError(f"{name}: {result.returncode}; {output!r}")
print(f"Binary script definitions/null-result regressions: {len(cases)}/{len(cases)}")
