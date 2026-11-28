"""Exact six historical assertion deltas, plus observable initializer controls.

The original WAST oracles stay unchanged. These independent byte tests assert
the final semantics, including rejecting mutable/self/forward global reads.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


EXACT = [
    ("data-10", "0061736d0100000005030100010606017f0041000b0b07010023000b0161"),
    ("data-11", "0061736d0100000005030100010606017f0041000b0b07010023000b0161000b046e616d65070401000167"),
    ("elem-15", "0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b000b046e616d65010401000166"),
    ("elem-16", "0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b0011046e616d65010401000166070401000167"),
    ("global-77", "0061736d01000000060b027f0041000b7f0023000b"),
    ("global-78", "0061736d01000000060b027f0041000b7f0023000b000b046e616d65070401000167"),
]


def section(number, payload):
    assert len(payload) < 128
    return bytes([number, len(payload)]) + payload


def observing_module(kind, mutable=False, offset=3):
    data = bytes.fromhex("0061736d010000000105016000017f")
    data += section(3, bytes.fromhex("020000" if kind == "elem" else "0100"))
    if kind == "elem":
        data += section(4, bytes.fromhex("01700002"))
    if kind == "data":
        data += section(5, bytes.fromhex("010001"))
    globals_ = bytes([1, 0x7f, int(mutable), 0x41, offset, 0x0b])
    if kind == "global":
        globals_ = bytes([2]) + globals_[1:] + bytes.fromhex("7f0023000b")
    data += section(6, globals_)
    data += section(7, bytes.fromhex("01046d61696e00") +
                    bytes([1 if kind == "elem" else 0]))
    if kind == "elem":
        data += section(9, bytes.fromhex("010023000b0100"))
        bodies = [bytes.fromhex("412a"), bytes.fromhex("4101110000")]
    elif kind == "data":
        bodies = [bytes.fromhex("41032d0000")]
    else:
        bodies = [bytes.fromhex("2301")]
    codes = bytes([len(bodies)])
    for body in bodies:
        code = b"\x00" + body + b"\x0b"
        codes += bytes([len(code)]) + code
    data += section(10, codes)
    if kind == "data":
        data += section(11, bytes.fromhex("010023000b0161"))
    return data


exe = str(pathlib.Path(sys.argv[1]).resolve())
checks = 0
with tempfile.TemporaryDirectory() as directory:
    def check(name, data, args, status, expected):
        global checks
        path = pathlib.Path(directory) / (name + ".wasm")
        path.write_bytes(data)
        result = subprocess.run([exe, str(path), "--vs", *args],
                                capture_output=True, text=True)
        output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
        if result.returncode != status or expected not in output:
            raise AssertionError(f"{name}: exit {result.returncode}; {output!r}")
        if "error in parsing module" in output:
            raise AssertionError(f"{name}: wrong rejection stage: {output!r}")
        checks += 1

    for name, data in EXACT:
        check(name, bytes.fromhex(data), ["--no-exec"], 0, "OK")
    for kind, value, offset in [("data", 97, 3), ("elem", 42, 1), ("global", 7, 7)]:
        check(kind + "-observed", observing_module(kind, offset=offset),
              ["-r", "main"], 0, f"i32.const {value}")
        check(kind + "-mutable-rejected", observing_module(kind, mutable=True, offset=offset),
              ["--no-exec"], 123, "Module type checking failure:")
    for name, globals_ in [
        ("self", "017f0023000b"),
        ("forward", "027f0023010b7f0041070b"),
    ]:
        data = bytes.fromhex("0061736d01000000") + section(6, bytes.fromhex(globals_))
        check(name, data, ["--no-exec"], 123, "Module type checking failure:")
print(f"Constant global visibility binary regressions: {checks}/{checks}")
