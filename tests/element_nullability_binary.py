"""Final legacy element types and directional table.init covariance.

No original WAST assertion is changed. The six exact final-profile modules
must instantiate; wrong nullability/heap/value cases must fail validation.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


def section(tag, payload):
    assert len(payload) < 128
    return bytes([tag, len(payload)]) + payload


MAGIC = bytes.fromhex("0061736d01000000")
EXACT = [
    ("elem-3", "0061736d010000000104016000000303020000040a0140006470000ad2000b0907010041030b01010a070202000b02000b0014046e616d65010702000166010167050401000174"),
    ("elem-36", "0061736d0100000001040160000003020100040401700001090c01060041000b647001d2000b0a040102000b"),
    ("elem-52", "0061736d0100000001040160000003020100040a01400064700001d2000b0907010041000b01000a040102000b"),
    ("elem-53", "0061736d0100000001040160000003020100040a01400064700001d2000b0907010041000b01000a040102000b"),
    ("elem-56", "0061736d0100000001040160000003020100040a01400064700001d2000b090901020041000b0001000a040102000b"),
    ("elem-57", "0061736d0100000001040160000003020100040a01400064700001d2000b090901020041000b0001000a040102000b"),
]


def module(table_ref, element):
    return (MAGIC + section(1, bytes.fromhex("01600000"))
            + section(3, bytes.fromhex("0100"))
            + section(4, b"\x01\x40\x00" + bytes.fromhex(table_ref)
                      + bytes.fromhex("0001d2000b"))
            + section(9, b"\x01" + bytes.fromhex(element))
            + section(10, bytes.fromhex("0102000b")))


def runtime_init(nonnull_table):
    data = MAGIC + section(1, bytes.fromhex("016000017f"))
    data += section(3, bytes.fromhex("020000"))
    table = "01400064700001d2000b" if nonnull_table else "01700001"
    data += section(4, bytes.fromhex(table))
    data += section(7, bytes.fromhex("010372756e0001"))
    data += section(9, bytes.fromhex("0101000100"))  # passive, legacy non-null
    run = bytes.fromhex("00410041004101fc0c000041001100000b")
    data += section(10, b"\x02\x04\x00\x41\x2a\x0b" + bytes([len(run)]) + run)
    return data


cases = [(name, bytes.fromhex(bs), 0, None) for name, bs in EXACT]
cases += [
    ("legacy-passive-nonnull", module("6470", "01000100"), 0, None),
    ("legacy-declarative-nonnull", module("6470", "03000100"), 0, None),
    ("flag4-nullable-to-nullable", module("70", "0441000b01d0700b"), 0, None),
    ("flag4-nullable-to-nonnull-rejected", module("6470", "0441000b01d2000b"), 123, None),
    ("explicit-nullable-to-nonnull-rejected", module("6470", "060041000b7001d2000b"), 123, None),
    ("empty-nullable-to-nonnull-rejected", module("6470", "060041000b7000"), 123, None),
    ("nonnull-segment-null-value-rejected", module("6470", "060041000b647001d0700b"), 123, None),
    ("unrelated-heap-rejected", module("70", "060041000b6f01d06f0b"), 123, None),
    ("runtime-passive-to-nullable", runtime_init(False), 0, "i32.const 42"),
    ("runtime-passive-to-nonnull", runtime_init(True), 0, "i32.const 42"),
]

exe = str(pathlib.Path(sys.argv[1]).resolve())
with tempfile.TemporaryDirectory() as directory:
    for name, data, status, expected in cases:
        path = pathlib.Path(directory) / (name + ".wasm")
        path.write_bytes(data)
        args = ["-r", "run"] if expected else ["--no-exec"]
        result = subprocess.run([exe, str(path), "--vs", *args],
                                capture_output=True, text=True)
        output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
        if result.returncode != status:
            raise AssertionError(f"{name}: exit {result.returncode}, expected {status}; {output!r}")
        if "error in parsing module" in output:
            raise AssertionError(f"{name}: wrong failure stage; {output!r}")
        if status == 123 and "Module type checking failure:" not in output:
            raise AssertionError(f"{name}: rejection must be validation; {output!r}")
        if expected and expected not in output:
            raise AssertionError(f"{name}: wrong runtime result; {output!r}")
print(f"Final element nullability binary regressions: {len(cases)}/{len(cases)}")
