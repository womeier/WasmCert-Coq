"""Source annotation validity is independent of unreachable stack typing."""
import pathlib
import re
import subprocess
import sys
import tempfile


def section(number, payload):
    assert len(payload) < 128
    return bytes([number, len(payload)]) + payload


def binary(body):
    code = b"\x00" + bytes.fromhex(body) + b"\x0b"
    return (
        bytes.fromhex("0061736d01000000")
        + section(1, bytes.fromhex("01600000"))
        + section(3, bytes.fromhex("0100"))
        + section(10, bytes([1, len(code)]) + code)
    )


# 63 e3 00 denotes (ref null 99), but the sole declared type has index 0.
# All modules are well-formed binaries; the first five must fail validation.
cases = [
    ("unknown_block_result", "0263e300000b1a", False),
    ("unknown_loop_result", "0363e300000b1a", False),
    ("unknown_if_result", "000463e3000005000b1a", False),
    ("unknown_select_type", "001c0163e3001a", False),
    ("nested_unknown_select", "0240001c0163e3001a0b", False),
    ("known_block_result", "026300000b1a", True),
    ("known_select_type", "001c0163001a", True),
]

with tempfile.TemporaryDirectory(dir="/tmp/opencode") as directory:
    commands = []
    for name, body, valid in cases:
        escaped = "".join(f"\\{byte:02x}" for byte in binary(body))
        module = f'(module binary "{escaped}")'
        commands.append(f";; {name}\n" + (
            module if valid else f'(assert_invalid {module} "unknown type")'
        ))
    path = pathlib.Path(directory) / "source_annotations.wast"
    path.write_text("\n".join(commands) + "\n")
    result = subprocess.run(
        [str(pathlib.Path(sys.argv[1]).resolve()), "--wast", str(path)],
        capture_output=True, text=True,
    )
    output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
    summaries = re.findall(r"Result:\s*(\d+)/(\d+)", output)
    expected = (str(len(cases)), str(len(cases)))
    if result.returncode != 0 or summaries != [expected]:
        raise AssertionError(f"exit={result.returncode}, summaries={summaries}: {output}")
print(f"Source annotation binary regressions: {len(cases)}/{len(cases)}")
