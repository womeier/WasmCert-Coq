#!/usr/bin/env python3
"""Prepare binary-only conformance inputs using wasm-tools json-from-wast.

Test tooling, not an interpreter text frontend. Assertions/actions are copied
verbatim; only module forms are replaced by externally encoded bytes. Text-only
malformed assertions are reported separately, never counted as passes.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def forms(source):
    """Return parenthesized spans, ignoring strings and nested comments."""
    stack, spans, comment = [], [], 0
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if pair == "(;":
            comment += 1
            i += 2
        elif comment:
            if pair == ";)":
                comment -= 1
                i += 2
            else:
                i += 1
        elif pair == ";;":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end + 1
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            if i >= len(source):
                raise ValueError("unterminated string")
            i += 1
        elif source[i] == "(":
            stack.append(i)
            i += 1
        elif source[i] == ")":
            if not stack:
                raise ValueError("unbalanced input")
            start = stack.pop()
            i += 1
            spans.append((start, i, len(stack)))
        else:
            i += 1
    if stack or comment:
        raise ValueError("unbalanced input")
    return sorted(spans)


def convert(tool, source, destination):
    text = source.read_text()
    spans = forms(text)
    top = [(a, b) for a, b, depth in spans if depth == 0]
    with tempfile.TemporaryDirectory() as directory:
        directory = Path(directory)
        manifest = directory / "suite.json"
        subprocess.run(
            [tool, "json-from-wast", str(source), "--wasm-dir", str(directory),
             "-o", str(manifest)], check=True
        )
        commands = json.loads(manifest.read_text())["commands"]
        if len(commands) != len(top):
            raise ValueError("JSON/source command count mismatch")
        output, binary, text_only, mapping = [], 0, [], []
        for ordinal, (command, (a, b)) in enumerate(zip(commands, top), 1):
            original = text[a:b]
            entry = {
                "source_command": ordinal,
                "source_line": text.count("\n", 0, a) + 1,
                "source_end_line": text.count("\n", 0, b) + 1,
                "kind": command["type"],
                "source_sha256": hashlib.sha256(original.encode()).hexdigest(),
                "output_command": len(output) + 1,
            }
            mapping.append(entry)
            if "filename" not in command:
                if re.search(r"\(ref\.null\s*\)", original):
                    entry["script_frontend_requirement"] = (
                        "any-null script result dispatch; original command retained unchanged")
                output.append(original)
                continue
            if command["module_type"] != "binary":
                if command["type"] != "assert_malformed":
                    raise ValueError(f"unsupported text command: {command}")
                text_only.append(command["line"])
                entry["output_command"] = None
                entry["deferred"] = "text-only assert_malformed"
                entry["source_text"] = original
                continue
            modules = [(x, y) for x, y, _ in spans if a <= x < y <= b
                       and re.match(r"\(module(?:\s|\))", text[x:y])]
            if len(modules) != 1:
                raise ValueError("expected exactly one module per command")
            x, y = modules[0]
            name = re.match(r"\(module\s+(\$[^\s()]+)", text[x:y])
            identifier = name[1] + " " if name else ""
            data = (directory / command["filename"]).read_bytes()
            entry["module_sha256"] = hashlib.sha256(data).hexdigest()
            encoded = "".join(f"\\{byte:02x}" for byte in data)
            module = f'(module {identifier}binary "{encoded}")'
            output.append(text[a:x] + module + text[y:b])
            binary += 1
        destination.write_text(
            f";; Binary projection of {source}\n"
            f";; Text-only malformed assertions excluded at lines: {text_only}\n"
            + "\n".join(output) + "\n"
        )
        print(f"{source}: {len(output)} binary-scope commands, {binary} modules; "
               f"{len(text_only)} text-only assertions outside scope at {text_only}")
        return {
            "source_commands": len(top),
            "retained_commands": len(output),
            "binary_modules": binary,
            "deferred_text_commands": len(text_only),
            "commands": mapping,
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm-tools", default="wasm-tools")
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    convert(args.wasm_tools, args.source, args.destination)
