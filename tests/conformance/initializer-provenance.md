# Defined-global initializer byte-test provenance

## Historical source semantics

The original root/profile fixtures and strict stage oracle are unchanged.
The binary controls below are separate tests of final initialization semantics,
not edits to historical assertions. Current integration status and audit results
are recorded in the draft PR description.

The baseline source explains each difference:
[`instantiation_func.v` at abe4854, lines 195, 209–211](https://github.com/womeier/WasmCert-Coq/blob/abe4854c7ea6ed1bec66ecf87b748c7780e00edc/theories/instantiation_func.v#L195-L211)
checks all global, element and data initializers in `c'`, whose globals are
only `igs` (imported globals). In all six modules `igs = []`, so `global.get 0`
fails validation as unknown. No initializer execution is reached.
This is a source-path comparison plus the recorded committed-tree audit,
not a claim that a second historical executable was rebuilt.

Final Wasm 3 checks globals sequentially, exposing
only already-initialized predecessors, then checks elem/data initializers with
all initialized globals. Its runtime evaluator follows the same order. The
six modules must **parse, validate and instantiate**; the old `assert_invalid`
expectation therefore fails at validation acceptance, not at decoding, a crash,
table allocation, or a wrong runtime result.

## Exact commands and binaries

Command numbers below are 1-based runner command numbers, not line numbers.
Data is the official multi-memory replacement; elem/global are unchanged root
files. The named second module in each pair adds only a custom name section.

| File/source line | Command | Exact expectation | Combined stage |
|---|---:|---|---|
| `proposals/multi-memory/data.wast:85` | 10 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `proposals/multi-memory/data.wast:89` | 11 | same, named global | validation succeeds |
| `elem.wast:170` | 15 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `elem.wast:174` | 16 | same, named global | validation succeeds |
| `global.wast:351` | 77 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `global.wast:355` | 78 | same, named global | validation succeeds |

Minimal semantic shapes:

```wat
(module (memory 1) (global i32 (i32.const 0))
  (data (global.get 0) "a"))
(module (table 1 funcref) (global i32 (i32.const 0))
  (elem (global.get 0) $f) (func $f))
(module (global i32 (i32.const 0)) (global i32 (global.get 0)))
```

Exact bytes, in table order (the six assertions' actual module contents,
including name sections, rather than just equivalent encodings):

```text
0061736d0100000005030100010606017f0041000b0b07010023000b0161
0061736d0100000005030100010606017f0041000b0b07010023000b0161000b046e616d65070401000167
0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b000b046e616d65010401000166
0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b0011046e616d65010401000166070401000167
0061736d01000000060b027f0041000b7f0023000b
0061736d01000000060b027f0041000b7f0023000b000b046e616d65070401000167
```

All six exact binaries independently pass
`wasm-tools 1.263.0 validate --features=wasm3`.

## Pinned final rules, not an oracle workaround

At final-spec pin `04931610158e1ae1c69a3abf49e73984c0d4ddaf`,
[`2.4-validation.modules.spectec:146–189`](https://github.com/WebAssembly/spec/blob/04931610158e1ae1c69a3abf49e73984c0d4ddaf/specification/wasm-3.0/2.4-validation.modules.spectec#L146-L189):

- `Globals_ok/cons` checks the next global under `C ++ {GLOBALS gt_1}`.
- `Module_ok` checks data/elem under full `C`, containing the defined globals.
- Tables are checked under `C'`, **before** defined globals; that boundary is
  not broadened by these changes.

Reinstating the baseline imported-only restriction would reject valid final
Wasm 3 modules, not repair closed storage or initialization semantics.
The six historical assertions remain unchanged. The final-version profile
selects complete official final initializer files rather than patching them.

## Runtime and rejection controls

`tests/extended_const_visibility_binary.py` supplies independent production
byte tests:

- All six exact modules parse, validate and instantiate.
- A data offset obtained from a defined immutable global is **3**, and the
  exported load at that address returns byte **97**.
- An element offset obtained from a defined immutable global is **1**, and
  indirect invocation from that slot returns **42**.
- A later global initialized from its immutable predecessor returns **7**.
- Mutable predecessors in all three positions are rejected at **validation**.
- Self and forward global initializer references are rejected at **validation**.

These controls observe actual state/value transfer rather than merely a
successful validator return. No test changes an existing assertion, masks a
rejection stage, or counts a crash as a pass.

```sh
dune build -j 1
python3 tests/extended_const_visibility_binary.py \
  _build/default/src/wasm_coq_interpreter.exe
```

## Final-version profile reproduction

```sh
python3 -B tests/prepare_final_memory_const_binary.py \
  --wasm-tools /path/to/wasm-tools-1.263.0 \
  --output /tmp/opencode/new-empty-final-memory-const
bash run_wast.sh /tmp/opencode/new-empty-final-memory-const
```

The testsuite pin is `b497cbb853db21be875bd5c81fcc3334168fb0b4`.
The complete-file precedence is root < official multi-memory < final
`proposals/wasm-3.0/{data,elem,global}.wast`. The three older
`proposals/extended-const/` files still contain the six obsolete assertions;
they are **not** a final-version replacement. No source assertions are edited.

`provenance.json` records all selected/superseded source paths and hashes,
output hashes, encoder version, source command/line/hash to output command
mapping, and exact deferred text-only malformed assertions. Every binary-scope
command in every selected final file is retained. Whole-file version
replacements are explicit; a superseded historical assertion is not counted as
a passing final command. Unreplaced root files are copied without changes.
The profile covers memory and final initializer files, **not all Wasm 3**.
The original `inline-module.wast` has three text module fields grouped by the
existing script frontend into one implicit module command. The manifest maps
all three source forms to that one command rather than inflating its count.

Script-only compatibility requirements are recorded without rewriting or
removing source commands. In particular, final `global.wast:659`, command 115, uses
`(assert_return (invoke "get-elem" (i32.const 0)) (ref.null))`. The installed
wasm 2.0.2 parser alone rejects the unannotated `(ref.null)` result.
`Wast_binary_script` supplies width-preserving script directive dispatch,
selectively reused from published `64533de`. Its legacy-parser carrier is
never used as the oracle: the saved result positions match **only actual null
references**, rejecting non-null values and mismatched result lengths/positions.
Typed nulls and invocation arguments remain unchanged. Binary module
definitions are validated without instantiation; instances use the stored
validated source and fresh allocation. This does not extend text module syntax,
and none of the memory64 width AST is imported.

The profile preserves the original result oracle and marks the source command
with `script_frontend_requirement`; a crash or missing summary is never a pass.
The compatibility controls can be run independently:

```sh
python3 -B tests/binary_script_definitions.py \
  _build/default/src/wasm_coq_interpreter.exe
```

Run the unchanged historical profiles separately:

```sh
bash run_wast.sh wast_testsuite
python3 -B tests/prepare_multi_memory_binary.py \
  --wasm-tools /path/to/wasm-tools-1.263.0 \
  --output /tmp/opencode/new-empty-historical-memory
bash run_wast.sh /tmp/opencode/new-empty-historical-memory
```
