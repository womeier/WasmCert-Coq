# Binary tail-call conformance

## Reproducible profiles

[Initializer provenance](initializer-provenance.md) records exact historical
bytes, pinned final rules, runtime/rejection controls and the separate final
memory/initializer profile. Historical source oracles remain unchanged.
[Element provenance](element-provenance.md) distinguishes legacy function-index
element nullability from active element/table reference subtyping.
Current plans, integration status and complete audit results belong in
[draft PR #6's description](https://github.com/womeier/WasmCert-Coq/pull/6).

## Shared expression/code proof scope

The selectively integrated shared handoff (`654b6a1`, `dfb1013`, and final-u64
interfaces from `10b7fc2`) now proves actual arbitrary-suffix expression parsing,
local packing, function-body framing and code-section round trips on this tree.
Relevant SIMD memory proofs are selectively adapted from `d8eecf0`; its
memory64 runtime AST/validation changes are **not** imported.

`theories/tail_call_code_properties.v` exposes
`expression_print_prefix_from_shared` and `code_locals_roundtrip_from_shared`.
Unlike the earlier common-interface adapter, these do **not** assume parser
completeness, parser success, or expression printer membership. They derive those
facts from the shared structural `expression_binary_wf` domain.

This is **wire encodability**, not source-module validation or runtime type
closing. Its exact residual conditions are:

- Ordinary indices and vector counts fit u32; function bodies and framed
  code-section payloads have u32 byte sizes; expanded local count is `<2^32`.
- Local, block-value, typed-select and `ref.null` descriptors cover all twelve
  source abstract heaps, both nullabilities and bounded u32 module-local
  indices. The independent source codec layer sits below locals and
  declarations, avoiding an import cycle. No module-local `HT_type n` is
  interpreted as runtime identity `n`.
- Indexed `call_ref`/`return_call_ref` **instruction immediates** have byte
  codecs under the u32 bound. This does not establish positive indexed-call
  validation, expected-type closing, null lowering or execution.
- Memory arguments have alignment `<64` (encoded flags `<128`), memory index `<2^32`, and
  **offset `<2^64`**, not the owner's former `<2^32` restriction. The theorem
  `final_memarg_grammar_bridge` identifies the shared consumed-byte grammar with
  this tree's previously proved final `memarg_prefix`, including arbitrary
  suffixes and padded headers. Memory32's `<2^32` offset restriction remains a
  separate validator check.
- SIMD constructors require standard encodable opcode/shape combinations;
  shuffle has exactly 16 lanes `<32`, lane immediates fit one raw byte,
  and v128 constants have exactly 16 bytes. These bounds do not replace
  semantic alignment/lane validation. No relaxed SIMD is included.

`binary_format_shared_composition_tests.v` derives a mixed recursive code
round trip with nonempty non-null locals, an indexed-call opcode, signed
block index 64 and maximum u64 offset from the structural theorem. It
explicitly makes no validation claim about that deliberately untyped body.
`binary_format_shared_framing_tests.v` checks exact code-section size,
both wrong-size directions, missing end marker and suffix retention.

Reference/value and final-memarg codec bridges, including the adapted SIMD
memory round trips, are closed under the global context. Whole expression/code
results inherit the existing classical-real and functional-extensionality
assumptions of the numeric development; no new axiom or admission is added.
The whole-module extension below completes custom/optional/order/guard
composition for the actual combined source parser.

## Whole-module syntax correctness

The selectively integrated `ea96c78` / `bc7c190` handoff now exposes:

- `binary_of_module_roundtrip` and `binary_of_module_string_roundtrip` under
  the structural `module_binary_wf` printer domain.
- `run_parse_module_general_correct` and
  `run_parse_module_str_general_correct`: actual parsing succeeds **iff**
  the independent `module_binary_encoding` grammar holds.
  These general characterizations have no canonical-printer-image or
  module-validity premise and include padded integer encodings, arbitrary
  well-framed custom sections, exact section sizes, section order, and
  function/code/data-count consistency.

The owner’s flat function-type section was **not** substituted for this tree’s
recursive declaration groups. `binary_format_declaration_properties.v` proves
actual soundness/completeness and structural printer membership for `4e`
groups, `4f`/`50` subtypes, function/struct/array composites, packed fields,
all twelve source abstract heaps, both nullabilities and bounded module-local
type indices. The independent module grammar uses these results. Actual table
syntax retains both implicit-null and explicit initializer forms.

`module_binary_wf` requires UTF-8 names, representable index/limit/vector
counts, u32 section/body sizes, bounded source declaration fields and the
structural expression/local domains above. Global/table/element reference
types use the same full source reference codec. Source declaration
indices remain source indices: none of these results validates recursive type
scope/subtyping, closes expectations into canonical store identities, or
enables positive indexed-call execution.

Module assembly uses the actual verified function-size and data-count writers,
not assumed equality with earlier printer bytes. Section framing checks and
truncated-custom rejection are on the production path. Its existing
cross-section consistency guards are retained in the named postprocessor
`finish_module_sections`.

`binary_format_wholemodule_tests.v` derives whole byte/string printer round
trips for recursive struct/array/function source declarations and an explicit
table initializer. It also covers padded custom headers/data, truncated custom
payloads, wrong section sizes/order and function/code/data-count mismatches.
These are byte-syntax tests, not semantic-validity assertions.

Recursive-declaration codecs are closed under the global context. Whole-module
results disclose exactly the same four inherited classical-real/functional
extensionality assumptions as the expression/code development, with no new
axioms or admissions. `coqchk` checks both adapted whole-module proof modules.

## Binary projection provenance

`return_call.wast` and `return_call_indirect.wast` are binary projections of
`wast_testsuite/proposals/wasm-3.0/{return_call,return_call_indirect}.wast`,
at testsuite revision `b497cbb853db21be875bd5c81fcc3334168fb0b4`.
They retain all 115 binary-scope commands (47 direct, 68 indirect), including
invalid validation cases, indirect traps, multi-results, imports, nonzero table
indices, and recursion up to one million tail calls.

Generation uses **wasm-tools 1.263.0** solely as an external test encoder, not as
the interpreter's parser or validator. From the repository root:

```sh
python3 tests/binary_wast.py wast_testsuite/proposals/wasm-3.0/return_call.wast tests/conformance/return_call.wast
python3 tests/binary_wast.py wast_testsuite/proposals/wasm-3.0/return_call_indirect.wast tests/conformance/return_call_indirect.wast
python3 tests/binary_wast.py tests/tail_call_cases.wast.in tests/conformance/tail_call_cases.wast
bash run_wast.sh tests/conformance
```

Use `--wasm-tools PATH` to select the encoder. No validation feature flags or
relaxed-SIMD support are enabled. Generated binaries exercise the actual extracted
`run_parse_module_str`, module validator/instantiator, and context interpreter.
`tail_call_cases.wast` adds frame/label/operand-stack unwinding, tail calls in a
start function, a nonzero table index, null and mismatch traps, four malformed
instruction immediates, cross-instance imported tail calls, incorrect function
sizes, and permitted u32 padding in function-size and zero-local-count fields.
It also covers zero-count entries in nonempty local vectors and aggregate local
count overflow with individually valid u32 counts.
Nonempty-local bodies exercise a multibyte local count, both wrong-size
directions, and an executed tail transfer from a caller with 64 locals.
Indexed-memory tail calls use explicit flag 65 with nonzero memory selection;
registration regressions preserve named binary modules and earlier aliases.
Both `dune test` and CI run the checked-in fixtures without requiring wasm-tools.
Binary invalid assertions must decode then fail validation; binary malformed
assertions must fail decoding.

## Complete non-text multi-memory profile

The root suite predates multi-memory. Its historical malformed reserved-zero
fields and multiple-memory invalid assertions are not final-format expectations.
Keep running the unchanged root suite separately; do not rewrite its assertions.
Prepare the entire core plus all official multi-memory replacements/additions
at the same testsuite pin with:

```sh
python3 tests/prepare_multi_memory_binary.py \
  --wasm-tools /path/to/wasm-tools \
  --output /tmp/opencode/multi-memory-binary-profile
JOBS=2 bash run_wast.sh /tmp/opencode/multi-memory-binary-profile
```

The output must be a new or empty directory. The generator reports every
same-name replacement and every excluded text-only malformed assertion with
its source line. `provenance.json` records the testsuite revision, encoder
version and source hashes. No binary-scope command is filtered or reclassified.
This uses the existing external fixture encoder, not a new production text
frontend. Use wasm-tools 1.263.0 to reproduce the pinned projection.

## Scope and provenance

- Eleven **text-only** malformed assertions in the indirect source are outside
  the binary-only projection. The generator prints their exact source lines and
  records them in the output header; they are not included in pass totals.
- The pinned tail-call fixtures use the concrete Wasm 2.0 type fragment plus
  tail calls. They are not the complete current Wasm 3.0 core suite: typed
  reference covariance, `return_call_ref`, and table64 combinations are not
  represented by these files.
- The existing WAST harness checks trap occurrence, not exact trap-message
  equality. A conformance command count is not a proof of that harness property.
- The projected official fixtures are distributed under the Apache 2.0 license
  included in `LICENSE`.

### Final tail-call coverage is three files, not two

The final-spec comparison is pinned to
`WebAssembly/spec@04931610158e1ae1c69a3abf49e73984c0d4ddaf`.
Use all of `test/core/{return_call,return_call_indirect,return_call_ref}.wast`
for a final tail-call audit. Their Git blob IDs and binary-scope command counts
are:

| Source | Git blob | Binary commands |
|---|---|---:|
| `return_call.wast` | `0285662f4d01fe72d79ef2748e06f8342c74d6d7` | 51 |
| `return_call_indirect.wast` | `9ef29f074aa1ee41c17bc3adba65fbe58036888f` | 72 |
| `return_call_ref.wast` | `acf8013a5b600c8daf608e7093459beccf476fad` | 53 |

Download each source at that exact commit and project each with
`tests/binary_wast.py --wasm-tools /path/to/wasm-tools-1.263.0 SOURCE DESTINATION`.
Put the three projected files in a new audit directory and run the entire
directory with `JOBS=2 bash run_wast.sh DIRECTORY`. This is separate from the
checked-in 115-command concrete-type baseline above; it must not be presented
as passing merely because that older baseline passes.

All 176 binary commands are in scope. Only 11 text-only malformed assertions
are outside scope, in final `return_call_indirect.wast` at source lines
310, 322, 334, 346, 358, 370, 382, 389, 399, 409, 421. The direct and reference
files have no text-only exclusions. Final reference tests are required even
while their shared implementation dependency is unfinished.
