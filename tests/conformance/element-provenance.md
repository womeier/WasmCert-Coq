# Final non-null element/table byte controls

Testsuite source pin: `b497cbb853db21be875bd5c81fcc3334168fb0b4`,
`proposals/wasm-3.0/elem.wast`. Final specification pin:
`04931610158e1ae1c69a3abf49e73984c0d4ddaf`.

These are valid modules: expected stages are **decode, validate and instantiate
successfully**, not malformed/invalid rejection. The external oracle is
`wasm-tools 1.263.0 validate --features=wasm3`. No source assertion is rewritten.

| Source command | Source line | Encoding distinction |
|---:|---:|---|
| 3 | 87 | Non-null table, explicit function initializer, implicit function-index element |
| 36 | 315 | Nullable table, explicitly non-null function element |
| 52, 53 | 448, 453 | Equivalent text-encoded/exact-binary implicit function-index element |
| 56, 57 | 482, 487 | Equivalent text-encoded/exact-binary explicit-table-index legacy element |

Exact binary contents, including name sections where present:

```text
3:
0061736d010000000104016000000303020000040a0140006470000ad2000b0907010041030b01010a070202000b02000b0014046e616d65010702000166010167050401000174
36:
0061736d0100000001040160000003020100040401700001090c01060041000b647001d2000b0a040102000b
52 = 53:
0061736d0100000001040160000003020100040a01400064700001d2000b0907010041000b01000a040102000b
56 = 57:
0061736d0100000001040160000003020100040a01400064700001d2000b090901020041000b0001000a040102000b
```

## Distinguishing the syntax and typing obligations

Final [`5.4-binary.modules.spectec`, `Belemkind` and `Belem`](https://github.com/WebAssembly/spec/blob/04931610158e1ae1c69a3abf49e73984c0d4ddaf/specification/wasm-3.0/5.4-binary.modules.spectec)
gives **non-null `(ref func)`** to the function-index encodings with flags
0, 1, 2 and 3. Flag **4 is different**: its implicit expression-vector type
is **nullable `(ref null func)`**. Explicit flags 5, 6 and 7 retain their
encoded reference types. Broadly changing all implicit element types, or
accepting nullable elements in non-null tables, would be incorrect.

The final active-element validation rule in
[`2.4-validation.modules.spectec`, `Elemmode_ok/active`](https://github.com/WebAssembly/spec/blob/04931610158e1ae1c69a3abf49e73984c0d4ddaf/specification/wasm-3.0/2.4-validation.modules.spectec)
requires element-reference **subtyping** of the table reference type, not
equality. Thus command 36's non-null function segment may initialize a nullable
function table. This does not license the reverse direction or unrelated heaps.

The cases use only abstract function heaps and ordinary `ref.func`; none
requires interpreting a source type index as a canonical runtime identity.
To isolate initialization from element typing, encode each table/function
declaration without its active element. That control must instantiate; the
original complete module remains the positive element oracle. Runtime offset,
null and canonical-identity controls are separate from this byte-syntax
distinction.

The independent byte regressions retain all six exact positive modules,
exercise passive/declarative legacy types and flag 4, reject nullable segments
or null values in non-null tables, reject unrelated heaps, and execute
`table.init` from a passive non-null segment into nullable and non-null tables
before indirect invocation returns 42:

```sh
dune build -j 1
python3 -B tests/element_nullability_binary.py \
  _build/default/src/wasm_coq_interpreter.exe
```

`theories/element_nullability_tests.v` separately checks all eight wire forms,
padded flags, both printer nullabilities, directional validation and unchanged
table-import invariance.
