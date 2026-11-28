# Canonical closed bridge: public handoff

This revision replaces the source-based stored/administrative bridge. It is
**not completion of GC aggregate/cast execution**. The PR remains draft.
The exact published commit is pinned in PR #3's description; use that commit,
not an unrelated proposal branch tip.

## Identity and stored descriptors

`theories/datatypes.v`:

- `defined_type := Def_type { defined_group : N; defined_member : N }`.
  Source `HT_type i` is never a canonical ID or runtime address.
- `closed_heap_type := CH_abstract heap_type | CH_defined closed_type_use`;
  operational defined references use `CT_def id`, not `CT_rec`.
- `closed_value_type := CV_num number_type | CV_vec vector_type |
  CV_ref bool closed_heap_type`. There is no storable bottom.
- `closed_reference_type := Closed_ref { closed_ref_nullable : bool;
  closed_ref_heap : closed_heap_type }`.
  `closed_reference_value` embeds it into `closed_value_type`.
- `closed_function_type` uses `Closed_ft` with closed value lists.
- `closed_table_type` and `closed_global_type` retain the existing limits/
  mutability fields, but reference/value descriptors are closed.
- `tableinst_type : closed_table_type`, `globalinst.g_type : closed_global_type`,
  `eleminst_type : closed_reference_type`.
- `moduleinst` retains flattened source declarations in `inst_types`,
  canonical source-index names in `inst_defined_types`, and its declared
  consumer view in `inst_context`. `Build_t_context` now has the final
  `tc_defined_types` argument. Preserve actual maps when constructing instances.

Checked closing in `gc_type_context.v`:

```coq
close_heap_type : list defined_type -> N -> heap_type -> option closed_heap_type
close_value_type : list defined_type -> N -> value_type -> option closed_value_type
close_function_type :
  list defined_type -> N -> function_type -> option closed_function_type
```

The `N` argument is the recursive-member scope; use `N0` for instance storage
and runtime declarations, not an arbitrary caller index.
`gc_declaration_typing.v` additionally provides:

```coq
close_reference_type : list defined_type -> reference_type -> option closed_reference_type
close_table_type : list defined_type -> table_type -> option closed_table_type
close_global_type : list defined_type -> global_type -> option closed_global_type
```

Closing remains checked and partial. Do not replace failure with an invented
source spelling or treat a source index as a `Def_type`.

## Values, classification and null lowering

`theories/typing.v` now exposes these signatures (implicit host parameters omitted):

```coq
typeof_closed_ref : store_record -> value_ref -> option closed_reference_type
typeof_closed_value : store_record -> value -> option closed_value_type
closed_value_typing : store_record -> value -> closed_value_type -> bool
value_typing : store_record -> list defined_type -> value -> value_type -> bool
source_value_typing : store_record -> moduleinst -> value -> value_type -> bool
values_typing : store_record -> list defined_type -> list value -> list value_type -> bool
lower_source_null : store_record -> moduleinst -> heap_type -> option value_ref
```

`source_value_typing s inst` is `value_typing s inst.(inst_defined_types)`.
Pass the **producing/declaring instance's actual names**, not `nil` or a
consumer's unrelated map. `closed_value_typing` validates and matches the
principal closed runtime type.

`VAL_ref_func address` classifies as a **non-null defined** reference through
`lookup_func_defined_type`. Native functions resolve their real instance/code
type index; host functions require canonical signature registration.
`ext_func_typing`/`cl_type` still expose source signatures for compatibility;
they are **not evidence of canonical import identity**.

Source `BI_ref_null (HT_type i)` executes a real lowering step under the
producing instance. Runtime null annotations preserve hierarchy (`nofunc`
versus `none`); source-indexed runtime null annotations are rejected.
The runtime administrative form is `AI_ref_null`, not an unchanged source
instruction. Use `lower_source_null_typed` and `lower_closed_null_typed`.

Identity/expansion APIs remain in `operations.v`/`gc_type_context.v`:
`funcinst_defined_type`, `funcinst_type_names`, `lookup_func_defined_type`,
`resolve_inst_type`, `expand_inst_function_type`, `expand_defined_type`,
`expand_function_type`, `defined_type_matches`, `defined_type_equiv`.

## Source and administrative typing

Source `be_typing` still uses `t_context`, `value_type`, and `Tf`.
Administrative typing is now closed:

- `closed_operand_type := CO_value closed_value_type | CO_bot`.
- `closed_operand_result_type := list closed_operand_type`;
  `closed_instr_type` uses operand-valued `Closed_ft`.
- `lift_closed_result_type` and `lift_closed_function_type` embed concrete
  runtime signatures into the operand calculus.
- `e_typing` takes `closed_t_context` and `closed_instr_type`.
- `thread_typing` takes optional closed operand results and closed operand
  results; `config_typing` takes closed operand results.
- `closed_frame_typing` derives its context from actual `inst_typing`, checked
  `close_t_context`, and typed concrete locals.

`CO_bot` is **proof-stack-only**: it has no accepted runtime values, no storage
descriptor, no null encoding, and no binary syntax.
`close_operand_type`/`close_instr_type` are checked.
`interpret_operand_type`/`interpret_instr_type` are proof-only interpretations
for structural source derivations; they must not be used to allocate storage,
validate imports, classify runtime values, or manufacture an intermediate type.

`closed_source_translation.v` supplies the actual source entry boundary:

```coq
source_structural_entry s source closed instructions signature :
  be_typing source instructions signature ->
  close_t_context source = Some closed ->
  e_typing s closed (to_e_list instructions)
    (interpret_instr_type source.(tc_defined_types) signature).
```

Use structural closed composition/subtyping/control proofs after entry.
Canonical runtime intermediates need not have any representable source spelling.
For table fill/copy/init, `closed_bulk_properties.v` uses the **stored**
canonical element descriptor and proved two-way matching. Keep exact generated
indices, operand order, bounds and zero-count branches.
`closed_context_properties.v` transports only permitted table/memory limits;
canonical descriptor identity, locals, names and operand slots stay fixed.
The `store_extension` invariant was not weakened.

## Imports, allocation and completeness

`external_typing s value` now returns/checks a **closed** external descriptor.
`closed_import_subtyping` is the executable per-kind matcher.
`canonical_import_properties.v` states independent `canonical_extern_matching`
and proves `canonical_extern_matching_correct`,
`external_import_checker_correct`, `canonical_import_checker_correct`, and
`successful_instantiation_checks_canonical_imports`.

Function matching follows closed defined-type equality/declared paths.
Tables are invariant in references; immutable globals are covariant; mutable
globals are invariant; limits match by bounds.
`canonical_module_imports s m actual` contains only actual checked declaration/
import closure and relational closed matching, **not assumed instantiation
success or output-store typing**.

`extended_const_complete.v:interp_instantiate_complete` retains its typed-store,
validated-module and actual external-typing premises and successful conclusion,
but **replaces historical raw source `import_subtyping` with
`canonical_module_imports s m actual`**. Raw signatures lose recursive-group
identity. The restricted `interp_instantiate_closed_identity_profile_complete`
requires checked closing to produce identical canonical descriptors.

`alloc_tabs` takes closed table descriptors with actual initial references;
`alloc_globs` takes closed global descriptors; `alloc_elems` takes closed
reference descriptors. `interp_alloc_module` returns an **option** and checks
storage closure/lengths. `const_frame_add_global` also takes the source global
descriptor to extend the declared context.

`allocated_module_initializer_registration` and `function_preview_properties`
derive registration from real validated allocation before unfinished globals
are typed. Sequential globals preserve actual names/functions/registry and
derive canonical value acceptance. Do not assume the entire preview store typed.

The original `instantiation_sound` store/extension/source-frame endpoint remains.
`instantiation_sound_with_code` and `instantiation_sound_configuration` also type
the actual generated segment/start code as a closed configuration.
`closed_extraction_safety.v` connects actual `Extraction_instance` parse-result,
instantiate-wrapper, context-decomposition and step entries, including all
finite execution prefixes. Traps/divergence are allowed; invalid/ill-typed
outcomes are excluded. Actual-parser acceptance is not an independent
whole-module codec-correctness theorem.

## Consumer migration and remaining scope

### Main struct allocation

`BI_struct_new : bool -> typeidx -> basic_instruction` is the main allocation
instruction (`false` = `struct.new`, `true` = `struct.new_default`), encoded
with GC subopcodes 0/1 and a u32 type index. `resolve_struct_type` first resolves
that index through the executing instance's `inst_defined_types`, then expands
the canonical declaration and checks its struct kind.

Runtime aggregate references use `VAL_ref_gc address` / `AI_ref_gc address`.
The store appends `s_gc : list gcinst`, where each object records its
`gcinst_type : defined_type`, `gcinst_mutabilities : list mutability`, and
`gcinst_fields : list value`. The mutability cache must equal the actual
canonical declaration's mutabilities in `gcinst_typing`; it is not a caller
assumption. All old store updates/module allocation operations preserve `s_gc`.
`gc_extension` preserves canonical identity, mutability metadata, immutable
fields and field count while allowing mutable-field changes.

`alloc_struct` packs i8/i16 payloads on allocation, appends the object to the
real store and returns a fresh heap address. `interp_struct_new` resolves the
actual declaration, supplies checked closed defaults when requested, and calls
that allocator. `gc_struct_properties.v` proves declaration agreement,
allocation totality/extension/payload typing, and typing of the returned
canonical reference. These results are used by the main certified interpreter
and main preservation, not merely by a separate aggregate evaluator.

Field **operand** acceptance is separate from mutable-field declaration
invariance. `field_operand_matches` supports exact/bottom operands and
nullability refinement at the same heap binding; `consume_fields` checks each
operand independently. `field_operand_acceptance` and
`field_operands_acceptance` prove acceptance at the closed expected descriptor
under actual instance names, including defined references. This does not
identify distinct source indices or equate expanded signatures. The source
profile does not yet implement arbitrary declared-path/alias operand matching.

### Main struct field access and mutation

`BI_struct_get : option sx -> typeidx -> N -> basic_instruction` uses `None`
for `struct.get` (subopcode 2), `Some SX_S` for `struct.get_s` (3), and
`Some SX_U` for `struct.get_u` (4). `BI_struct_set` (5) takes the type index and
field index. Both indices are checked u32s. Validation requires a struct
declaration, an existing field, matching packed/unpacked read form, and mutable
declaration for writes. Operands use the separate `consume_fields` matcher.

`interp_struct_get_operands` and `interp_struct_set_operands` are the real main
operational/certified-dispatch entry points. The reference is checked against
the expected canonical declaration, not source-index or canonical-ID equality.
`gc_struct_subtyping_properties.v` proves field-prefix compatibility along
multi-edge declared paths: immutable fields are covariant; mutable fields have
exactly equal storage types. Objects may have extra inherited fields.
`gcinst_inherited_field` derives payload acceptance at the actual and expected
closed descriptors. Packed reads sign/zero extend i8/i16; packed writes truncate.

Writes replace the actual object's payload in `s_gc`, preserve its canonical
identity and cached mutabilities, and preserve immutable/unrelated fields.
`store_typing_struct_set_operands`, used by main reduction preservation, proves
typing of the concrete updated store. Null references trap. Missing fields,
wrong declaration kind and immutable writes are validation errors, not traps.
Both main checker-reflection directions, certified interpreter failure
exclusion, store/operand preservation, progress and extracted safety include
these instructions.

Allocating GC constructors are not routed through the existing pure constant
evaluator. Stateful initializer support remains unfinished; main struct
instruction support does not imply allocating-constant or full GC support.

### Stateful allocating struct initializers

The main `interp_global_chain` now calls `interp_init_expr`, which returns
`option (store_record * value)`. `interp_init_step` and `interp_init_stack`
thread each actual constructor's store through the rest of the expression.
The pure `interp_const_step/stack/get_const` interfaces remain pure.
`interp_elem_exprs` and `get_elem_inits` thread stores left-to-right across
expressions and segments; final module allocation starts with the resulting
GC heap while preserving the previewed component addresses. Allocations are
neither replayed in the final store nor discarded.

`initializer_typing` independently relates a produced source type to the
expected type with `field_operand_matches`. `initializer_type_checker_correct`
proves equivalence for the actual result checker, including same-binding
non-null-to-nullable refinement. Actual global allocation also checks the value
against the closed expected descriptor in the updated store.

`constant_evaluation.v` proves reduction soundness of these actual executable
entry points and of the sequential global/element relations, append-only heap
growth, and store extension. `init_struct_checker_step_complete` proves checked
constructor progress and typed operands/results under a canonical producer
preview; `initializer_struct_new_typed` uses checked declaration agreement
without assuming the not-yet-allocated full instance is already typed.

`initializer_progress.v` proves whole-expression completion, typed results in
the returned store, preservation of old/new heap objects, and sequential
global/element completion with a growing producer environment. Its
`initializer_nonallocating_corollary` recovers the pure evaluator only on the
actual nonallocating instruction domain. The old pure administrative
preservation theorem remains unchanged; its source-fragment corollaries now
explicitly require that domain.

The relational `instantiate` contract now contains real preview allocation,
`global_init_chain`, `elements_init_chain` and final component allocation from
the returned heap, not replay in a final store. `module_runtime_instance` and
`module_init_frame` are shared definitions in `instantiation_spec.v`.
`interp_instantiate_imp_instantiate` proves executable-to-relational phase
soundness. `interp_instantiate_complete` retains its validated-module,
typed-import and canonical-import premises and derives completion of the
actual allocating execution without initializer-success assumptions.

`initializer_reduction.v` proves backwards evaluator correspondence for core
constant reductions, then actual relational global/element phase typing.
`initializer_module_properties.v` derives phase invariants from checked modules
and imports. Preview-to-final value and heap typing uses equal canonical
function identity projections, equal registries and the **same allocated heap**,
not equality of closures or the original input heap.

`instantiation_sound_with_code` retains its original premises and proves final
store typing, original-to-final extension, final frame typing and the actual
pending element/data/start configuration. The downstream
`closed_extraction_safety.v` wrappers and finite-execution safety build against
this stateful endpoint. No initializer-success or output-typing assumption is
added. Full build, forced tests and independent kernel checks pass, including
the new reduction/module lemmas and the whole extracted-safety chain.

Production and the pinned final-spec reference pass **50 cases, 90/90 commands**.
Actual final-heap extraction passes **1452/1452**, including shared global/table
aliases and distinct fresh allocations; prior gates remain enabled.

The target constant set was checked against the pinned final Core 3.0
reference's `valid/valid.ml:is_const`: numeric/vector literals, i32/i64
add/sub/mul, `ref.null`, `ref.func`, `ref.i31`, immutable `global.get`,
`struct.new/default`, `array.new/default/fixed` and the external conversions.
Field accesses/mutations, array accesses/bulk operations and casts are not
constant instructions. Only the supported struct constructors have been
added here; arrays and external conversions remain unfinished.

### Main reference tests and casts

`BI_ref_test : reference_type -> basic_instruction` and
`BI_ref_cast : reference_type -> basic_instruction` are main instructions,
not a standalone API. Binary subopcodes `0xfb 20/21` and `0xfb 22/23` encode
the non-null/nullable target variants with an s33 heap-type immediate.
The main checker uses `source_heap_top` to classify indexed declarations by
composite kind and accepts reference operands in the target's hierarchy,
including bottom/unreachable stacks. Reflection is proved in both directions.

The main interpreter closes the target under the executing instance's names
and uses canonical runtime matching. `ref.cast` succeeds with the refined
reference or traps; `ref.test` produces i32 zero/one. Before dynamic matching,
`typing.v:cast_reference` normalizes null annotations to **their own**
hierarchy's bottom (`none`, `nofunc`, `noextern`, `noexn`). A producer's broad
null annotation is not its dynamic object type; it must not cause a nullable
cast to a narrower type in the same hierarchy to fail. Non-null function
references retain actual canonical identity, not just expanded signatures.
Neither instruction is accepted as a constant expression.

`gc_cast_properties.v:reference_cast_checker_correct` proves equivalence with
declarative canonical closed matching. It also proves null normalization
idempotence/hierarchy preservation, abstract instruction binary round trips,
indexed boundary round trips and malformed-input rejection. Main preservation,
progress, actual extracted-entry safety and instantiation proofs include these
instructions. `tests/gc_cast_binary.py` runs the same binary-only assertions on
production and the pinned Core 3.0 reference, including cross-instance group
identity and identical-group canonicalization.

This slice does not supply struct/array runtime instances, aggregate allocation,
packed-field access, aggregate mutation/bulk operations, branch casts, external
conversions or GC constant constructors.

- **Typed references / tail calls:** close the expected signature in the
  consumer's names, use actual canonical IDs/expansion and
  `defined_function_matches_variance`/`closed_function_operand_inversion`, then
  lift concrete signatures to administrative operands. Do not equate raw source
  signatures, matching IDs, or arbitrary source indices.
- **Tables / memory:** retain closed stored descriptors and all limits, index,
  value-order, zero-count, width and resource-policy contracts. This bridge does
  not implement another proposal's width/storage changes.
- **EH:** reuse the shared identity/closing interfaces; tag execution/import
  integration is not claimed finished. Do not remove portability guards merely
  because the base bridge compiles.
- **Extended constants:** migrate to canonical matching and the actual registered
  preview allocation. The exact `fe3c7ea` pending-code/execution proof ideas were
  adapted; no unconstrained branch tip was imported.

Verified gates: full `dune build -j 1`, forced `dune test -j 1 --force`,
independent `coqchk`, extraction 1347/1347, vectors 3/3, references 19/19,
i31 48/48, sequential initializers 15/15, storage/null 14/14, recursive
declarations 25/25, canonical import boundary 2/2 semantic cases (5/5 commands),
strict assertion stages 4 positive/6 negative, constants 22/22, runner suites.
See `tests/gc_import_boundary.md` for exact final-spec/reference provenance.

The unchanged dependent table-reference script gate is **not passing**:
the installed script parser rejects `module definition` before validation.
Use existing external **binary** projection paths for subsequent feature work;
do not count this as semantic success or implement deferred text here.
Non-null indexed instruction typing, GC aggregates/casts and full conformance
remain unfinished. Text and relaxed SIMD remain excluded.
