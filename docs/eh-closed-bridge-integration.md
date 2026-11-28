# EH adaptation of the exact shared closed bridge

Integration base: `3687537488d2c3eabbc7a6cb54f010caa5b0e558`.
The integrated tree passes full serial build, forced tests and independent
kernel checking of preservation, validation, instantiation/extraction safety,
annotation regressions and whole-module codec proofs. The assumption audit
adds no axioms or admissions; inherited library assumptions and existing SIMD
operation parameters remain visible.

## Runtime tag and payload boundary

`tag_closed_parameters` resolves a store tag address through `s_tag_ids` and
requires canonical expansion to `Closed_ft parameters []`. Operational throw
dispatch and `exninst_typing` use these closed parameters. The source `s_tags`
cache is not the payload typing authority.

Tag imports use `CET_tag` and two-way `defined_type_equiv` in the actual extended
registry. `checked_tag_import_view` derives both payload matching directions
from canonical function variance, actual tag identity and the expected
declaration's checked closing. It does not identify source signatures.

`registered_tag_signature`, `imported_tag_views` and `defined_tag_view` establish
the instance tag views used by allocation soundness. They preserve imported-tag
address order and local canonical identities.

## Closed preservation

`close_catch_clause_typing` and `close_catch_clauses_typing` translate all four
source catch forms into closed handler premises. The implicit `try_table` label
is inside the handler; handlers do not become branch labels.

Matching catches emit the actual exception's canonical field vector using the
main closed `e_typing` bridge, compose its directed matching with the catch's
closed stack subtyping and then branch. Reference-bearing catches append a
checked non-null exception reference. Ordered nonmatching search retains the
remaining catch list.

The main closed basic judgment has direct `cbet_br` and `cbet_return` rules
checked against the actual closed label/return slots. These avoid requiring a
source spelling for a canonical runtime branch intermediate. `CO_bot` remains
proof-stack-only, not a runtime descriptor or accepted operand value.

`closable_source_subtyping_closed` replaces the invalid source-equality
shortcut. Source `noexn`/`exn` and nullability widening are transported as genuine
closed stack subtyping.

## Extension invariants

`tag_closed_parameters_extension` preserves successful tag expansion through
store extension. `instance_tag_view_extension`, `closed_catches_extension` and
`exninst_typing_extension` preserve tag views, handler premises and allocated
exception fields in the extended registry.

General value-world transport also requires agreement of the exception store,
not just functions and the canonical registry. Sequential initializer
environments record this invariant explicitly.

## Validation accounting

The declarative source-annotation contract now follows final-spec pin
`d7aada502455b3d9176ca4cbe48be4724d511d2a` (`valid/types.rst` and
`valid/instructions.rst`). `source_value_wellformed` independently specifies
numeric/vector/reference annotations and existing concrete heap indices;
it has no bottom constructor. `module_source_annotations_wellformed` applies
this domain to collected explicit occurrences, including unreachable code.
`source_annotation_closing_reflection` and
`module_source_annotations_reflection` prove correspondence with the unchanged
production guards under a registered source/canonical identity map.
Locals-closing requirements are derived from this domain.

`instruction_annotation_shape` separately specifies singleton typed-select
annotations and function-kind block indices, recursively through structured
instructions. `typed_instruction_annotation_shapes` and
`module_function_annotation_shapes` derive these constraints from declarative
instruction/component typing. Validator soundness and completeness compile
with the corrected `module_typing` contract, without assuming checker acceptance.

The former counterexample regression now proves declarative rejection of the
illegal explicit-bottom module while retaining its internal component-typing
derivation. Valid unreachable unannotated select, typed select, locals and
blocks have executable positive controls. Parsed-module annotation-domain and
function-shape results require full validation: parsing alone does not establish
index scope.

The integrated binary gates pass **489/489 official commands**, with **18 mapped
text-only deferrals**, and **10/10 indexed payload probes**, with zero
infrastructure errors. The indexed cases include different source indices for
the same canonical payload, rejection of different canonical identities at the
same source index, and actual indexed-null local-default/call/throw/catch
transport. The former **7 PASS / 3 FAIL** result is historical, not current.
Deferred text commands are not passes. Text-specific implementation/proofs and
relaxed SIMD remain outside this increment.
