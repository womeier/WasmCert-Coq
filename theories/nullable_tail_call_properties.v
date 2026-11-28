(** Tail-owned composition of the published nullable indexed-call rules.
    These results do not implement positive ref.func typing or indexed-to-
    abstract source subtyping. Null lowering uses the caller's checked names. *)
From Stdlib Require Import List NArith.
From parseque Require Import Parseque.
From mathcomp Require Import ssreflect ssrbool.
From Wasm Require Import typing type_checker_reflects_typing opsem
  binary_format_parser
  binary_format_print_encoding binary_format_expression_print
  tail_call_code_properties binary_locals_printer_properties
  binary_format_source_value_properties.

Section Tail.
Context `{ho : host}.

Lemma nullable_tail_source_typing C index outputs returns :
  source_heap_scopedb C.(tc_types) (HT_type index) ->
  lookup_function_type C.(tc_types) index = Some (Tf nil outputs) ->
  C.(tc_return) = Some returns ->
  values_subtyping outputs returns ->
  be_typing C (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil)
    (Tf nil returns).
Proof.
  intros Scoped Lookup Return Covariant.
  change (be_typing C
    ((BI_ref_null (HT_type index) :: nil) ++ (BI_return_call_ref index :: nil))
    (Tf nil returns)).
  eapply bet_composition.
  - by apply bet_ref_null.
  - apply bet_return_call_ref with (inputs := nil) (outputs := outputs)
      (before := nil) (returns := returns); assumption.
Qed.

Corollary nullable_tail_validator_accepts C index outputs returns :
  source_heap_scopedb C.(tc_types) (HT_type index) ->
  lookup_function_type C.(tc_types) index = Some (Tf nil outputs) ->
  C.(tc_return) = Some returns ->
  values_subtyping outputs returns ->
  type_checker.b_e_type_checker C
    (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil) (Tf nil returns).
Proof.
  intros Scoped Lookup Return Covariant.
  apply/b_e_type_checker_reflects_typing.
  exact (nullable_tail_source_typing _ _ _ _ Scoped Lookup Return Covariant).
Qed.

Lemma lowered_nullable_tail_traps hs s f index heap :
  lower_source_null s f.(f_inst) (HT_type index) =
    Some (VAL_ref_null heap) ->
  reduce hs s f (AI_basic (BI_ref_null (HT_type index)) :: nil)
    hs s f (AI_ref_null heap :: nil) /\
  reduce hs s f (AI_ref_null heap :: AI_basic (BI_return_call_ref index) :: nil)
    hs s f (AI_trap :: nil).
Proof.
  intros Lowered. split.
  - apply r_ref_null with (ref := VAL_ref_null heap). exact Lowered.
  - apply r_return_call_ref_null.
Qed.

End Tail.

Lemma nullable_tail_expression_domain index :
  source_heap_binary_wf (HT_type index) ->
  expression_binary_wf (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil).
Proof.
  intro Bound.
  apply EBW_cons.
  - apply IBW_atomic, ABW_ref_null. exact Bound.
  - apply EBW_cons; [|constructor].
    apply IBW_atomic, ABW_return_call_ref. exact Bound.
Qed.

Corollary nullable_tail_nonempty_locals_code_roundtrip type locals index :
  source_heap_binary_wf (HT_type index) ->
  (N.of_nat (List.length locals) < 4294967296)%N ->
  List.Forall printable_local_type locals ->
  (N.of_nat (List.length (binary_format_printer.binary_of_code_func locals
    (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil))) <= 4294967295)%N ->
  binary_format_parser.run
    (binary_format_printer.binary_of_code (Build_module_func type locals
      (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil)))
    (fun n => (binary_format_parser.parse_code :
      Parser (SizedList Byte.byte) Byte.byte option
        binary_format_parser.module_func_without_type n)) =
  Some (locals, (BI_ref_null (HT_type index) :: BI_return_call_ref index :: nil)).
Proof.
  intros Bound Count Locals Size.
  apply code_locals_roundtrip_from_shared; try assumption.
  now apply nullable_tail_expression_domain.
Qed.
