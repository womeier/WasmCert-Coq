(** Source-bottom is a proof operand, not a serializable source annotation.
    Keep the distinction visible when relating component typing to the full
    production module validator. *)
From Wasm Require Import instantiation_func typing properties.
From Wasm Require Import module_validation_complete binary_format_parser.
From Wasm Require Import interp_instantiate_sound.
From Wasm Require Import source_local_properties.
From Stdlib Require Import List NArith.
Import ListNotations.
Open Scope N_scope.

Definition source_bottom_annotation_module : module :=
  Build_module [[Sub_type true [] (Comp_func (Tf [] []))]]
    [Build_module_func 0 [] [BI_unreachable; BI_select (Some [T_bot]); BI_drop]]
    [] [] [] [] [] None [] [] [].

Section Boundary.
Context `{ho : host}.

Lemma source_bottom_annotation_body C :
  be_typing C [BI_unreachable; BI_select (Some [T_bot]); BI_drop] (Tf [] []).
Proof.
  eapply bet_composition with (t2s := [T_bot])
    (es := [BI_unreachable; BI_select (Some [T_bot])]).
  - eapply bet_composition with (t2s := [T_bot; T_bot; T_num T_i32])
      (es := [BI_unreachable]).
    + apply bet_unreachable.
    + apply bet_select_Some.
  - apply bet_drop.
Qed.

Example source_bottom_annotation_component_typing :
  module_components_typing source_bottom_annotation_module [] [].
Proof.
  unfold module_components_typing, source_bottom_annotation_module.
  exists [Tf [] []], [], [], [], [], [].
  repeat split; try constructor; try reflexivity.
  - constructor.
  - unfold module_func_typing. simpl.
    split; [reflexivity|].
    split; [apply source_bottom_annotation_body|discriminate].
  - constructor.
Qed.

Example source_bottom_annotation_declarative_rejection :
  ~ module_typing source_bottom_annotation_module [] [].
Proof.
  intros [[registry [ids [Closed [Identities [Runtime Annotations]]]]] Components].
  unfold module_source_annotations_wellformed in Annotations.
  assert (Member : In T_bot (module_source_types source_bottom_annotation_module)).
  { simpl. now right; left. }
  apply Forall_forall with (x := T_bot) in Annotations; [inversion Annotations|exact Member].
Qed.

Example source_bottom_annotation_production_rejection :
  fst (module_type_checker source_bottom_annotation_module) = None.
Proof. vm_compute. reflexivity. Qed.

Definition unreachable_control locals body : module :=
  Build_module [[Sub_type true [] (Comp_func (Tf [] []))]]
    [Build_module_func 0 locals body] [] [] [] [] [] None [] [] [].

Example valid_unreachable_unannotated_select :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_select None; BI_drop])) = Some ([], []).
Proof. vm_compute. reflexivity. Qed.

Example valid_unreachable_typed_select :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_select (Some [T_num T_i32]); BI_drop])) =
    Some ([], []).
Proof. vm_compute. reflexivity. Qed.

Example valid_unreachable_local_and_block :
  fst (module_type_checker
    (unreachable_control [T_num T_i32]
      [BI_unreachable; BI_block (BT_valtype (Some (T_num T_i32))) [BI_unreachable];
       BI_drop])) = Some ([], []).
Proof. vm_compute. reflexivity. Qed.

Example illegal_unreachable_local_annotation :
  fst (module_type_checker (unreachable_control [T_bot] [BI_unreachable])) = None.
Proof. vm_compute. reflexivity. Qed.

Example illegal_unreachable_block_annotation :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_block (BT_valtype (Some T_bot))
       [BI_unreachable]; BI_drop])) = None.
Proof. vm_compute. reflexivity. Qed.

Example illegal_unreachable_multivalue_select_annotation :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable;
      BI_select (Some [T_num T_i32; T_num T_i32]); BI_drop; BI_drop])) = None.
Proof. vm_compute. reflexivity. Qed.

Example valid_unreachable_indexed_block :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_block (BT_id 0) [BI_unreachable]])) =
    Some ([], []).
Proof. vm_compute. reflexivity. Qed.

Example illegal_unreachable_heap_index :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_ref_null (HT_type 1); BI_drop])) = None.
Proof. vm_compute. reflexivity. Qed.

Example illegal_unreachable_block_index :
  fst (module_type_checker
    (unreachable_control [] [BI_unreachable; BI_block (BT_id 1) [BI_unreachable]])) = None.
Proof. vm_compute. reflexivity. Qed.

(** Parsing establishes syntax, not index scope. Full validation additionally
    establishes the independent declarative annotation domain. *)
Theorem validated_final_binary_annotation_domain bytes m imports exports message :
  run_parse_module bytes = Some m ->
  module_type_checker m = (Some (imports, exports), message) ->
  module_source_annotations_wellformed m.
Proof.
  intros Parsed Validated.
  apply module_type_checker_sound in Validated.
  destruct Validated as [[registry [ids [Closed [Identities [Runtime Annotations]]]]] _].
  exact Annotations.
Qed.

Theorem validated_final_binary_function_annotation_shapes bytes m imports exports message :
  run_parse_module bytes = Some m ->
  module_type_checker m = (Some (imports, exports), message) ->
  Forall (fun f => Forall (instruction_annotation_shape (List.concat m.(mod_types)))
    f.(modfunc_body)) m.(mod_funcs).
Proof.
  intros Parsed Validated.
  apply module_type_checker_sound in Validated.
  exact (module_function_annotation_shapes m imports exports Validated).
Qed.

End Boundary.
