(** Source annotations must be valid even in unreachable code.  This contract
    is independent of stack typing, closing to CO_bot, and parser acceptance. *)
From Stdlib Require Import List Bool NArith.
From Wasm Require Import datatypes.
Import ListNotations.

Definition source_annotation_valid (types : type_context) (value : value_type) : Prop :=
  match value with
  | T_num _ | T_vec _ => True
  | T_ref reference =>
      match reference.(ref_heap) with
      | HT_type index => exists declaration,
          List.nth_error types (N.to_nat index) = Some declaration
      | _ => True
      end
  | T_bot => False
  end.

Definition source_annotation_validb (types : type_context) (value : value_type) : bool :=
  match value with
  | T_num _ | T_vec _ => true
  | T_ref reference =>
      match reference.(ref_heap) with
      | HT_type index =>
          match List.nth_error types (N.to_nat index) with
          | Some _ => true | None => false
          end
      | _ => true
      end
  | T_bot => false
  end.

Lemma source_annotation_validb_correct types value :
  source_annotation_validb types value = true <-> source_annotation_valid types value.
Proof.
  destruct value as [number|vector|[nullable heap]|]; simpl; try tauto;
    try (split; [discriminate|contradiction]).
  destruct heap; simpl; try tauto.
  destruct (List.nth_error types (N.to_nat t)) as [declaration|].
  - split; [intro; eexists; reflexivity|intro; reflexivity].
  - split; [discriminate|intros [declaration Impossible]; discriminate].
Qed.

Definition type_index_annotation index := T_ref (Ref_type false (HT_type index)).

Definition block_annotations block :=
  match block with
  | BT_id index => [type_index_annotation index]
  | BT_valtype (Some value) => [value]
  | BT_valtype None => []
  end.

Fixpoint instruction_annotations (instruction : basic_instruction) : list value_type :=
  match instruction with
  | BI_block block body | BI_loop block body =>
      block_annotations block ++ List.concat (List.map instruction_annotations body)
  | BI_if block yes no =>
      block_annotations block ++ List.concat (List.map instruction_annotations yes) ++
        List.concat (List.map instruction_annotations no)
  | BI_select (Some values) => values
  | BI_ref_null heap => [T_ref (Ref_type true heap)]
  | BI_call_indirect _ index | BI_return_call_indirect _ index
  | BI_call_ref index | BI_return_call_ref index => [type_index_annotation index]
  | _ => []
  end.

Definition expression_annotations body :=
  List.concat (List.map instruction_annotations body).

Definition table_annotations table :=
  T_ref table.(modtab_type).(tt_elem_type) ::
    match table.(modtab_init) with
    | Some body => expression_annotations body | None => []
    end.

Definition global_annotations global :=
  global.(modglob_type).(tg_t) :: expression_annotations global.(modglob_init).

Definition element_annotations element :=
  T_ref element.(modelem_type) ::
    (List.concat (List.map expression_annotations element.(modelem_init)) ++
      match element.(modelem_mode) with
      | ME_active _ offset => expression_annotations offset | _ => []
      end).

Definition data_annotations data :=
  match data.(moddata_mode) with
  | MD_active _ offset => expression_annotations offset | _ => []
  end.

Definition import_annotations import :=
  match import.(imp_desc) with
  | MID_func index => [type_index_annotation index]
  | MID_table table => [T_ref table.(tt_elem_type)]
  | MID_global global => [global.(tg_t)]
  | MID_mem _ => []
  end.

Definition function_annotations function :=
  type_index_annotation function.(modfunc_type) ::
    (function.(modfunc_locals) ++ expression_annotations function.(modfunc_body)).

Definition module_source_annotations (m : module) :=
  List.concat (List.map import_annotations m.(mod_imports)) ++
  List.concat (List.map function_annotations m.(mod_funcs)) ++
  List.concat (List.map table_annotations m.(mod_tables)) ++
  List.concat (List.map global_annotations m.(mod_globals)) ++
  List.concat (List.map element_annotations m.(mod_elems)) ++
  List.concat (List.map data_annotations m.(mod_datas)).

Definition module_annotations_valid m : Prop :=
  List.Forall (source_annotation_valid (List.concat m.(mod_types)))
    (module_source_annotations m).

Definition module_annotations_validb m : bool :=
  List.forallb (source_annotation_validb (List.concat m.(mod_types)))
    (module_source_annotations m).

Theorem module_annotations_validb_correct m :
  module_annotations_validb m = true <-> module_annotations_valid m.
Proof.
  unfold module_annotations_validb, module_annotations_valid.
  generalize (module_source_annotations m) as annotations.
  intro annotations; induction annotations as [|value rest IH]; simpl.
  - split; [intro; constructor|intro; reflexivity].
  - rewrite Bool.andb_true_iff, source_annotation_validb_correct, IH.
    split; [intros [Head Tail]; constructor; assumption|].
    intro Valid; inversion Valid; auto.
Qed.
