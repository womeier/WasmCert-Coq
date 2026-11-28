(** A concrete boundary for final cross-module tag payload preservation.
    Registry portability does not transport source-indexed runtime values.
    These examples use the production registry, expansion, identity-map check,
    equivalence test and main values_typing judgment, without extra axioms. *)
From Wasm Require Import typing gc_type_context gc_declaration_typing
  gc_runtime_type_properties.
From Stdlib Require Import List NArith.
Import ListNotations.
Open Scope N_scope.

Definition payload_registry : canonical_registry :=
  [[Sub_type true [] (Comp_func (Closed_ft [] []))];
   [Sub_type true [] (Comp_func (Closed_ft [] [CV_num T_i32]))];
   [Sub_type true [] (Comp_func
     (Closed_ft [CV_ref true (CH_defined (CT_def (Def_type 0 0)))] []))]].

Definition payload_names_a : list defined_type :=
  [Def_type 0 0; Def_type 2 0].
Definition payload_names_b : list defined_type :=
  [Def_type 1 0; Def_type 0 0; Def_type 2 0].

Definition payload_source_a : type_context :=
  [Sub_type true [] (Comp_func (Tf [] []));
   Sub_type true [] (Comp_func (Tf [T_ref (Ref_type true (HT_type 0))] []))].
Definition payload_source_b : type_context :=
  [Sub_type true [] (Comp_func (Tf [] [T_num T_i32]));
   Sub_type true [] (Comp_func (Tf [] []));
   Sub_type true [] (Comp_func (Tf [T_ref (Ref_type true (HT_type 1))] []))].

Definition payload_types_a : result_type :=
  [T_ref (Ref_type true (HT_type 0))].
Definition payload_types_b : result_type :=
  [T_ref (Ref_type true (HT_type 1))].
Definition canonical_payload_types : list closed_value_type :=
  [CV_ref true (CH_defined (CT_def (Def_type 0 0)))].

Example payload_registry_is_valid :
  canonical_registry_validb payload_registry = true.
Proof. vm_compute. reflexivity. Qed.

Example payload_both_production_identity_maps_agree :
  source_type_identitiesb payload_registry payload_names_a
    payload_source_a payload_names_a = true /\
  source_type_identitiesb payload_registry payload_names_b
    payload_source_b payload_names_b = true.
Proof. vm_compute. split; reflexivity. Qed.

Example payload_both_source_signatures_close_to_same_tag :
  close_function_type payload_names_a 0 (Tf payload_types_a []) =
    Some (Closed_ft canonical_payload_types []) /\
  close_function_type payload_names_b 0 (Tf payload_types_b []) =
    Some (Closed_ft canonical_payload_types []) /\
  expand_function_type payload_registry (Def_type 2 0) =
    Some (Closed_ft canonical_payload_types []) /\
  defined_type_equiv payload_registry (Def_type 2 0) (Def_type 2 0) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Definition payload_bridge_store : store_record :=
  {| s_funcs := []; s_tables := []; s_mems := []; s_globals := [];
     s_elems := []; s_datas := []; s_tags := []; s_exns := [];
     s_types := payload_registry; s_tag_ids := [] |}.

Example payload_bridge_store_is_typed : store_typing payload_bridge_store.
Proof. split; [reflexivity |]; repeat split; constructor. Qed.

Definition source_indexed_null_payload : list value :=
  [VAL_ref (VAL_ref_null (HT_type 0))].

Example source_indexed_runtime_nulls_require_lowering :
  values_typing payload_bridge_store payload_names_a source_indexed_null_payload
    payload_types_a = false /\
  values_typing payload_bridge_store payload_names_b source_indexed_null_payload
    payload_types_b = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The bridge lowers the source null to a runtime hierarchy-bottom null.
    Distinct source indices close to the same canonical payload descriptor. *)
Definition lowered_null_payload : list value :=
  [VAL_ref (VAL_ref_null HT_nofunc)].

Example production_payload_null_lowering :
  lower_closed_null payload_registry (CH_defined (CT_def (Def_type 0 0))) =
    Some (VAL_ref_null HT_nofunc).
Proof. reflexivity. Qed.

Example lowered_payload_has_both_checked_source_views :
  closed_values_typing payload_bridge_store lowered_null_payload canonical_payload_types = true /\
  values_typing payload_bridge_store payload_names_a lowered_null_payload payload_types_a = true /\
  values_typing payload_bridge_store payload_names_b lowered_null_payload payload_types_b = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem closed_payload_transport_across_checked_names :
  forall fields,
    values_typing payload_bridge_store payload_names_a fields payload_types_a =
    values_typing payload_bridge_store payload_names_b fields payload_types_b.
Proof.
  intro fields. destruct fields as [|field fields]; first reflexivity.
  destruct fields; reflexivity.
Qed.

End Host.
