(** Indexed reference calls use the caller's closed declaration, not a dynamic
    signature check and not a raw source index as runtime identity. *)
From Wasm Require Import typing properties closed_typing_properties
  closed_context_properties gc_runtime_type_properties
  gc_function_subtyping_properties closed_operand_properties
  gc_declaration_typing gc_declaration_typing_properties gc_types
  gc_type_context gc_type_context_properties opsem.
From mathcomp Require Import ssreflect ssrbool seq.
From Stdlib Require Import List NArith Lia.
Import ListNotations.

Section Calls.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Lemma caller_function_reference_type s inst instance_source base source locals labs ret
    index inputs outputs :
  inst_typing s inst = Some instance_source ->
  close_t_context instance_source = Some base ->
  close_t_context source = Some (upd_local_label_return base locals labs ret) ->
  lookup_function_type source.(tc_types) index = Some (Tf inputs outputs) ->
  exists id closed_inputs closed_outputs,
    gc_type_context.close_value_type source.(tc_defined_types) 0
      (T_ref (Ref_type true (HT_type index))) =
      Some (CV_ref true (CH_defined (CT_def id))) /\
    gc_type_context.close_function_type source.(tc_defined_types) 0
      (Tf inputs outputs) = Some (Closed_ft closed_inputs closed_outputs) /\
    gc_type_context.expand_function_type s.(s_types) id =
      Some (Closed_ft closed_inputs closed_outputs).
Proof.
  intros Instance Base Source Lookup.
  pose proof (close_context_types Source) as Types.
  cbn [upd_local_label_return upd_local upd_label upd_return tc_types] in Types.
  rewrite <-Types, (close_context_types Base) in Lookup.
  rewrite <-(inst_typing_type_lookup index Instance) in Lookup.
  destruct (inst_typing_function_expansion_agreement _ _ _ _ _ Instance Lookup)
    as [id [[closed_inputs closed_outputs] [Resolved [Closed Expanded]]]].
  pose proof (close_context_names _ _ Source) as Names.
  cbn [upd_local_label_return upd_local upd_label upd_return tc_defined_types] in Names.
  rewrite (close_context_names _ _ Base) (inst_typing_names _ _ _ Instance) in Names.
  exists id, closed_inputs, closed_outputs.
  rewrite <-Names. split; [|auto].
  unfold gc_type_context.close_value_type, gc_type_context.close_heap_type,
    gc_type_context.close_type_index.
  cbn [ref_heap ref_nullable].
  unfold resolve_inst_type, lookup_N in Resolved.
  destruct (N.ltb index (N.of_nat (length (inst_defined_types inst)))) eqn:Bound.
  - rewrite Resolved. reflexivity.
  - apply N.ltb_ge in Bound.
    have Missing : List.nth_error (inst_defined_types inst) (N.to_nat index) = None.
    { apply List.nth_error_None.
      lia. }
    rewrite Missing in Resolved. discriminate.
Qed.

Lemma reference_call_operand_typing s value actual expected inputs outputs left middle right :
  store_typing s ->
  closed_value_typing s value actual ->
  closed_instr_subtyping s.(s_types) (Closed_ft nil [CO_value actual])
    (Closed_ft left middle) ->
  closed_instr_subtyping s.(s_types) (Closed_ft (inputs ++ [CO_value expected]) outputs)
    (Closed_ft middle right) ->
  closed_value_typing s value expected.
Proof.
  intros Store Typed Literal Call.
  pose proof (closed_instr_empty_input_elim _ _ _ _ Literal) as Provided.
  destruct (closed_instr_required_inputs _ _ _ _ _ Call) as [prefix Required].
  assert (Aligned : closed_stack_results_subtyping s.(s_types)
    (left ++ [CO_value actual]) ((prefix ++ inputs) ++ [CO_value expected])).
  { rewrite <-List.app_assoc. eapply closed_stack_results_trans; eauto. }
  pose proof (closed_stack_suffix _ _ _ _ _ Aligned (Logic.eq_refl _)) as Suffix.
  inversion Suffix; subst.
  change (closed_operand_typing s value (CO_value expected) = true).
  eapply operand_subtyping_acceptance with (actual := CO_value actual);
    eauto using store_typing_canonical_registry.
Qed.

Lemma indexed_reference_operand_kind s names ref index :
  closed_operand_typing s (VAL_ref ref)
    (interpret_operand_type names (T_ref (Ref_type true (HT_type index)))) ->
  (exists heap, ref = VAL_ref_null heap) \/ (exists address, ref = VAL_ref_func address).
Proof.
  destruct ref as [heap|address|address|payload].
  - intros _. left. by exists heap.
  - intros _. right. by exists address.
  all: unfold interpret_operand_type, close_operand_type,
    gc_type_context.close_value_type, gc_type_context.close_heap_type;
    cbn [ref_heap ref_nullable].
  all: destruct (gc_type_context.close_type_index names 0 index) as [use|];
    cbn [option_map closed_operand_typing]; try discriminate.
  all: destruct use;
    unfold closed_value_typing, typeof_closed_value, typeof_closed_ref;
    simpl; rewrite ?Bool.andb_false_r; try discriminate.
  all: unfold gc_declaration_typing.defined_heap_kind.
  all: destruct (gc_type_context.expand_defined_type (s_types s) d) as [declaration|];
    simpl; rewrite ?Bool.andb_false_r; try discriminate.
  all: destruct (subtype_composite declaration); discriminate.
Qed.

Lemma reference_call_stack_kind s names ref index values actual before outputs result :
  store_typing s ->
  closed_values_typing s (seq.rev (VAL_ref ref :: values)) actual ->
  closed_instr_subtyping s.(s_types)
    (Closed_ft (before ++ [interpret_operand_type names
      (T_ref (Ref_type true (HT_type index)))]) outputs)
    (Closed_ft (lift_closed_result_type actual) result) ->
  (exists heap, ref = VAL_ref_null heap) \/ (exists address, ref = VAL_ref_func address).
Proof.
  intros Store Values Subtype.
  assert (Top : closed_operands_typing s [VAL_ref ref]
      [interpret_operand_type names (T_ref (Ref_type true (HT_type index)))] = true).
  { change (closed_operands_typing s (seq.rev [VAL_ref ref])
      [interpret_operand_type names (T_ref (Ref_type true (HT_type index)))] = true).
    eapply closed_operand_top_suffix with (top := [VAL_ref ref]) (rest := values);
      eauto using store_typing_canonical_registry. }
  simpl in Top. rewrite Bool.andb_true_r in Top.
  exact (indexed_reference_operand_kind _ _ _ _ Top).
Qed.

End Calls.

(** Equality-identity API retained for existing clients; dispatch above also
    supports declared canonical subtyping through operand inversion. *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Lemma inst_typing_function_indices s inst C :
  inst_typing s inst = Some C ->
  tc_func_type_indices C = tc_func_type_indices inst.(inst_context) /\
  all2 (instance_function_index_view s inst.(inst_defined_types))
    inst.(inst_funcs) C.(tc_func_type_indices).
Proof.
  unfold inst_typing. move => Typed. remove_bools_options.
  by split.
Qed.

Theorem reference_function_declared_principal s inst C function_index type_index address :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_N inst.(inst_funcs) function_index = Some address ->
  lookup_N C.(tc_func_type_indices) function_index = Some type_index ->
  exists id,
    resolve_inst_type inst type_index = Some id /\
    closed_value_typing s (VAL_ref (VAL_ref_func address))
      (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Store Instance Address TypeIndex.
  destruct (inst_typing_function_indices Instance) as [_ Indices].
  eapply all2_projection in Indices; [|exact Address|exact TypeIndex].
  unfold instance_function_index_view in Indices.
  destruct (lookup_func_defined_type s address) as [actual|] eqn:Actual;
    last discriminate.
  destruct (lookup_N (inst_defined_types inst) type_index) as [expected|] eqn:Expected;
    last discriminate.
  exists expected. split; first exact Expected.
  have Identities := inst_typing_identities Instance.
  apply source_type_identitiesb_correct in Identities.
  destruct (Forall2_nth_impl' Identities Expected)
    as [declaration [_ [closed [_ ExpandedExpected]]]].
  have ValidExpected : defined_type_validb (s_types s) expected = true.
  { unfold expand_defined_type in ExpandedExpected.
    unfold defined_type_validb.
    destruct (lookup_defined_type (s_types s) expected); [reflexivity|discriminate]. }
  have ActualLookup := Actual.
  unfold lookup_func_defined_type in ActualLookup.
  destruct (lookup_N (s_funcs s) address) as [fi|] eqn:Function; last discriminate.
  destruct (store_typing_function_expansion_agreement _ _ _ Store Function)
    as [actual_id [signature [Identity [_ ExpandedActual]]]].
  rewrite Actual in Identity. injection Identity as <-.
  have ValidActual : defined_type_validb (s_types s) actual = true.
  { unfold expand_function_type, expand_defined_type in ExpandedActual.
    unfold defined_type_validb.
    destruct (lookup_defined_type (s_types s) actual); [reflexivity|discriminate]. }
  unfold closed_value_typing, typeof_closed_value, typeof_closed_ref.
  rewrite Actual /= ValidActual.
  rewrite ValidExpected /=.
  exact Indices.
Qed.

Lemma reference_call_expected_operand inst index id nullable :
  resolve_inst_type inst index = Some id ->
  close_value_type inst.(inst_defined_types) 0
    (T_ref (Ref_type nullable (HT_type index))) =
  Some (CV_ref nullable (CH_defined (CT_def id))).
Proof.
  unfold resolve_inst_type, lookup_N.
  intro Lookup.
  assert (Bound : (index < N.of_nat (length inst.(inst_defined_types)))%N).
  { assert (B : (N.to_nat index < length inst.(inst_defined_types))%nat).
    { apply nth_error_Some. rewrite Lookup. discriminate. }
    lia. }
  unfold close_value_type, close_heap_type. simpl.
  rewrite (close_type_index_prior _ _ _ _ Bound Lookup). reflexivity.
Qed.

Theorem reference_call_target_signature s inst C index expected address id :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_function_type inst.(inst_types) index = Some expected ->
  resolve_inst_type inst index = Some id ->
  lookup_func_defined_type s address = Some id ->
  exists fi signature,
    lookup_N s.(s_funcs) address = Some fi /\
    close_function_type inst.(inst_defined_types) 0 expected = Some signature /\
    close_function_type (funcinst_type_names fi) 0 (cl_type fi) = Some signature /\
    expand_function_type s.(s_types) id = Some signature.
Proof.
  intros Store Instance Expected Resolved Target.
  destruct (inst_typing_function_expansion_agreement _ _ _ _ _ Instance Expected)
    as [expected_id [signature [Identity [Closed Expanded]]]].
  rewrite Resolved in Identity. injection Identity as Same. subst expected_id.
  pose proof Target as TargetLookup.
  unfold lookup_func_defined_type in TargetLookup.
  destruct (lookup_N s.(s_funcs) address) as [fi|] eqn:Function;
    [|discriminate].
  destruct (store_typing_function_expansion_agreement _ _ _ Store Function)
    as [actual_id [actual_signature [Actual [ActualClosed ActualExpanded]]]].
  rewrite Target in Actual. injection Actual as Same. subst actual_id.
  rewrite Expanded in ActualExpanded.
  injection ActualExpanded as Same. subst actual_signature.
  exists fi, signature. repeat split; assumption.
Qed.

Theorem reference_call_target_signature_extension s s' inst C index expected address id :
  store_typing s ->
  store_extension s s' ->
  inst_typing s inst = Some C ->
  lookup_function_type inst.(inst_types) index = Some expected ->
  resolve_inst_type inst index = Some id ->
  lookup_func_defined_type s address = Some id ->
  exists fi signature,
    lookup_N s'.(s_funcs) address = Some fi /\
    lookup_func_defined_type s' address = Some id /\
    close_function_type inst.(inst_defined_types) 0 expected = Some signature /\
    close_function_type (funcinst_type_names fi) 0 (cl_type fi) = Some signature /\
    expand_function_type s'.(s_types) id = Some signature.
Proof.
  intros Store Extension Instance Expected Resolved Target.
  destruct (reference_call_target_signature Store Instance Expected Resolved Target)
    as [fi [signature [Function [Closed [ActualClosed Expanded]]]]].
  exists fi, signature. split.
  - now apply (store_extension_lookup_func Extension).
  - split.
    + now apply (store_extension_native_function_identity _ _ _ _ Extension).
    + split; [exact Closed |]. split; [exact ActualClosed |].
      now apply (store_extension_function_expansion _ _ _ _ Extension).
Qed.

Theorem reference_call_dispatch_signature s f C index expected address id hs :
  store_typing s ->
  inst_typing s f.(f_inst) = Some C ->
  lookup_function_type f.(f_inst).(inst_types) index = Some expected ->
  resolve_inst_type f.(f_inst) index = Some id ->
  lookup_func_defined_type s address = Some id ->
  (reduce hs s f [AI_ref address; AI_basic (BI_call_ref index)]
     hs s f [AI_invoke address] /\
   reduce hs s f [AI_ref address; AI_basic (BI_return_call_ref index)]
     hs s f [AI_return_invoke address]) /\
  exists fi signature,
    lookup_N s.(s_funcs) address = Some fi /\
    close_function_type f.(f_inst).(inst_defined_types) 0 expected = Some signature /\
    close_function_type (funcinst_type_names fi) 0 (cl_type fi) = Some signature /\
    expand_function_type s.(s_types) id = Some signature.
Proof.
  intros Store Instance Expected Resolved Target.
  split.
  - split; [apply r_call_ref | apply r_return_call_ref].
  - exact (reference_call_target_signature Store Instance Expected Resolved Target).
Qed.

End Host.
