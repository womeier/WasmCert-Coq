(** Source-local well-formedness at the actual validation boundary.
    This uses the shared closing map and closed-type validity, not a second
    runtime descriptor or context-free source-index transport rule. *)
From Stdlib Require Import List NArith.
From Wasm Require Import datatypes instantiation_spec instantiation_func.
From Stdlib Require Import Lia.
From Wasm Require Import gc_declaration_typing_properties.

Lemma annotation_identity_map_domain registry names types :
  gc_declaration_typing.source_type_identitiesb registry names types names = true ->
  length names = length types /\
  Forall (fun id => gc_type_context.defined_type_validb registry id = true) names.
Proof.
  intro Identities. apply source_type_identitiesb_correct in Identities.
  split; [symmetry; now apply Forall2_length in Identities|].
  induction Identities as [|source id sources ids [declaration [Closed Expanded]] Tail IH].
  - constructor.
  - constructor; [|exact IH].
    unfold gc_type_context.expand_defined_type in Expanded.
    unfold gc_type_context.defined_type_validb.
    destruct (gc_type_context.lookup_defined_type registry id); [reflexivity|discriminate].
Qed.

Lemma source_heap_wellformed_index types index :
  source_heap_wellformed types (HT_type index) <->
  (N.to_nat index < length types)%nat.
Proof.
  split.
  - intro Wellformed; inversion Wellformed; subst.
    + exfalso; eapply H; reflexivity.
    + apply nth_error_Some. rewrite H0; discriminate.
  - intro Bound.
    destruct (nth_error types (N.to_nat index)) eqn:Lookup.
    + eapply shwf_index; exact Lookup.
    + apply nth_error_None in Lookup; lia.
Qed.

Lemma expanded_block_annotation_shape (C : t_context) bt signature :
  expand_t C bt = Some signature ->
  source_block_annotation_shape C.(tc_types) bt.
Proof.
  destruct bt; simpl; [intro Expanded; eexists; exact Expanded|trivial].
Qed.

Theorem typed_instruction_annotation_shapes C es signature :
  typing.be_typing C es signature ->
  Forall (instruction_annotation_shape C.(tc_types)) es.
Proof.
  intro Typed; induction Typed; simpl in *;
    try (constructor; [exact I|constructor]); try assumption.
  all: try (constructor; [eexists; reflexivity|constructor]).
  all: rewrite ?Forall_map in *.
  all: try (constructor; [split; [eapply expanded_block_annotation_shape; eassumption|
    eassumption]|constructor]).
  all: try (constructor; [split; [eapply expanded_block_annotation_shape; eassumption|
    split; eassumption]|constructor]).
  all: try (apply Forall_app; split; [assumption|constructor; [assumption|constructor]]).
  all: try constructor.
  all: cbn [instruction_annotation_shape]; rewrite ?Forall_map.
  all: try (solve [constructor]).
  all: try (split; [eapply expanded_block_annotation_shape; eassumption|eassumption]).
  all: try (split; [eapply expanded_block_annotation_shape; eassumption|split; eassumption]).
  all: apply Forall_app; split; assumption.
Qed.

Theorem module_function_annotation_shapes m imports exports :
  module_typing m imports exports ->
  Forall (fun f => Forall (instruction_annotation_shape (List.concat m.(mod_types)))
    f.(modfunc_body)) m.(mod_funcs).
Proof.
  intros [Declarations Components].
  destruct m.
  unfold module_components_typing in Components.
  destruct Components as [fts [tts [mts [gts [rts [dts
    [Types [Functions Rest]]]]]]]].
  induction Functions as [|f signature fs signatures Function Tail IH].
  - constructor.
  - constructor; [|exact IH].
    unfold module_func_typing in Function.
    destruct f as [index locals body].
    destruct signature as [args results].
    destruct Function as [Lookup [Body Defaults]].
    exact (typed_instruction_annotation_shapes _ _ _ Body).
Qed.

Theorem source_annotation_closing_reflection registry names types t :
  length names = length types ->
  Forall (fun id => gc_type_context.defined_type_validb registry id = true) names ->
  (source_local_closesb registry names t = true <->
   source_value_wellformed types t).
Proof.
  intros Length Registered.
  destruct t as [n|v|[nullable heap]|].
  - split; [intro; constructor|intro; reflexivity].
  - split; [intro; constructor|intro; reflexivity].
  - destruct heap; try (
      split; [intro; constructor; apply shwf_abstract; intros; discriminate|
      intro; reflexivity]).
    assert (Scoped :
      source_local_closesb registry names
        (T_ref (Ref_type nullable (HT_type t))) = true <->
      (N.to_nat t < length types)%nat).
    { unfold source_local_closesb, gc_type_context.close_value_type,
        gc_type_context.close_heap_type, gc_type_context.close_type_index.
      simpl.
      destruct (N.ltb t (N.of_nat (length names))) eqn:Bound.
      - apply N.ltb_lt in Bound.
        assert (Index : (N.to_nat t < length names)%nat).
        { lia. }
        destruct (nth_error names (N.to_nat t)) as [id|] eqn:Lookup.
        + simpl.
          assert (Valid : gc_type_context.defined_type_validb registry id = true).
          { apply Forall_forall with (x := id) in Registered; [exact Registered|].
            eapply nth_error_In; exact Lookup. }
          rewrite Valid.
          split; [intro; lia|intro; reflexivity].
        + apply nth_error_None in Lookup; lia.
      - apply N.ltb_ge in Bound.
        replace (N.ltb (t - N.of_nat (length names)) 0) with false
          by (symmetry; apply N.ltb_ge; lia).
        simpl. split; [discriminate|].
        intro Index. lia. }
    rewrite Scoped. split.
    + intro Bound; constructor. now apply source_heap_wellformed_index.
    + intro Wellformed; inversion Wellformed; subst.
      match goal with H : source_heap_wellformed _ (HT_type _) |- _ =>
        now apply source_heap_wellformed_index in H
      end.
  - split; [discriminate|intro Impossible; inversion Impossible].
Qed.

Theorem source_local_closesb_correct registry names t :
  source_local_closesb registry names t = true <->
  exists closed,
    gc_type_context.close_value_type names 0 t = Some closed /\
    gc_declaration_typing.closed_value_validb registry closed = true.
Proof.
  unfold source_local_closesb.
  destruct (gc_type_context.close_value_type names 0 t) as [closed|] eqn:Closed.
  - split.
    + intro Valid; exists closed; auto.
    + intros [other [Same Valid]]; inversion Same; subst; exact Valid.
  - split; [discriminate |intros [closed [Impossible _]]; discriminate].
Qed.

Theorem module_locals_closingb_correct registry names m :
  module_locals_closingb registry names m = true <->
  Forall (fun f => Forall (fun t => exists closed,
    gc_type_context.close_value_type names 0 t = Some closed /\
    gc_declaration_typing.closed_value_validb registry closed = true)
    f.(modfunc_locals)) m.(mod_funcs).
Proof.
  unfold module_locals_closingb.
  rewrite forallb_forall, Forall_forall.
  split; intros All f Member.
  - apply Forall_forall; intros t Local.
    apply source_local_closesb_correct.
    apply (proj1 (forallb_forall _ _) (All f Member) t Local).
  - apply forallb_forall; intros t Local.
    apply source_local_closesb_correct.
    exact (proj1 (Forall_forall _ _) (All f Member) t Local).
Qed.

Theorem module_type_checker_locals_closed m imports exports message :
  module_type_checker m = (Some (imports, exports), message) ->
  exists registry names,
    gc_declaration_typing.close_and_validate_type_groups nil (module_type_groups m) =
      Some (registry, names) /\
    gc_declaration_typing.source_type_identitiesb registry names
      (List.concat m.(mod_types)) names = true /\
    Forall (fun f => Forall (fun t => exists closed,
      gc_type_context.close_value_type names 0 t = Some closed /\
      gc_declaration_typing.closed_value_validb registry closed = true)
      f.(modfunc_locals)) m.(mod_funcs).
Proof.
  unfold module_type_checker.
  destruct (gc_declaration_typing.close_and_validate_type_groups nil (module_type_groups m))
    as [[registry names]|] eqn:Closed; [|discriminate].
  destruct (andb
    (gc_declaration_typing.source_type_identitiesb registry names
      (List.concat m.(mod_types)) names)
    (module_locals_closingb registry names m)) eqn:Source; [|discriminate].
  intro Checked; apply Bool.andb_true_iff in Source.
  destruct Source as [Identity Locals].
  exists registry, names; split; [reflexivity |].
  split; [exact Identity |].
  now apply module_locals_closingb_correct.
Qed.

Theorem module_source_types_closingb_correct registry names m :
  module_source_types_closingb registry names m = true <->
  Forall (fun t => exists closed,
    gc_type_context.close_value_type names 0 t = Some closed /\
    gc_declaration_typing.closed_value_validb registry closed = true)
    (module_source_types m).
Proof.
  unfold module_source_types_closingb.
  rewrite forallb_forall, Forall_forall.
  split; intros All t Member.
  - apply source_local_closesb_correct; exact (All t Member).
  - apply source_local_closesb_correct; exact (All t Member).
Qed.

Theorem module_source_annotations_reflection registry names m :
  length names = length (List.concat m.(mod_types)) ->
  Forall (fun id => gc_type_context.defined_type_validb registry id = true) names ->
  (module_source_types_closingb registry names m = true <->
   module_source_annotations_wellformed m).
Proof.
  intros Length Registered.
  unfold module_source_types_closingb, module_source_annotations_wellformed.
  rewrite forallb_forall, Forall_forall.
  split; intros All t Member;
    apply (source_annotation_closing_reflection registry names
      (List.concat (mod_types m)) t Length Registered);
    now apply All.
Qed.

Lemma module_source_annotations_locals m :
  module_source_annotations_wellformed m ->
  Forall (fun f => Forall (source_value_wellformed (List.concat m.(mod_types)))
    f.(modfunc_locals)) m.(mod_funcs).
Proof.
  intros Valid. apply Forall_forall; intros f Function.
  apply Forall_forall; intros t Local.
  unfold module_source_annotations_wellformed in Valid.
  apply Forall_forall with (x := t) in Valid; [exact Valid|].
  unfold module_source_types.
  apply in_or_app; left. apply in_concat.
  exists (source_type_index_occurrence (modfunc_type f) ::
    modfunc_locals f ++ expression_source_types (modfunc_body f)).
  split; [apply in_map_iff; exists f; split; [reflexivity|exact Function]|].
  right. apply in_or_app; now left.
Qed.

Theorem module_annotation_locals_reflection registry names m :
  length names = length (List.concat m.(mod_types)) ->
  Forall (fun id => gc_type_context.defined_type_validb registry id = true) names ->
  module_source_annotations_wellformed m ->
  module_locals_closingb registry names m = true.
Proof.
  intros Length Registered Valid.
  apply module_source_annotations_locals in Valid.
  unfold module_locals_closingb.
  apply forallb_forall; intros f Function.
  apply Forall_forall with (x := f) in Valid; [|exact Function].
  apply forallb_forall; intros t Local.
  apply (source_annotation_closing_reflection registry names
    (List.concat (mod_types m)) t Length Registered).
  now apply Forall_forall with (x := t) in Valid.
Qed.

Theorem module_type_checker_source_types_closed m imports exports message :
  module_type_checker m = (Some (imports, exports), message) ->
  exists registry names,
    gc_declaration_typing.close_and_validate_type_groups nil (module_type_groups m) =
      Some (registry, names) /\
    forall t, In t (module_source_types m) ->
    exists closed,
      gc_type_context.close_value_type names 0 t = Some closed /\
      gc_declaration_typing.closed_value_validb registry closed = true.
Proof.
  unfold module_type_checker.
  destruct (gc_declaration_typing.close_and_validate_type_groups nil (module_type_groups m))
    as [[registry names]|] eqn:Closed; [|discriminate].
  destruct (andb (gc_declaration_typing.source_type_identitiesb registry names
      (List.concat m.(mod_types)) names) (module_locals_closingb registry names m))
     eqn:Source; [|discriminate].
  destruct (module_runtime_types_closedb registry names m); [|discriminate].
  intro Checked; apply check_module_source_types_success in Checked.
  destruct Checked as [Components SourceTypes].
  exists registry, names; split; [reflexivity |].
  apply module_source_types_closingb_correct in SourceTypes.
  now apply Forall_forall.
Qed.

Lemma global_type_source_occurrence m g :
  In g m.(mod_globals) -> In g.(modglob_type).(tg_t) (module_source_types m).
Proof.
  intro Member; unfold module_source_types.
  apply in_or_app; right; apply in_or_app; right; apply in_or_app; left.
  apply in_concat.
  exists (g.(modglob_type).(tg_t) :: expression_source_types g.(modglob_init)).
  split.
  - apply in_map_iff; exists g; split; [reflexivity |exact Member].
  - now left.
Qed.

Theorem module_type_checker_global_source_closed m imports exports message g :
  module_type_checker m = (Some (imports, exports), message) ->
  In g m.(mod_globals) ->
  exists registry names closed,
    gc_declaration_typing.close_and_validate_type_groups nil (module_type_groups m) =
      Some (registry, names) /\
    gc_type_context.close_value_type names 0 g.(modglob_type).(tg_t) = Some closed /\
    gc_declaration_typing.closed_value_validb registry closed = true.
Proof.
  intros Checked Member.
  destruct (module_type_checker_source_types_closed _ _ _ _ Checked)
    as [registry [names [Closed Types]]].
  destruct (Types _ (global_type_source_occurrence _ _ Member)) as [t [TypeClosed Valid]].
  exists registry, names, t; auto.
Qed.

(** The compatibility import boundary is deliberately fail-closed for indexed
    source caches. It is not a replacement canonical identity model. *)
Lemma empty_context_source_index_rejected nullable x :
  gc_type_context.close_value_type nil 0 (T_ref (Ref_type nullable (HT_type x))) = None.
Proof. destruct x; reflexivity. Qed.

Lemma source_index_not_portable nullable x :
  source_local_closesb nil nil (T_ref (Ref_type nullable (HT_type x))) = false.
Proof.
  unfold source_local_closesb; rewrite empty_context_source_index_rejected; reflexivity.
Qed.

Theorem import_global_subtyping_index_rejected mut nullable x expected :
  import_global_subtyping
    (Build_global_type mut (T_ref (Ref_type nullable (HT_type x)))) expected = false.
Proof.
  unfold import_global_subtyping; simpl.
  rewrite source_index_not_portable, Bool.andb_false_r; reflexivity.
Qed.

Theorem import_table_subtyping_index_rejected limits nullable x expected :
  import_table_subtyping
    (Build_table_type limits (Ref_type nullable (HT_type x))) expected = false.
Proof.
  unfold import_table_subtyping; simpl.
  rewrite source_index_not_portable, Bool.andb_false_r; reflexivity.
Qed.

Theorem import_function_subtyping_index_rejected actual expected nullable x :
  In (T_ref (Ref_type nullable (HT_type x)))
    (let 'Tf ps rs := actual in seq.cat ps rs) ->
  import_func_subtyping actual expected = false.
Proof.
  destruct actual as [ps rs]; intro Member; unfold import_func_subtyping.
  destruct (forallb (source_local_closesb nil nil) (seq.cat ps rs)) eqn:Portable.
  - pose proof (proj1 (forallb_forall _ _) Portable _ Member) as Scope.
    rewrite source_index_not_portable in Scope; discriminate.
  - now rewrite Bool.andb_false_r.
Qed.
