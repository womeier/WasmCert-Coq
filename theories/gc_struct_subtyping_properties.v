(** Canonical declared struct paths preserve inherited field positions.
    Mutable declarations are invariant; immutable fields are covariant. *)
From Wasm Require Import datatypes gc_types gc_type_context gc_type_context_properties
  gc_declaration_typing gc_declaration_typing_properties
  gc_function_subtyping_properties.
From Stdlib Require Import List Lia NArith.
Import ListNotations.

Lemma closed_storage_matches_trans groups a b c :
  canonical_registry_valid groups ->
  storage_matches (closed_value_matches groups) a b ->
  storage_matches (closed_value_matches groups) b c ->
  storage_matches (closed_value_matches groups) a c.
Proof.
  intros Valid First Last. inversion First; subst; inversion Last; subst;
    constructor; eauto using closed_value_matches_trans.
Qed.

Lemma closed_field_matches_trans groups a b c :
  canonical_registry_valid groups ->
  closed_field_matches groups a b ->
  closed_field_matches groups b c ->
  closed_field_matches groups a c.
Proof.
  intros Valid First Last. inversion First; subst; inversion Last; subst.
  - constructor. eapply closed_storage_matches_trans; eauto.
  - constructor.
Qed.

Lemma closed_storage_matches_refl groups storage :
  closed_storage_valid groups storage ->
  storage_matches (closed_value_matches groups) storage storage.
Proof.
  intros Valid. inversion Valid; subst; constructor.
  now apply closed_value_matches_refl_valid.
Qed.

Lemma closed_field_matches_refl groups field :
  closed_storage_valid groups field.(field_storage) ->
  closed_field_matches groups field field.
Proof.
  destruct field as [[|] storage]; simpl; intros Valid; constructor.
  now apply closed_storage_matches_refl.
Qed.

Lemma struct_Forall2_firstn {A B} (R : A -> B -> Prop) xs ys :
  Forall2 R xs ys ->
  forall n, Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intros Related. induction Related; intros [|n]; simpl; constructor; auto.
Qed.

Lemma struct_prefix_matches_compose groups actual middle expected :
  canonical_registry_valid groups ->
  Forall2 (closed_field_matches groups) (firstn (length middle) actual) middle ->
  Forall2 (closed_field_matches groups) (firstn (length expected) middle) expected ->
  Forall2 (closed_field_matches groups) (firstn (length expected) actual) expected.
Proof.
  intros Valid First Last.
  pose proof (Forall2_length First) as MiddleLength.
  pose proof (Forall2_length Last) as ExpectedLength.
  rewrite !length_firstn in MiddleLength, ExpectedLength.
  assert (Bound : length expected <= length middle) by lia.
  assert (Truncated : Forall2 (closed_field_matches groups)
      (firstn (length expected) actual) (firstn (length expected) middle)).
  { pose proof (struct_Forall2_firstn _ _ _ First (length expected)) as Prefix.
    rewrite firstn_firstn in Prefix.
    replace (Nat.min (length expected) (length middle)) with (length expected)
      in Prefix by lia.
    exact Prefix. }
  eapply Forall2_transitive; [|exact Truncated|exact Last].
  intros a b c. now apply closed_field_matches_trans.
Qed.

Lemma closed_fields_matches_refl groups fields :
  Forall (fun field => closed_storage_valid groups field.(field_storage)) fields ->
  Forall2 (closed_field_matches groups) fields fields.
Proof.
  intros Valid. induction Valid; constructor; auto using closed_field_matches_refl.
Qed.

Lemma declared_struct_path_fields groups n actual expected declaration fields :
  canonical_registry_valid groups ->
  declared_type_path groups n actual expected ->
  expand_defined_type groups expected = Some declaration ->
  declaration.(subtype_composite) = Comp_struct fields ->
  exists actual_declaration actual_fields,
    expand_defined_type groups actual = Some actual_declaration /\
    actual_declaration.(subtype_composite) = Comp_struct actual_fields /\
    Forall2 (closed_field_matches groups) (firstn (length fields) actual_fields) fields.
Proof.
  intros Valid Path. revert declaration fields.
  induction Path as [actual|n actual parent expected Step Path IH];
    intros declaration fields Expanded Kind.
  - exists declaration, fields. repeat split; try assumption.
    rewrite firstn_all.
    destruct (registry_valid_expanded_declaration _ _ _ Valid Expanded) as [Composite _].
    rewrite Kind in Composite. inversion Composite; subst.
    now apply closed_fields_matches_refl.
  - destruct (IH _ _ Expanded Kind)
      as [parent_declaration [parent_fields [Parent [ParentKind Fields]]]].
    destruct (registry_valid_parent_composites _ _ _ Valid Step)
      as [child [parent_type [Child [Parent' Matching]]]].
    rewrite Parent in Parent'. inversion Parent'; subst parent_type.
    rewrite ParentKind in Matching.
    inversion Matching; subst.
    exists child, a. split; [exact Child|].
    split; [symmetry; exact H|].
    eapply struct_prefix_matches_compose; eauto.
Qed.

Theorem defined_struct_matches_fields groups actual expected declaration fields :
  canonical_registry_valid groups ->
  defined_type_matches groups actual expected = true ->
  expand_defined_type groups expected = Some declaration ->
  declaration.(subtype_composite) = Comp_struct fields ->
  exists actual_declaration actual_fields,
    expand_defined_type groups actual = Some actual_declaration /\
    actual_declaration.(subtype_composite) = Comp_struct actual_fields /\
    Forall2 (closed_field_matches groups) (firstn (length fields) actual_fields) fields.
Proof.
  intros Valid Matching Expanded Kind.
  apply defined_type_matches_sound in Matching. destruct Matching as [n Path].
  eapply declared_struct_path_fields; eauto.
Qed.

Lemma struct_matched_field_lookup groups actual expected index field :
  Forall2 (closed_field_matches groups) (firstn (length expected) actual) expected ->
  nth_error expected index = Some field ->
  exists actual_field,
    nth_error actual index = Some actual_field /\
    closed_field_matches groups actual_field field.
Proof.
  intros Matching Lookup.
  assert (Bound : index < length expected).
  { apply nth_error_Some. rewrite Lookup. discriminate. }
  revert actual index Lookup Bound Matching.
  induction expected as [|target expected IH]; intros actual index Lookup Bound Matching;
    [simpl in Bound; lia|].
  destruct actual as [|head actual]; inversion Matching; subst.
  destruct index as [|index].
  - simpl in Lookup. inversion Lookup; subst. exists head. auto.
  - simpl in Lookup. apply (IH actual index Lookup).
    + simpl in Bound. lia.
    + assumption.
Qed.

Lemma matched_mutable_field_invariant groups actual storage :
  closed_field_matches groups actual
    {| field_mutability := MUT_var; field_storage := storage |} ->
  actual = {| field_mutability := MUT_var; field_storage := storage |}.
Proof. intros Matching. inversion Matching. reflexivity. Qed.

Module StrictStructFieldRegression.
Definition ref nullable heap := CV_ref nullable (CH_abstract heap).
Definition constant storage : field_type closed_value_type :=
  {| field_mutability := MUT_const; field_storage := storage |}.
Definition variable storage : field_type closed_value_type :=
  {| field_mutability := MUT_var; field_storage := storage |}.
Definition inherited heap :=
  [constant (ST_value (ref true heap)); variable (ST_value (CV_num T_i32));
   variable (ST_packed PT_i8)].
Definition parent_fields := inherited HT_any.
Definition middle_fields := inherited HT_eq ++ [constant (ST_value (CV_num T_f64))].
Definition child_fields := inherited HT_i31 ++
  [constant (ST_value (CV_num T_f64)); constant (ST_packed PT_i16)].
Definition registry : canonical_registry :=
  [[Sub_type false [] (Comp_struct parent_fields)];
   [Sub_type false [CT_def (Def_type 0 0)] (Comp_struct middle_fields)];
   [Sub_type true [CT_def (Def_type 1 0)] (Comp_struct child_fields)]].

Example registry_valid : canonical_registry_valid registry.
Proof. apply canonical_registry_validb_sound. vm_compute. reflexivity. Qed.

Example strict_two_edge_path :
  defined_type_matches registry (Def_type 2 0) (Def_type 0 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example inherited_field_prefix :
  Forall2 (closed_field_matches registry)
    (firstn (length parent_fields) child_fields) parent_fields.
Proof.
  destruct (defined_struct_matches_fields registry (Def_type 2 0) (Def_type 0 0)
    (Sub_type false [] (Comp_struct parent_fields)) parent_fields
    registry_valid strict_two_edge_path eq_refl eq_refl)
    as [declaration [fields [Expanded [Kind Prefix]]]].
  vm_compute in Expanded. inversion Expanded; subst declaration.
  simpl in Kind. inversion Kind; subst fields. exact Prefix.
Qed.

Example mutable_reference_narrowing_rejected :
  closed_composite_matchesb registry
    (Comp_struct [variable (ST_value (ref false HT_i31))])
    (Comp_struct [variable (ST_value (ref true HT_i31))]) = false.
Proof. vm_compute. reflexivity. Qed.

Example immutable_reference_narrowing_accepted :
  closed_composite_matchesb registry
    (Comp_struct [constant (ST_value (ref false HT_i31))])
    (Comp_struct [constant (ST_value (ref true HT_i31))]) = true.
Proof. vm_compute. reflexivity. Qed.

Example inherited_field_removal_rejected :
  closed_composite_matchesb registry
    (Comp_struct [constant (ST_value (ref true HT_i31))])
    (Comp_struct parent_fields) = false.
Proof. vm_compute. reflexivity. Qed.

Example packed_width_change_rejected :
  closed_composite_matchesb registry
    (Comp_struct [variable (ST_packed PT_i16)])
    (Comp_struct [variable (ST_packed PT_i8)]) = false.
Proof. vm_compute. reflexivity. Qed.
End StrictStructFieldRegression.
