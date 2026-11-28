(* Main struct runtime properties: canonical declarations, packed storage and
   concrete store allocation. No source type index is a heap address or ID. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List NArith ZArith Lia.
From Wasm Require Import typing properties subtyping_properties gc_types gc_type_context gc_type_context_properties
  gc_declaration_typing gc_declaration_typing_properties gc_closed_runtime_properties
  gc_runtime_type_properties gc_function_subtyping_properties
  gc_struct_subtyping_properties
  closed_typing_properties closed_operand_properties closed_source_translation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Lemma lookup_struct_type_kind types index fields :
  lookup_struct_type types index = Some fields ->
  exists declaration, lookup_N types index = Some declaration /\
    subtype_composite declaration = Comp_struct fields.
Proof.
  unfold lookup_struct_type.
  destruct (lookup_N types index) as [declaration|] eqn:Lookup; last discriminate.
  destruct (subtype_composite declaration) eqn:Kind; try discriminate.
  move => [<-]. exists declaration. auto.
Qed.

Lemma inst_struct_type_agreement s inst C index fields :
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  exists id closed declaration,
    resolve_inst_type inst index = Some id /\
    expand_defined_type s.(s_types) id = Some declaration /\
    subtype_composite declaration = Comp_struct closed /\
    those (List.map (close_field_type inst.(inst_defined_types) 0) fields) = Some closed /\
    resolve_struct_type s inst index = Some (id, closed).
Proof.
  move => Instance Lookup.
  rewrite (inst_typing_source_types Instance) in Lookup.
  destruct (lookup_struct_type_kind Lookup) as [[final supers composite] [Entry Kind]].
  simpl in Kind. subst composite.
  destruct (inst_typing_declaration_expansion_agreement _ _ _ _ _ Instance Entry)
    as [id [declaration [Resolved [Closed Expanded]]]].
  unfold expand_inst_type in Expanded. rewrite Resolved in Expanded.
  unfold close_subtype, close_composite_type in Closed. simpl in Closed.
  destruct (_ && _) eqn:Valid; last discriminate.
  destruct (those0 (List.map (close_type_index (inst_defined_types inst) 0) supers))
    as [parents|] eqn:Parents; last discriminate.
  destruct (those0 (List.map (close_field_type (inst_defined_types inst) 0) fields))
    as [closed|] eqn:Fields; last discriminate.
  injection Closed as <-.
  exists id, closed, (Sub_type final parents (Comp_struct closed)).
  repeat split; try assumption.
  - by rewrite -those_those0.
  - by rewrite /resolve_struct_type Resolved Expanded.
Qed.

Lemma pack_field_value_total s storage value :
  closed_value_typing s value (closed_storage_value_type storage) ->
  exists packed, pack_field_value storage value = Some packed /\
    closed_value_typing s packed (closed_storage_value_type storage).
Proof.
  destruct storage as [type|packed]; move => Typed.
  - by exists value.
  - destruct value as [[n|n|n|n]|vector|ref];
      unfold closed_value_typing in Typed; simpl in Typed; try discriminate.
    + eexists. split; first reflexivity.
      by unfold closed_value_typing; simpl.
    + destruct (typeof_closed_ref s ref); simpl in Typed; by rewrite ?andbF in Typed.
Qed.

Lemma packed_struct_values s fields values :
  all2 (fun value field =>
    closed_value_typing s value (closed_storage_value_type field.(field_storage)))
    values fields ->
  exists packed,
    those (List.map (fun '(field, value) =>
      pack_field_value field.(field_storage) value) (List.combine fields values)) = Some packed /\
    all2 (fun value field =>
      closed_value_typing s value (closed_storage_value_type field.(field_storage)))
      packed fields.
Proof.
  move: values.
  induction fields as [|field fields IH]; move => [|value values] Typed;
    simpl in Typed; try discriminate.
  - by exists nil.
  - move/andP: Typed => [Head Tail].
    destruct (pack_field_value_total Head) as [packed [Packed Accepted]].
    destruct (IH _ Tail) as [rest [Rest RestTyped]].
    exists (packed :: rest). split.
    + rewrite -those_those0 /= Packed.
      by rewrite -those_those0 in Rest; rewrite Rest.
    + by rewrite /= Accepted RestTyped.
Qed.

Lemma alloc_struct_extension s id fields values later ref :
  alloc_struct s id fields values = Some (later, ref) ->
  store_extension s later.
Proof.
  unfold alloc_struct.
  destruct (_ == _); last discriminate.
  destruct (those _) as [packed|]; last discriminate.
  move => Equal. injection Equal as Store Ref. subst later.
  unfold upd_s_gc, store_extension; simpl.
  have Same := store_extension_same s.
  unfold store_extension in Same.
  apply/andP. split; first by move/andP: Same => [Same _].
  unfold component_extension.
  rewrite !length_is_size size_cat leq_addr /= take_size_cat; last reflexivity.
  exact (all2_gc_extension_same _).
Qed.

Lemma alloc_struct_total s id fields values :
  all2 (fun value field =>
    closed_value_typing s value (closed_storage_value_type field.(field_storage)))
    values fields ->
  exists later ref, alloc_struct s id fields values = Some (later, ref).
Proof.
  move => Typed.
  destruct (packed_struct_values Typed) as [packed [Packed Accepted]].
  have Length : List.length fields = List.length values.
  { have Equal := all2_size Typed. by rewrite -!length_is_size in Equal; symmetry. }
  unfold alloc_struct. rewrite Length eq_refl Packed.
  by do 2 eexists.
Qed.

Lemma closed_default_value_total s expected :
  closed_value_validb s.(s_types) expected ->
  (match expected with CV_ref false _ => false | _ => true end) ->
  exists value,
    closed_default_value s.(s_types) expected = Some value /\
    closed_value_typing s value expected.
Proof.
  move => Valid Defaultable.
  destruct expected as [number|vector|nullable heap].
  - eexists. split; first reflexivity.
    by destruct number.
  - destruct vector. by eexists.
  - destruct nullable; last discriminate.
    have Lower : exists ref, lower_closed_null (s_types s) heap = Some ref.
    { destruct heap as [abstract|[member|id]].
      - destruct abstract; simpl in Valid; try discriminate; by eexists.
      - discriminate.
      - simpl in Valid.
        unfold defined_type_validb in Valid.
        destruct (lookup_defined_type (s_types s) id) as [declaration|] eqn:Lookup;
          last discriminate.
        unfold lower_closed_null, defined_heap_kind, expand_defined_type.
        rewrite Lookup /=.
        destruct (expand_composite_type id (subtype_composite declaration)); simpl;
          eexists; reflexivity. }
    destruct Lower as [ref Lower].
    exists (VAL_ref ref). split; first by rewrite /closed_default_value Lower.
    exact (lower_closed_null_typed _ _ _ Lower).
Qed.

Lemma close_field_value_type names source closed :
  close_field_type names 0 source = Some closed ->
  close_value_type names 0 (storage_value_type source.(field_storage)) =
    Some (closed_storage_value_type closed.(field_storage)).
Proof.
  destruct source as [mut [value|packed]]; unfold close_field_type, close_storage_type;
    simpl.
  - destruct (close_value_type names 0 value) as [type|]; last discriminate.
    by move => [<-].
  - by move => [<-].
Qed.

Lemma close_field_defaultable names source closed :
  close_field_type names 0 source = Some closed ->
  default_val (storage_value_type source.(field_storage)) != None ->
  match closed_storage_value_type closed.(field_storage) with
  | CV_ref false _ => false
  | _ => true
  end.
Proof.
  destruct source as [mut [value|packed]]; unfold close_field_type, close_storage_type;
    simpl.
  - destruct value as [number|vector|[nullable heap]|]; simpl; try discriminate.
    + move => [<-] _. reflexivity.
    + move => [<-] _. reflexivity.
    + destruct (close_heap_type names 0 heap); last discriminate.
      move => [<-]. by destruct nullable.
  - by move => [<-].
Qed.

Lemma close_struct_field_operands names fields closed :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  interpret_operand_results names (struct_field_types fields) =
    lift_closed_result_type
      (List.map (fun field => closed_storage_value_type field.(field_storage)) closed).
Proof.
  move: closed. induction fields as [|field fields IH]; move => closed Fields.
  - simpl in Fields. injection Fields as <-. reflexivity.
  - rewrite -those_those0 /= in Fields.
    destruct (close_field_type names 0 field) as [type|] eqn:Field; last discriminate.
    destruct (those0 (List.map (close_field_type names 0) fields))
      as [rest|] eqn:Rest; last discriminate.
    injection Fields as <-.
    unfold struct_field_types, interpret_operand_results, lift_closed_result_type in *.
    simpl. f_equal.
    + have Typed := close_field_value_type Field.
      have Operand := close_concrete_operand _ _ _ Typed.
      by rewrite /interpret_operand_type Operand.
    + apply IH. by rewrite -those_those0.
Qed.

Lemma expanded_struct_field_valid groups id declaration fields :
  canonical_registry_valid groups ->
  expand_defined_type groups id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  List.Forall (fun field =>
    closed_value_validb groups (closed_storage_value_type field.(field_storage)) = true) fields.
Proof.
  move => Registry Expanded Composite.
  destruct (registry_valid_expanded_declaration _ _ _ Registry Expanded) as [Valid _].
  rewrite Composite in Valid. inversion Valid; subst.
  eapply List.Forall_impl; last eassumption.
  move => field Storage. destruct field as [mut storage]; simpl in *.
  inversion Storage; subst; simpl; [|reflexivity].
  by apply closed_value_validb_correct.
Qed.

Lemma struct_defaults_typed s names fields closed :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  struct_new_valid true fields ->
  List.Forall (fun field =>
    closed_value_validb (s_types s) (closed_storage_value_type field.(field_storage)) = true) closed ->
  exists values,
    those (List.map (fun field => closed_default_value (s_types s)
      (closed_storage_value_type field.(field_storage))) closed) = Some values /\
    all2 (fun value field => closed_value_typing s value
      (closed_storage_value_type field.(field_storage))) values closed.
Proof.
  move: closed. induction fields as [|field fields IH];
    move => closed Closed Defaultable Valid.
  - simpl in Closed. injection Closed as <-. by exists nil.
  - rewrite -those_those0 /= in Closed.
    destruct (close_field_type names 0 field) as [type|] eqn:Field; last discriminate.
    destruct (those0 (List.map (close_field_type names 0) fields))
      as [rest|] eqn:Rest; last discriminate.
    injection Closed as <-.
    inversion Valid as [|? ? Head Tail]; subst.
    move/andP: Defaultable => [Default RestDefault].
    destruct (closed_default_value_total Head (close_field_defaultable Field Default))
      as [value [Value Typed]].
    destruct (IH rest ltac:(by rewrite -those_those0) RestDefault Tail)
      as [values [Values RestTyped]].
    exists (value :: values). split.
    + rewrite -those_those0 /= Value. by rewrite -those_those0 in Values; rewrite Values.
    + by rewrite /= Typed RestTyped.
Qed.

Lemma closed_struct_operands s names fields closed values :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  closed_operands_typing s values
    (interpret_operand_results names (struct_field_types fields)) =
  all2 (fun value field => closed_value_typing s value
    (closed_storage_value_type field.(field_storage))) values closed.
Proof.
  move => Closed.
  rewrite (close_struct_field_operands Closed) -lift_values_typing.
  clear Closed.
  unfold closed_values_typing.
  move: values. induction closed; move => [|value values]; simpl => //.
  by rewrite IHclosed.
Qed.

Lemma field_operand_acceptance s names value actual expected :
  field_operand_matches actual expected ->
  value_typing s names value actual ->
  value_typing s names value expected.
Proof.
  destruct actual as [an|av|[actual_nullable actual_heap]|],
    expected as [en|ev|[expected_nullable expected_heap]|];
    try (move => Matching Typed; by eapply value_typing_trans; eauto).
  unfold field_operand_matches; simpl.
  destruct (heap_type_eq_dec actual_heap expected_heap) as [Heap|];
    last discriminate.
  subst expected_heap.
  destruct actual_nullable, expected_nullable; simpl; try discriminate;
    try (move => _ Typed; exact Typed).
  move => _.
  unfold value_typing. simpl.
  destruct (close_heap_type names 0 actual_heap) as [heap|]; last discriminate.
  unfold closed_value_typing.
  destruct (typeof_closed_value s value) as [[number|vector|nullable principal]|];
    simpl; try discriminate; try by move => Typed.
  destruct nullable; simpl; rewrite ?andbF; try discriminate.
  exact (fun Typed => Typed).
Qed.

Lemma field_operands_acceptance s names values actual expected :
  all2 field_operand_matches actual expected ->
  closed_operands_typing s values (interpret_operand_results names actual) ->
  closed_operands_typing s values (interpret_operand_results names expected).
Proof.
  rewrite !interpret_results_acceptance.
  move: expected values. induction actual as [|type actual IH];
    move => [|expected_type expected] [|value values]; simpl; try discriminate;
    first by move => _ _.
  move/andP => [Match Matches] /andP [Typed Rest].
  apply/andP. split; [by eapply field_operand_acceptance; eauto|].
  by eapply IH; eauto.
Qed.

Lemma interp_struct_new_total s inst C default index fields values :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  struct_new_valid default fields ->
  closed_operands_typing s values
    (interpret_operand_results inst.(inst_defined_types) (struct_new_inputs default fields)) ->
  exists later ref, interp_struct_new s inst default index values = Some (later, ref).
Proof.
  move => Store Instance Lookup Valid Values.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  unfold interp_struct_new. rewrite Runtime.
  destruct default.
  - destruct values; last discriminate.
    destruct (struct_defaults_typed Closed Valid
      (expanded_struct_field_valid (store_typing_canonical_registry _ Store) Expanded Kind))
      as [defaults [Defaults Typed]].
    rewrite eq_refl Defaults.
    exact (alloc_struct_total _ Typed).
  - rewrite /struct_new_inputs (closed_struct_operands s values Closed) in Values.
    exact (alloc_struct_total _ Values).
Qed.

Lemma interp_struct_new_extension s inst default index values later ref :
  interp_struct_new s inst default index values = Some (later, ref) ->
  store_extension s later.
Proof.
  unfold interp_struct_new.
  destruct (resolve_struct_type s inst index) as [[id fields]|]; last discriminate.
  destruct default.
  - destruct (_ == _); last discriminate.
    destruct (those _) as [defaults|]; last discriminate.
    apply alloc_struct_extension.
  - apply alloc_struct_extension.
Qed.

Lemma interp_struct_new_arity s inst default index values later ref id fields :
  resolve_struct_type s inst index = Some (id, fields) ->
  interp_struct_new s inst default index values = Some (later, ref) ->
  List.length values = if default then 0%nat else List.length fields.
Proof.
  move => Runtime Allocated.
  unfold interp_struct_new in Allocated. rewrite Runtime in Allocated.
  destruct default.
  - destruct (_ == _) eqn:Empty; last discriminate.
    by move/eqP: Empty => ->.
  - unfold alloc_struct in Allocated.
    destruct (_ == _) eqn:Length; last discriminate.
    by move/eqP: Length => <-.
Qed.

Lemma closed_frame_struct_agreement s frame C source ret labs index fields :
  closed_frame_typing s frame C ->
  close_t_context source = Some (upd_label (upd_return C ret) labs) ->
  lookup_struct_type source.(tc_types) index = Some fields ->
  exists actual id closed,
    inst_typing s frame.(f_inst) = Some actual /\
    lookup_struct_type actual.(tc_types) index = Some fields /\
    source.(tc_defined_types) = frame.(f_inst).(inst_defined_types) /\
    those (List.map (close_field_type frame.(f_inst).(inst_defined_types) 0) fields) =
      Some closed /\
    resolve_struct_type s frame.(f_inst) index = Some (id, closed).
Proof.
  move => Frame Context Lookup.
  destruct (closed_frame_source_context _ _ _ Frame)
    as [actual [Instance [InstanceTypes InstanceNames]]].
  destruct (closing_context_metadata _ _ Context) as [SourceTypes SourceNames].
  simpl in SourceTypes, SourceNames.
  rewrite -SourceTypes InstanceTypes in Lookup.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  exists actual, id, closed. repeat split; try assumption.
  by rewrite -SourceNames InstanceNames (inst_typing_defined_types Instance).
Qed.

Lemma alloc_struct_typed s id declaration fields values later ref :
  expand_defined_type s.(s_types) id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  all2 (fun value field => closed_value_typing s value
    (closed_storage_value_type field.(field_storage))) values fields ->
  alloc_struct s id fields values = Some (later, ref) ->
  exists object,
    later = upd_s_gc s (s_gc s ++ [::object]) /\
    ref = VAL_ref_gc (N.of_nat (List.length (s_gc s))) /\
    gcinst_typing later object /\
    closed_value_typing later (VAL_ref ref) (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Expanded Kind Typed Allocated.
  have Extension := alloc_struct_extension Allocated.
  destruct (packed_struct_values Typed) as [packed [Packed Accepted]].
  unfold alloc_struct in Allocated.
  destruct (_ == _); last discriminate.
  rewrite Packed in Allocated. injection Allocated as <- <-.
  pose object := Build_gcinst id (List.map field_mutability fields) packed.
  exists object. split; first reflexivity.
  split; first reflexivity. split.
  - unfold gcinst_typing, object. simpl.
    rewrite Expanded Kind eq_refl /=.
    apply Forall2_all2.
    eapply Forall2_all2_impl; last exact Accepted.
    move => value field Value.
    by eapply closed_value_typing_store_extension; eauto.
  - have Present : defined_type_validb (s_types s) id.
    { unfold expand_defined_type in Expanded.
      unfold defined_type_validb.
      destruct (lookup_defined_type (s_types s) id); [reflexivity|discriminate]. }
    unfold closed_value_typing, typeof_closed_value, typeof_closed_ref.
    simpl. unfold lookup_N. rewrite Nnat.Nat2N.id List.nth_error_app2;
      last reflexivity.
    rewrite Nat.sub_diag /= Present /=.
    exact (defined_type_matches_refl _ _).
Qed.

Lemma interp_struct_new_typed s inst C default index fields values later ref :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  struct_new_valid default fields ->
  closed_operands_typing s values
    (interpret_operand_results inst.(inst_defined_types) (struct_new_inputs default fields)) ->
  interp_struct_new s inst default index values = Some (later, ref) ->
  exists id object,
    resolve_inst_type inst index = Some id /\
    later = upd_s_gc s (s_gc s ++ [::object]) /\
    ref = VAL_ref_gc (N.of_nat (List.length (s_gc s))) /\
    gcinst_typing later object /\
    closed_value_typing later (VAL_ref ref) (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Store Instance Lookup Valid Values Allocated.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  unfold interp_struct_new in Allocated. rewrite Runtime in Allocated.
  have FieldsTyped : exists operands,
      alloc_struct s id closed operands = Some (later, ref) /\
      all2 (fun value field => closed_value_typing s value
        (closed_storage_value_type field.(field_storage))) operands closed.
  { destruct default.
    - destruct values; last discriminate.
      destruct (struct_defaults_typed Closed Valid
        (expanded_struct_field_valid (store_typing_canonical_registry _ Store) Expanded Kind))
        as [defaults [Defaults Accepted]].
      rewrite eq_refl Defaults in Allocated.
      by exists defaults.
    - exists values. split; first exact Allocated.
      by rewrite /struct_new_inputs (closed_struct_operands s values Closed) in Values. }
  destruct FieldsTyped as [operands [Allocation Accepted]].
  destruct (alloc_struct_typed Expanded Kind Accepted Allocation)
    as [object [World [Ref [Object Result]]]].
  by exists id, object.
Qed.

Lemma resolved_reference_operand inst index id nullable :
  resolve_inst_type inst index = Some id ->
  interpret_operand_type inst.(inst_defined_types) (T_ref (Ref_type nullable (HT_type index))) =
    CO_value (CV_ref nullable (CH_defined (CT_def id))).
Proof.
  move => Resolved.
  have Bound : (index < N.of_nat (List.length (inst_defined_types inst)))%N.
  { have Length := nth_error_Some_length Resolved. unfold resolve_inst_type, lookup_N in Length.
    lia. }
  unfold interpret_operand_type, close_operand_type, close_value_type, close_heap_type.
  simpl.
  have Closed := close_type_index_prior _ 0 _ _ Bound Resolved.
  by rewrite Closed.
Qed.

Lemma closed_field_read_acceptance s value actual expected :
  canonical_registry_valid (s_types s) ->
  closed_field_matches (s_types s) actual expected ->
  closed_value_validb (s_types s)
    (closed_storage_value_type (field_storage expected)) ->
  closed_value_typing s value (closed_storage_value_type (field_storage actual)) ->
  closed_value_typing s value (closed_storage_value_type (field_storage expected)).
Proof.
  move => Registry Matching Valid Typed.
  inversion Matching; subst; last exact Typed.
  match goal with
  | Storage : storage_matches _ _ _ |- _ => inversion Storage; subst
  end.
  - eapply closed_value_typing_subsumption; eauto.
    apply closed_value_matchesb_correct; [exact (proj1 (proj2 Registry))|assumption].
  - exact Typed.
Qed.

Lemma all2_field_lookup s values fields index field :
  all2 (fun value field => closed_value_typing s value
    (closed_storage_value_type (field_storage field))) values fields ->
  List.nth_error fields index = Some field ->
  exists value, List.nth_error values index = Some value /\
    closed_value_typing s value (closed_storage_value_type (field_storage field)).
Proof.
  move: values index.
  induction fields as [|head fields IH]; move => [|value values] index Typed Lookup;
    simpl in Typed; try discriminate.
  - by destruct index.
  - move/andP: Typed => [Head Tail].
    destruct index as [|index].
    + simpl in Lookup. injection Lookup as <-. by exists value.
    + exact (IH values index Tail Lookup).
Qed.

(* A read is checked against the instruction's expected canonical declaration,
   while the actual object's field comes from its potentially strict subtype. *)
Lemma gcinst_inherited_field s object expected declaration fields index field :
  store_typing s ->
  gcinst_typing s object ->
  defined_type_matches (s_types s) (gcinst_type object) expected = true ->
  expand_defined_type (s_types s) expected = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  List.nth_error fields index = Some field ->
  exists actual_field value,
    List.nth_error (gcinst_fields object) index = Some value /\
    closed_field_matches (s_types s) actual_field field /\
    closed_value_typing s value
      (closed_storage_value_type (field_storage actual_field)) /\
    closed_value_typing s value
      (closed_storage_value_type (field_storage field)).
Proof.
  move => Store Object Matches Expanded Kind Lookup.
  have Registry := store_typing_canonical_registry _ Store.
  destruct (defined_struct_matches_fields _ _ _ _ _ Registry Matches Expanded Kind)
    as [actual_declaration [actual_fields [Actual [ActualKind Fields]]]].
  destruct (struct_matched_field_lookup _ _ _ _ _ Fields Lookup)
    as [actual_field [ActualLookup FieldMatch]].
  unfold gcinst_typing in Object. rewrite Actual ActualKind in Object.
  move/andP: Object => [Mutabilities Payload].
  destruct (all2_field_lookup Payload ActualLookup) as [value [Value Typed]].
  exists actual_field, value. repeat split; try assumption.
  eapply closed_field_read_acceptance; eauto.
  have Valid := expanded_struct_field_valid Registry Expanded Kind.
  apply List.Forall_forall with (x := field) in Valid; first exact Valid.
  by eapply List.nth_error_In; eauto.
Qed.

Lemma gc_fields_set_mutable mutabilities values index old packed :
  List.nth_error mutabilities index = Some MUT_var ->
  List.nth_error values index = Some old ->
  gc_fields_extension mutabilities values (set_nth packed values index packed).
Proof.
  move: values index.
  induction mutabilities as [|mut mutabilities IH]; move => [|value values] [|index]
    Mutable Value; simpl in Mutable, Value; try discriminate.
  - injection Mutable as ->. by rewrite /= gc_fields_extension_refl.
  - simpl. rewrite eq_refl.
    destruct mut; simpl; rewrite ?eq_refl /=; exact (IH values index Mutable Value).
Qed.

Lemma gc_objects_update_extension objects index old updated :
  List.nth_error objects index = Some old ->
  gc_extension old updated ->
  all2 gc_extension objects (set_nth updated objects index updated).
Proof.
  move: objects. induction index as [|index IH]; move => [|object objects] Lookup Extension;
    simpl in Lookup; try discriminate.
  - injection Lookup as <-. by rewrite /= Extension all2_gc_extension_same.
  - by rewrite /= gc_extension_refl /= (IH objects Lookup Extension).
Qed.

Lemma gcinst_write_extension object index old packed :
  List.nth_error (gcinst_mutabilities object) index = Some MUT_var ->
  List.nth_error (gcinst_fields object) index = Some old ->
  gc_extension object
    (Build_gcinst (gcinst_type object) (gcinst_mutabilities object)
      (set_nth packed (gcinst_fields object) index packed)).
Proof.
  move => Mutable Lookup. rewrite /gc_extension /= !eq_refl /=.
  by eapply gc_fields_set_mutable; eauto.
Qed.

Lemma gcinst_write_typed s object fields declaration index descriptor packed :
  expand_defined_type (s_types s) (gcinst_type object) = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  List.nth_error fields index = Some descriptor ->
  gcinst_typing s object ->
  closed_value_typing s packed
    (closed_storage_value_type (field_storage descriptor)) ->
  gcinst_typing s
    (Build_gcinst (gcinst_type object) (gcinst_mutabilities object)
      (set_nth packed (gcinst_fields object) index packed)).
Proof.
  move => Expanded Kind Lookup Object Typed.
  unfold gcinst_typing in *. rewrite Expanded Kind in Object.
  rewrite /= Expanded Kind.
  move/andP: Object => [Metadata Payload].
  rewrite Metadata /=.
  by eapply all2_set_nth1; eauto.
Qed.

Lemma gcinst_inherited_mutable_field s object expected declaration fields index storage :
  store_typing s ->
  gcinst_typing s object ->
  defined_type_matches (s_types s) (gcinst_type object) expected = true ->
  expand_defined_type (s_types s) expected = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  List.nth_error fields index =
    Some {| field_mutability := MUT_var; field_storage := storage |} ->
  exists actual_declaration actual_fields,
    expand_defined_type (s_types s) (gcinst_type object) = Some actual_declaration /\
    subtype_composite actual_declaration = Comp_struct actual_fields /\
    List.nth_error actual_fields index =
      Some {| field_mutability := MUT_var; field_storage := storage |} /\
    List.nth_error (gcinst_mutabilities object) index = Some MUT_var.
Proof.
  move => Store Object Matches Expanded Kind Lookup.
  have Registry := store_typing_canonical_registry _ Store.
  destruct (defined_struct_matches_fields _ _ _ _ _ Registry Matches Expanded Kind)
    as [actual_declaration [actual_fields [Actual [ActualKind Fields]]]].
  destruct (struct_matched_field_lookup _ _ _ _ _ Fields Lookup)
    as [actual_field [ActualLookup Matching]].
  have Invariant := matched_mutable_field_invariant _ _ _ Matching.
  subst actual_field.
  exists actual_declaration, actual_fields. repeat split; try assumption.
  unfold gcinst_typing in Object. rewrite Actual ActualKind in Object.
  move/andP: Object => [/eqP Metadata _].
  rewrite Metadata List.nth_error_map ActualLookup. reflexivity.
Qed.

Lemma unpack_struct_field_total s storage signedness payload :
  closed_value_typing s payload (closed_storage_value_type storage) ->
  (match storage, signedness with
   | ST_value _, None | ST_packed _, Some _ => true
   | _, _ => false
   end) ->
  exists value, unpack_struct_field storage signedness payload = Some value /\
    closed_value_typing s value (closed_storage_value_type storage).
Proof.
  destruct storage as [type|packed], signedness as [signed|]; simpl;
    move => Typed Valid; try discriminate.
  - by exists payload.
  - destruct payload as [[n|n|n|n]|vector|ref];
      unfold closed_value_typing in Typed; simpl in Typed; try discriminate.
    + eexists. split; first reflexivity. by unfold closed_value_typing; simpl.
    + destruct (typeof_closed_ref s ref); by simpl in Typed; rewrite ?andbF in Typed.
Qed.

Lemma interp_struct_get_inherited s inst signedness index field id fields
    declaration descriptor address object :
  store_typing s ->
  resolve_struct_type s inst index = Some (id, fields) ->
  expand_defined_type (s_types s) id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  lookup_N fields field = Some descriptor ->
  lookup_N (s_gc s) address = Some object ->
  gcinst_typing s object ->
  defined_type_matches (s_types s) (gcinst_type object) id = true ->
  (match field_storage descriptor, signedness with
   | ST_value _, None | ST_packed _, Some _ => true
   | _, _ => false
   end) ->
  exists value,
    interp_struct_get s inst signedness index field (VAL_ref_gc address) =
      Some (Some value) /\
    closed_value_typing s value (closed_storage_value_type (field_storage descriptor)).
Proof.
  move => Store Runtime Expanded Kind Field Object Typed Matches Valid.
  destruct (gcinst_inherited_field Store Typed Matches Expanded Kind Field)
    as [actual_field [payload [Payload [Matching [Actual Expected]]]]].
  have Valid' :
    (match field_storage descriptor with
     | ST_value _ => fun signedness : option sx =>
         match signedness with Some _ => false | None => true end
     | ST_packed _ => fun signedness : option sx =>
         match signedness with Some _ => true | None => false end
     end signedness).
  { by destruct (field_storage descriptor). }
  destruct (unpack_struct_field_total (signedness := signedness) Expected Valid')
    as [value [Read Accepted]].
  exists value. split; last exact Accepted.
  by rewrite /interp_struct_get Runtime Field Object Matches /lookup_N Payload Read.
Qed.

Lemma gc_store_replace_extension s address object updated :
  lookup_N (s_gc s) address = Some object ->
  gc_extension object updated ->
  store_extension s
    (upd_s_gc s (set_nth updated (s_gc s) (N.to_nat address) updated)).
Proof.
  move => Object Updated.
  have Related := gc_objects_update_extension Object Updated.
  have Length := all2_size Related.
  unfold store_extension, upd_s_gc; simpl.
  have Same := store_extension_same s.
  unfold store_extension in Same.
  apply/andP. split; first by move/andP: Same => [Old _].
  unfold component_extension.
  rewrite !length_is_size Length leqnn /= take_size.
  exact Related.
Qed.

Lemma interp_struct_set_extension s inst index field ref value later :
  store_typing s ->
  interp_struct_set s inst index field ref value = Some (Some later) ->
  store_extension s later.
Proof.
  move => Store.
  unfold interp_struct_set.
  destruct (resolve_struct_type s inst index) as [[id fields]|] eqn:Runtime;
    last discriminate.
  have Expanded : exists declaration,
      expand_defined_type (s_types s) id = Some declaration /\
      subtype_composite declaration = Comp_struct fields.
  { unfold resolve_struct_type in Runtime.
    destruct (resolve_inst_type inst index); last discriminate.
    destruct (expand_defined_type (s_types s) d) as [declaration|] eqn:Expanded;
      last discriminate.
    destruct (subtype_composite declaration) eqn:Kind; try discriminate.
    injection Runtime as <- <-. by exists declaration. }
  destruct Expanded as [declaration [Expanded Kind]].
  destruct (lookup_N fields field) as [[mut storage]|] eqn:Field; last discriminate.
  destruct mut; first discriminate.
  destruct ref as [heap|function|external|bits|address]; try discriminate.
  destruct (lookup_N (s_gc s) address) as [object|] eqn:Object; last discriminate.
  destruct (defined_type_matches (s_types s) (gcinst_type object) id) eqn:Matches;
    last discriminate.
  destruct (lookup_N (gcinst_fields object) field) as [old|] eqn:Payload;
    last discriminate.
  cbn [field_storage].
  destruct (pack_field_value storage value) as [packed|]; last discriminate.
  move => [<-].
  have ObjectTyped : gcinst_typing s object.
  { unfold store_typing in Store. destruct s; simpl in *.
    destruct Store as [_ [_ [_ [_ [_ [_ [_ Objects]]]]]]].
    apply List.Forall_forall with (x := object) in Objects; first exact Objects.
    by eapply List.nth_error_In; eauto. }
  destruct (gcinst_inherited_mutable_field Store ObjectTyped Matches Expanded Kind Field)
    as [actual_declaration [actual_fields [Actual [ActualKind [ActualField Mutable]]]]].
  eapply gc_store_replace_extension; first exact Object.
  by eapply gcinst_write_extension; eauto.
Qed.

Lemma closed_struct_reference_shape s ref id declaration fields :
  store_typing s ->
  expand_defined_type (s_types s) id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  closed_value_typing s (VAL_ref ref) (CV_ref true (CH_defined (CT_def id))) ->
  (exists heap, ref = VAL_ref_null heap) \/
  (exists address object, ref = VAL_ref_gc address /\
    lookup_N (s_gc s) address = Some object /\
    defined_type_matches (s_types s) (gcinst_type object) id = true).
Proof.
  move => Store Expanded Kind Typed.
  have Registry := store_typing_canonical_registry _ Store.
  destruct ref as [heap|address|external|bits|address].
  - left. by exists heap.
  - unfold closed_value_typing, typeof_closed_value, typeof_closed_ref in Typed.
    destruct (lookup_N (s_funcs s) address) as [function|] eqn:Function.
    2: { unfold lookup_func_defined_type in Typed. by rewrite Function in Typed. }
    destruct (store_typing_function_expansion_agreement _ _ _ Store Function)
      as [actual [signature [Identity [Closed FunctionExpanded]]]].
    rewrite Identity /= in Typed.
    move/andP: Typed => [_ Matches].
    destruct (defined_struct_matches_fields _ _ _ _ _ Registry Matches Expanded Kind)
      as [actual_declaration [actual_fields [Actual [ActualKind _]]]].
    unfold expand_function_type in FunctionExpanded.
    by rewrite Actual ActualKind in FunctionExpanded.
  - unfold closed_value_typing, typeof_closed_value, typeof_closed_ref in Typed.
    simpl in Typed.
    destruct (defined_heap_kind (s_types s) id); by simpl in Typed; rewrite ?andbF in Typed.
  - unfold closed_value_typing, typeof_closed_value, typeof_closed_ref in Typed.
    simpl in Typed.
    destruct (defined_heap_kind (s_types s) id); by simpl in Typed; rewrite ?andbF in Typed.
  - unfold closed_value_typing, typeof_closed_value, typeof_closed_ref in Typed.
    destruct (lookup_N (s_gc s) address) as [object|] eqn:Object; last discriminate.
    simpl in Typed. move/andP: Typed => [_ Matches].
    right. by exists address, object.
Qed.

Lemma interp_struct_set_payload s inst index field address value later
    id fields descriptor :
  store_typing s ->
  resolve_struct_type s inst index = Some (id, fields) ->
  lookup_N fields field = Some descriptor ->
  closed_value_typing s value
    (closed_storage_value_type (field_storage descriptor)) ->
  interp_struct_set s inst index field (VAL_ref_gc address) value = Some (Some later) ->
  exists object updated,
    lookup_N (s_gc s) address = Some object /\
    later = upd_s_gc s (set_nth updated (s_gc s) (N.to_nat address) updated) /\
    gc_extension object updated /\
    gcinst_typing s updated.
Proof.
  move => Store Runtime Field Value Written.
  have Extension := interp_struct_set_extension Store Written.
  have Expanded : exists declaration,
      expand_defined_type (s_types s) id = Some declaration /\
      subtype_composite declaration = Comp_struct fields.
  { unfold resolve_struct_type in Runtime.
    destruct (resolve_inst_type inst index); last discriminate.
    destruct (expand_defined_type (s_types s) d) as [declaration|] eqn:Expanded;
      last discriminate.
    destruct (subtype_composite declaration) eqn:Kind; try discriminate.
    injection Runtime as <- <-. by exists declaration. }
  destruct Expanded as [declaration [Expanded Kind]].
  unfold interp_struct_set in Written. rewrite Runtime Field in Written.
  destruct descriptor as [mut storage]. simpl in Written, Value, Field.
  destruct mut; first discriminate.
  destruct (lookup_N (s_gc s) address) as [object|] eqn:Object; last discriminate.
  destruct (defined_type_matches (s_types s) (gcinst_type object) id) eqn:Matches;
    last discriminate.
  destruct (lookup_N (gcinst_fields object) field) as [old|] eqn:Payload;
    last discriminate.
  destruct (pack_field_value_total Value) as [packed [Packed Accepted]].
  rewrite Packed in Written. injection Written as <-.
  have ObjectTyped : gcinst_typing s object.
  { unfold store_typing in Store. destruct s; simpl in *.
    destruct Store as [_ [_ [_ [_ [_ [_ [_ Objects]]]]]]].
    apply List.Forall_forall with (x := object) in Objects; first exact Objects.
    by eapply List.nth_error_In; eauto. }
  destruct (gcinst_inherited_mutable_field Store ObjectTyped Matches Expanded Kind Field)
    as [actual_declaration [actual_fields [Actual [ActualKind [ActualField Mutable]]]]].
  eexists object, _. split; first reflexivity.
  split; first reflexivity.
  split.
  - by eapply gcinst_write_extension; eauto.
  - by eapply gcinst_write_typed; eauto.
Qed.

Lemma inst_struct_field_agreement s inst C index field fields descriptor :
  inst_typing s inst = Some C ->
  lookup_struct_type (tc_types C) index = Some fields ->
  lookup_N fields field = Some descriptor ->
  exists id closed_fields closed_descriptor declaration,
    resolve_inst_type inst index = Some id /\
    expand_defined_type (s_types s) id = Some declaration /\
    subtype_composite declaration = Comp_struct closed_fields /\
    resolve_struct_type s inst index = Some (id, closed_fields) /\
    close_field_type (inst_defined_types inst) 0 descriptor = Some closed_descriptor /\
    lookup_N closed_fields field = Some closed_descriptor.
Proof.
  move => Instance Struct Field.
  destruct (inst_struct_type_agreement Instance Struct)
    as [id [closed_fields [declaration [Identity [Expanded [Kind [Closed Runtime]]]]]]].
  destruct (those_map_lookup Closed Field) as [closed_descriptor [Descriptor Lookup]].
  by exists id, closed_fields, closed_descriptor, declaration.
Qed.

Lemma closed_struct_operand_ref s value id :
  closed_operand_typing s value (CO_value (CV_ref true (CH_defined (CT_def id)))) ->
  exists ref, value = VAL_ref ref /\
    closed_value_typing s value (CV_ref true (CH_defined (CT_def id))).
Proof.
  destruct value as [number|vector|ref]; simpl; move => Typed.
  - by unfold closed_value_typing in Typed; destruct number;
      simpl in Typed; rewrite ?andbF in Typed.
  - by unfold closed_value_typing in Typed; destruct vector;
      simpl in Typed; rewrite ?andbF in Typed.
  - by exists ref.
Qed.

Lemma closed_field_operand names descriptor closed :
  close_field_type names 0 descriptor = Some closed ->
  interpret_operand_type names (storage_value_type (field_storage descriptor)) =
    CO_value (closed_storage_value_type (field_storage closed)).
Proof.
  move => Closed.
  by rewrite /interpret_operand_type
    (close_concrete_operand _ _ _ (close_field_value_type Closed)).
Qed.

Lemma closed_field_read_valid names descriptor closed signedness :
  close_field_type names 0 descriptor = Some closed ->
  struct_read_valid (field_storage descriptor) signedness =
    struct_read_valid (field_storage closed) signedness.
Proof.
  destruct descriptor as [mut [type|packed]];
    unfold close_field_type, close_storage_type; simpl.
  - destruct (close_value_type names 0 type); last discriminate.
    by move => [<-].
  - by move => [<-].
Qed.

Lemma interp_struct_get_operands_total s inst C signedness index field fields descriptor values :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type (tc_types C) index = Some fields ->
  lookup_N fields field = Some descriptor ->
  struct_read_valid (field_storage descriptor) signedness ->
  closed_operands_typing s values
    (interpret_operand_results (inst_defined_types inst) [::struct_ref_type index]) ->
  exists result,
    interp_struct_get_operands s inst signedness index field values = Some result /\
    match result with
    | Some value => closed_operand_typing s value
        (interpret_operand_type (inst_defined_types inst)
          (storage_value_type (field_storage descriptor)))
    | None => True
    end.
Proof.
  move => Store Instance Struct Field Valid Values.
  destruct (inst_struct_field_agreement Instance Struct Field)
    as [id [closed_fields [closed_descriptor [declaration
      [Identity [Expanded [Kind [Runtime [Closed Lookup]]]]]]]]].
  cbn [interpret_operand_results List.map] in Values.
  rewrite /struct_ref_type (resolved_reference_operand true Identity) in Values.
  destruct values as [|value [|extra rest]]; simpl in Values;
    rewrite ?andbF in Values; try discriminate.
  move/andP: Values => [Typed _].
  destruct (closed_struct_operand_ref Typed) as [ref [-> RefTyped]].
  destruct (closed_struct_reference_shape Store Expanded Kind RefTyped)
    as [[heap ->]|[address [object [-> [Object Matches]]]]].
  - exists None. split; last exact I.
    by rewrite /interp_struct_get_operands /interp_struct_get Runtime Lookup.
  - have ObjectTyped : gcinst_typing s object.
    { unfold store_typing in Store. destruct s; simpl in *.
      destruct Store as [_ [_ [_ [_ [_ [_ [_ Objects]]]]]]].
      apply List.Forall_forall with (x := object) in Objects; first exact Objects.
      by eapply List.nth_error_In; eauto. }
    rewrite (closed_field_read_valid signedness Closed) in Valid.
    destruct (interp_struct_get_inherited Store Runtime Expanded Kind Lookup Object
      ObjectTyped Matches Valid) as [read [Read Accepted]].
    exists (Some read). split; first exact Read.
    by rewrite (closed_field_operand Closed).
Qed.

Lemma close_field_mutability names descriptor closed :
  close_field_type names 0 descriptor = Some closed ->
  field_mutability closed = field_mutability descriptor.
Proof.
  unfold close_field_type.
  destruct (close_storage_type names 0 (field_storage descriptor)); last discriminate.
  by move => [<-].
Qed.

Lemma interp_struct_set_operands_total s inst C index field fields descriptor values :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type (tc_types C) index = Some fields ->
  lookup_N fields field = Some descriptor ->
  field_mutability descriptor = MUT_var ->
  closed_operands_typing s values
    (interpret_operand_results (inst_defined_types inst)
      [::struct_ref_type index; storage_value_type (field_storage descriptor)]) ->
  exists result, interp_struct_set_operands s inst index field values = Some result.
Proof.
  move => Store Instance Struct Field Mutable Values.
  destruct (inst_struct_field_agreement Instance Struct Field)
    as [id [closed_fields [closed_descriptor [declaration
      [Identity [Expanded [Kind [Runtime [Closed Lookup]]]]]]]]].
  cbn [interpret_operand_results List.map] in Values.
  rewrite /struct_ref_type (resolved_reference_operand true Identity)
    (closed_field_operand Closed) in Values.
  destruct values as [|reference [|value [|extra rest]]]; simpl in Values;
    rewrite ?andbF in Values; try discriminate.
  move/andP: Values => [RefTyped /andP [ValueTyped _]].
  destruct (closed_struct_operand_ref RefTyped) as [ref [-> Typed]].
  have Mut := close_field_mutability Closed. rewrite Mutable in Mut.
  destruct (closed_struct_reference_shape Store Expanded Kind Typed)
    as [[heap ->]|[address [object [-> [Object Matches]]]]].
  - exists None.
    by rewrite /interp_struct_set_operands /interp_struct_set Runtime Lookup Mut.
  - have ObjectTyped : gcinst_typing s object.
    { unfold store_typing in Store. destruct s; simpl in *.
      destruct Store as [_ [_ [_ [_ [_ [_ [_ Objects]]]]]]].
      apply List.Forall_forall with (x := object) in Objects; first exact Objects.
      by eapply List.nth_error_In; eauto. }
    destruct (gcinst_inherited_field Store ObjectTyped Matches Expanded Kind Lookup)
      as [actual_field [payload [Payload _]]].
    destruct (pack_field_value_total ValueTyped) as [packed [Packed _]].
    unfold interp_struct_set_operands, interp_struct_set.
    rewrite Runtime Lookup Mut Object Matches /lookup_N Payload Packed.
    by eexists.
Qed.

Lemma struct_operand_composition s names values types inputs expected outputs before middle after :
  canonical_registry_valid (s_types s) ->
  all2 field_operand_matches inputs expected ->
  List.length values = List.length expected ->
  closed_values_typing s values types ->
  closed_instr_subtyping (s_types s) (Closed_ft nil (lift_closed_result_type types))
    (Closed_ft before middle) ->
  closed_instr_subtyping (s_types s)
    (Closed_ft (interpret_operand_results names inputs) (interpret_operand_results names outputs))
    (Closed_ft middle after) ->
  closed_instr_subtyping (s_types s)
    (Closed_ft nil (interpret_operand_results names outputs)) (Closed_ft before after) /\
  closed_operands_typing s values (interpret_operand_results names expected).
Proof.
  move => Registry Matching Length Values First Last.
  have Inputs := all2_size Matching. rewrite -!length_is_size in Inputs.
  have Exact : List.length (lift_closed_result_type types) =
      List.length (interpret_operand_results names inputs).
  { by rewrite lift_closed_result_length interpret_operand_results_length Inputs
      -(closed_values_length _ _ _ Values) Length. }
  destruct (closed_instr_compose_eq _ _ _ _ _ _ _ _ First Last Exact)
    as [Principal Arguments].
  split; first exact Principal.
  eapply field_operands_acceptance; first exact Matching.
  eapply closed_operands_transport; [exact Registry|exact Arguments|].
  by rewrite -lift_values_typing.
Qed.

(* Initialization previews need not yet satisfy full inst_typing: functions may
   mention globals/tables that have not been allocated. Only checked canonical
   declaration agreement is used for constructor resolution. *)
Lemma initializer_struct_agreement s inst index fields :
  source_type_identitiesb (s_types s) (inst_defined_types inst)
    (inst_types inst) (inst_defined_types inst) ->
  lookup_struct_type (inst_types inst) index = Some fields ->
  exists id closed declaration,
    resolve_inst_type inst index = Some id /\
    expand_defined_type (s_types s) id = Some declaration /\
    subtype_composite declaration = Comp_struct closed /\
    those (List.map (close_field_type (inst_defined_types inst) 0) fields) = Some closed /\
    resolve_struct_type s inst index = Some (id, closed).
Proof.
  move => Identities Lookup.
  destruct (lookup_struct_type_kind Lookup) as [[final supers composite] [Entry Kind]].
  simpl in Kind. subst composite.
  apply source_type_identitiesb_correct in Identities.
  destruct (Forall2_lookup Identities Entry)
    as [id [Resolved [declaration [Closed Expanded]]]].
  unfold close_subtype, close_composite_type in Closed. simpl in Closed.
  destruct (_ && _); last discriminate.
  destruct (those0 (List.map (close_type_index (inst_defined_types inst) 0) supers))
    as [parents|]; last discriminate.
  destruct (those0 (List.map (close_field_type (inst_defined_types inst) 0) fields))
    as [closed|] eqn:Fields; last discriminate.
  injection Closed as <-.
  exists id, closed, (Sub_type final parents (Comp_struct closed)).
  repeat split; try assumption.
  - by rewrite -those_those0.
  - by rewrite /resolve_struct_type /resolve_inst_type /lookup_N Resolved Expanded.
Qed.

Theorem initializer_struct_new_typed s inst default index fields values :
  canonical_registry_valid (s_types s) ->
  source_type_identitiesb (s_types s) (inst_defined_types inst)
    (inst_types inst) (inst_defined_types inst) ->
  lookup_struct_type (inst_types inst) index = Some fields ->
  struct_new_valid default fields ->
  closed_operands_typing s values (interpret_operand_results (inst_defined_types inst)
    (struct_new_inputs default fields)) ->
  exists later ref id object,
    interp_struct_new s inst default index values = Some (later, ref) /\
    resolve_inst_type inst index = Some id /\
    later = upd_s_gc s (s_gc s ++ [::object]) /\
    gcinst_typing later object /\
    closed_value_typing later (VAL_ref ref) (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Registry Identities Lookup Valid Values.
  destruct (initializer_struct_agreement Identities Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  have Operands : exists operands,
      (if default then
        values = nil /\ those (List.map (fun field => closed_default_value (s_types s)
          (closed_storage_value_type (field_storage field))) closed) = Some operands
       else operands = values) /\
      all2 (fun value field => closed_value_typing s value
        (closed_storage_value_type (field_storage field))) operands closed.
  { destruct default.
    - destruct values; last discriminate.
      destruct (struct_defaults_typed Closed Valid
        (expanded_struct_field_valid Registry Expanded Kind))
        as [defaults [Defaults Typed]].
      by exists defaults.
    - exists values. split; first reflexivity.
      by rewrite /struct_new_inputs (closed_struct_operands s values Closed) in Values. }
  destruct Operands as [operands [Selected Typed]].
  destruct (alloc_struct_total id Typed) as [later [ref Allocated]].
  destruct (alloc_struct_typed Expanded Kind Typed Allocated)
    as [object [World [Reference [Object Result]]]].
  exists later, ref, id, object. repeat split; try assumption.
  rewrite /interp_struct_new Runtime.
  destruct default.
  - destruct Selected as [-> Defaults]. by rewrite eq_refl Defaults.
  - by rewrite -Selected.
Qed.

End Host.
