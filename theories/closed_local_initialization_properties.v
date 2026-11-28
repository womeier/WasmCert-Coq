(** Definite initialization for optional local slots with concrete closed types.
    An absent slot is never classified as a value. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List NArith.
From Wasm Require Import typing local_initialization_properties gc_closed_runtime_properties
  gc_declaration_typing properties.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Lemma closed_local_values_length s slots types :
  closed_local_values_typing s slots types ->
  length slots = length types.
Proof.
  unfold closed_local_values_typing; move => Typed.
  apply all2_size in Typed.
  by rewrite !length_is_size.
Qed.

Lemma closed_local_values_some s values types :
  closed_local_values_typing s (map Some values) types =
    closed_values_typing s values types.
Proof.
  move: types; induction values; destruct types => //=.
  by rewrite IHvalues.
Qed.

Lemma closed_local_values_append s left right types types' :
  closed_local_values_typing s left types ->
  closed_local_values_typing s right types' ->
  closed_local_values_typing s (left ++ right) (types ++ types').
Proof.
  move: types; induction left; destruct types => //=.
  move/andP => [Head Tail] Right.
  apply/andP; split; [exact Head |by apply IHleft].
Qed.

Lemma closed_local_values_extension s s' slots types :
  store_extension s s' ->
  closed_local_values_typing s slots types ->
  closed_local_values_typing s' slots types.
Proof.
  move => Extension; move: types.
  induction slots as [|slot slots IH]; move => [|t types] => //=.
  move/andP => [Head Tail]; apply/andP; split.
  - destruct slot as [v|]; last exact Head.
    by eapply closed_value_typing_store_extension; eauto.
  - by apply IH.
Qed.

Lemma runtime_local_slot_closed s names source slot :
  runtime_local_slot s.(s_types) names source = Some slot ->
  exists concrete,
    gc_type_context.close_value_type names 0 source = Some concrete /\
    closed_local_value_typing s slot concrete.
Proof.
  unfold runtime_local_slot.
  destruct (gc_type_context.close_value_type names 0 source)
    as [concrete|] eqn:Closed => //.
  destruct (gc_declaration_typing.closed_value_validb (s_types s) concrete) => //.
  destruct concrete as [number|vector|nullable heap].
  - rewrite /runtime_default_val Closed /=.
    move => [<-]; exists (CV_num number); split; first reflexivity.
    by destruct number.
  - rewrite /runtime_default_val Closed /=.
    move => [<-]; exists (CV_vec vector); split; first reflexivity.
    by destruct vector.
  - destruct nullable.
    + rewrite /runtime_default_val Closed /=.
      destruct (lower_closed_null (s_types s) heap) as [ref|] eqn:Lower => //=.
      move => [<-]; exists (CV_ref true heap); split; first reflexivity.
      exact (lower_closed_null_typed s heap ref Lower).
    + move => [<-]; exists (CV_ref false heap); by split.
Qed.

Lemma runtime_local_slots_closed s names types slots :
  runtime_local_slots s.(s_types) names types = Some slots ->
  exists concrete,
    close_result_type names types = Some concrete /\
    closed_local_values_typing s slots concrete.
Proof.
  unfold runtime_local_slots, close_result_type.
  setoid_rewrite <- those_those0.
  move: slots; induction types as [|t types IH]; move => slots.
  - move => [<-]; exists nil; by split.
  - cbn [seq.map List.map those0].
    destruct (runtime_local_slot (s_types s) names t) as [slot|] eqn:Head => //.
    destruct (those0 _) as [rest|] eqn:Tail => //.
    move => [<-].
    destruct (runtime_local_slot_closed Head) as [ct [TypeClosed Typed]].
    destruct (IH rest (Logic.eq_refl _)) as [cts [Types Rest]].
    exists (ct :: cts); split.
    + cbn [seq.map List.map those0].
      by rewrite TypeClosed /= Types.
    + by apply/andP; split.
Qed.

Lemma runtime_local_slot_prefix base suffix names source slot :
  runtime_local_slot base names source = Some slot ->
  runtime_local_slot (base ++ suffix) names source = Some slot.
Proof.
  unfold runtime_local_slot.
  destruct (gc_type_context.close_value_type names 0 source) as [closed|] => //.
  destruct (closed_value_validb base closed) eqn:Valid => //.
  rewrite (closed_value_validb_prefix _ suffix _ Valid).
  destruct closed as [number|vector|nullable heap];
    try destruct nullable; try by move => [<-].
  all: destruct (runtime_default_val base names source) as [value|] eqn:Default => //.
  all: move => [<-]; by rewrite (runtime_default_val_prefix _ suffix _ _ _ Default).
Qed.

Lemma runtime_local_slots_prefix base suffix names types slots :
  runtime_local_slots base names types = Some slots ->
  runtime_local_slots (base ++ suffix) names types = Some slots.
Proof.
  unfold runtime_local_slots.
  setoid_rewrite <- those_those0.
  move: slots; induction types as [|t types IH]; move => slots => /=.
  - by move => [<-].
  - destruct (runtime_local_slot base names t) as [slot|] eqn:Head => //.
    destruct (those0 _) as [rest|] eqn:Tail => //.
    move => [<-].
    rewrite (runtime_local_slot_prefix suffix Head) /=.
    by rewrite (IH rest (Logic.eq_refl _)).
Qed.

Lemma closed_initialized_locals_lookup s slots types I n t :
  closed_initialized_locals_typing s slots types I ->
  List.nth_error types n = Some t ->
  List.nth_error I n = Some true ->
  exists v, List.nth_error slots n = Some (Some v) /\
    closed_value_typing s v t.
Proof.
  move => Typed; move: n t.
  induction Typed; move => [|n] expected TypeLookup Initialized => //=.
  - injection TypeLookup as <-. exists v; split; [reflexivity |assumption].
  - by eapply IHTyped; eauto.
  - by eapply IHTyped; eauto.
Qed.

Lemma closed_initialized_locals_weaken s slots types I J :
  closed_initialized_locals_typing s slots types I ->
  local_init_le J I ->
  closed_initialized_locals_typing s slots types J.
Proof.
  move => Typed; move: J.
  induction Typed; move => J Le.
  - destruct J; inversion Le; constructor.
  - destruct J as [|b' J]; inversion Le; subst.
    constructor; [assumption |by apply IHTyped].
  - destruct J as [|b' J]; inversion Le as [|a b xs ys Head Tail]; subst.
    destruct b'; first by have Impossible := Head (Logic.eq_refl true).
    constructor; [assumption |by apply IHTyped].
Qed.

Lemma closed_local_slot_closing s names slot source closed :
  gc_type_context.close_value_type names 0 source = Some closed ->
  local_value_typing s names slot source ->
  closed_local_value_typing s slot closed.
Proof.
  move => Close; destruct slot as [v|].
  - unfold local_value_typing, value_typing, closed_local_value_typing.
    by rewrite Close.
  - unfold local_value_typing.
    rewrite Close.
    destruct closed as [number|vector|nullable heap] => //.
    by destruct nullable.
Qed.

Lemma local_values_typing_closes s names slots types :
  local_values_typing s names slots types ->
  exists concrete, close_result_type names types = Some concrete /\
    closed_local_values_typing s slots concrete.
Proof.
  move: types; induction slots as [|slot slots IH]; move => [|t types] => //=.
  - move => _; exists nil; by split.
  - move/andP => [Head Tail].
    destruct (gc_type_context.close_value_type names 0 t) as [ct|] eqn:Closed.
    2: { destruct slot; unfold local_value_typing in Head;
         try unfold value_typing in Head;
         rewrite ?Closed in Head; discriminate Head. }
    destruct (IH types Tail) as [cts [Types Rest]].
    exists (ct :: cts); split.
    + unfold close_result_type in *.
      rewrite -!those_those0 /= Closed /=.
      by rewrite -those_those0 in Types; rewrite Types.
    + apply/andP; split; last exact Rest.
      exact (closed_local_slot_closing Closed Head).
Qed.

Lemma initialized_locals_closing s names slots types I closed :
  initialized_locals_typing s names slots types I ->
  close_result_type names types = Some closed ->
  closed_initialized_locals_typing s slots closed I.
Proof.
  unfold close_result_type.
  setoid_rewrite <- those_those0.
  move => Typed; move: closed.
  induction Typed; move => closed Close.
  - by injection Close as <-; constructor.
  - cbn [seq.map List.map those0] in Close.
    destruct (gc_type_context.close_value_type names 0 t) as [ct|] eqn:TypeClosed => //.
    destruct (those0 _) as [cts|] eqn:Types => //.
    injection Close as <-.
    constructor.
    + by move: H; rewrite /value_typing TypeClosed.
    + apply IHTyped. reflexivity.
  - cbn [seq.map List.map those0] in Close.
    destruct (gc_type_context.close_value_type names 0 t) as [ct|] eqn:TypeClosed => //.
    destruct (those0 _) as [cts|] eqn:Types => //.
    injection Close as <-.
    constructor.
    + exact (closed_local_slot_closing TypeClosed H).
    + apply IHTyped. reflexivity.
Qed.

Lemma closed_initialized_locals_write s slots types I n t v :
  closed_initialized_locals_typing s slots types I ->
  List.nth_error types n = Some t ->
  closed_value_typing s v t ->
  closed_initialized_locals_typing s
    (set_nth None slots n (Some v)) types (set_nth false I n true).
Proof.
  move => Typed; move: n t.
  induction Typed; move => [|n] expected Lookup Value => //=.
  - injection Lookup as <-. by constructor.
  - constructor; [assumption |by eapply IHTyped; eauto].
  - injection Lookup as <-. by constructor.
  - constructor; [assumption |by eapply IHTyped; eauto].
Qed.

Lemma closed_initialized_locals_get s slots types I index t :
  closed_initialized_locals_typing s slots types I ->
  lookup_N types index = Some t ->
  lookup_N I index = Some true ->
  exists v, lookup_N slots index = Some (Some v) /\ closed_value_typing s v t.
Proof.
  unfold lookup_N; apply closed_initialized_locals_lookup.
Qed.

Lemma runtime_local_slot_initialized registry names source slot :
  runtime_local_slot registry names source = Some slot ->
  (match slot with Some _ => true | None => false end) =
    (default_val source != None).
Proof.
  unfold runtime_local_slot.
  destruct source as [number|vector|[nullable heap]|];
    cbn [runtime_default_val
      gc_type_context.close_value_type default_val ref_nullable ref_heap].
  - by move => [<-].
  - destruct vector; by move => [<-].
  - destruct (gc_type_context.close_heap_type names 0 heap) as [closed|] eqn:Closed => //.
    cbn [option_map].
    match goal with
    | |- (if ?valid then _ else _) = _ -> _ => destruct valid eqn:Valid
    end => //.
    destruct nullable => //=.
    + rewrite /runtime_default_val /= Closed /=.
      destruct (lower_closed_null registry closed) => //=.
      by move => [<-].
    + by move => [<-].
  - discriminate.
Qed.

Lemma runtime_local_slots_initialized registry names types slots :
  runtime_local_slots registry names types = Some slots ->
  initialized_slots slots =
    List.map (fun t => default_val t != None) types.
Proof.
  unfold runtime_local_slots.
  setoid_rewrite <- those_those0.
  move: slots; induction types as [|t types IH]; move => slots.
  - by move => [<-].
  - cbn [seq.map List.map those0].
    destruct (runtime_local_slot registry names t) as [slot|] eqn:Head => //.
    destruct (those0 _) as [rest|] eqn:Tail => //.
    move => [<-]; cbn [initialized_slots seq.map List.map].
    rewrite (runtime_local_slot_initialized Head).
    f_equal. exact (IH rest (Logic.eq_refl _)).
Qed.

Lemma initialized_native_runtime_body_admissible
    registry names args params locals slots body O arity :
  length args = length params ->
  runtime_local_slots registry names locals = Some slots ->
  local_init_sequence (initial_local_state params locals) body O ->
  exists final,
    check_administrative_local_init_sequence
      [::AI_label arity nil (to_e_list body)]
      (initialized_slots (map Some args ++ slots)) = Some final.
Proof.
  move => Length Slots Body.
  rewrite initialized_slots_cat initialized_slots_some.
  rewrite (runtime_local_slots_initialized Slots) Length.
  change (exists final, check_administrative_local_init_sequence
    [::AI_label arity nil (to_e_list body)]
    (initial_local_state params locals) = Some final).
  exists (initial_local_state params locals).
  cbn [check_administrative_local_init_sequence check_administrative_local_init].
  fold check_administrative_local_init_sequence.
  rewrite administrative_local_init_source.
  by rewrite (proj2 (check_local_init_sequence_correct _ _ _) Body).
Qed.

End Host.
