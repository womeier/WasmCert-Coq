(** Reduction soundness of the actual initializer evaluator.
    Pure evaluation retains its unchanged-store contract. Allocation returns
    the actual store and every subsequent instruction runs in that store. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import Relations Relation_Operators NArith.
From Wasm Require Import instantiation_func gc_struct_properties gc_declaration_typing
  gc_type_context gc_declaration_typing_properties gc_closed_runtime_properties
  type_checker type_checker_reflects_typing type_preservation closed_operand_properties.

Set SsrOldRewriteGoalsOrder.

Section Host.
Context `{ho : host}.

Lemma const_reduce_context hs s f vs es es' tail :
  reduce hs s f es hs s f es' ->
  reduce hs s f (v_to_e_list vs ++ es ++ tail)
               hs s f (v_to_e_list vs ++ es' ++ tail).
Proof.
  move => Hred.
  by eapply r_label with (lh := LH_base vs tail); eauto.
Qed.

Lemma interp_const_step_sound hs s f e vs ws :
  interp_const_step s f e vs = Some ws ->
  reduce_trans (hs, s, f, v_to_e_list (rev vs) ++ [::AI_basic e])
               (hs, s, f, v_to_e_list (rev ws)).
Proof.
  destruct e; cbn [interp_const_step] => //.
  - move => [<-].
    rewrite rev_cons /v_to_e_list map_rcons -cats1 /=.
    apply rt_refl.
  - destruct (const_binop n b) eqn:Hconst => //.
    destruct vs as [|v2 vs] => //.
    destruct v2 as [v2| |] => //.
    destruct vs as [|v1 vs] => //.
    destruct v1 as [v1| |] => //.
    destruct (binop_typecheck v1 v2 n b) eqn:Htype => //.
    destruct (app_binop b v1 v2) as [v|] eqn:Happ => //.
    move => [<-].
    repeat rewrite rev_cons.
    rewrite /v_to_e_list !map_rcons -!cats1 /= -!catA.
    apply rt_step.
    change (reduce hs s f
      (v_to_e_list (rev vs) ++ [::$VN v1; $VN v2; AI_basic (BI_binop n b)] ++ nil)
      hs s f (v_to_e_list (rev vs) ++ [::$VN v] ++ nil)).
    apply const_reduce_context.
    apply r_simple.
    by eapply rs_binop_success; eauto.
  - move => [<-].
    rewrite rev_cons /v_to_e_list map_rcons -cats1 /=.
    apply rt_refl.
  - destruct (lower_source_null s (f_inst f) h) as [ref|] eqn:Lower => //.
    move => [<-].
    rewrite rev_cons /v_to_e_list map_rcons -cats1 /=.
    apply rt_step.
    change (reduce hs s f
      (v_to_e_list (rev vs) ++ [::AI_basic (BI_ref_null h)] ++ nil)
      hs s f (v_to_e_list (rev vs) ++ [::$V (VAL_ref ref)] ++ nil)).
    apply const_reduce_context.
    by apply r_ref_null.
  - destruct (lookup_N (inst_funcs (f_inst f)) f0) as [addr|] eqn:Lookup => //.
    move => [<-].
    rewrite rev_cons /v_to_e_list map_rcons -cats1 /=.
    apply rt_step.
    change (reduce hs s f
      (v_to_e_list (rev vs) ++ [::AI_basic (BI_ref_func f0)] ++ nil)
      hs s f (v_to_e_list (rev vs) ++ [::$V (VAL_ref (VAL_ref_func addr))] ++ nil)).
    apply const_reduce_context.
    by apply r_ref_func.
  - destruct (sglob_val s (f_inst f) g) as [v|] eqn:Lookup => //.
    move => [<-].
    rewrite rev_cons /v_to_e_list map_rcons -cats1 /=.
    apply rt_step.
    change (reduce hs s f
      (v_to_e_list (rev vs) ++ [::AI_basic (BI_global_get g)] ++ nil)
      hs s f (v_to_e_list (rev vs) ++ [::$V v] ++ nil)).
    apply const_reduce_context.
    by apply r_global_get.
  - destruct vs as [|v vs]; [discriminate|].
    destruct v as [[n|n|n|n]|v|v]; try discriminate.
    move => [<-].
    rewrite !rev_cons /v_to_e_list !map_rcons -!cats1 /= -!catA.
    apply rt_step.
    change (reduce hs s f
      (v_to_e_list (rev vs) ++ [::$VN (VAL_int32 n); AI_basic BI_ref_i31] ++ nil)
      hs s f
      (v_to_e_list (rev vs) ++ [::$V (VAL_ref (VAL_ref_i31 (i31bits_of_i32 n)))] ++ nil)).
    apply const_reduce_context. apply r_simple. apply rs_ref_i31.
Qed.

Lemma const_reduce_trans_suffix hs s f es es' tail :
  reduce_trans (hs, s, f, es) (hs, s, f, es') ->
  reduce_trans (hs, s, f, es ++ tail) (hs, s, f, es' ++ tail).
Proof.
  let append_tail := constr:(fun x : host_state * store_record * frame * list administrative_instruction =>
    let '(hs, s, f, es) := x in (hs, s, f, es ++ tail)) in
  suff Hlift : forall x y, reduce_trans x y ->
    reduce_trans (append_tail x) (append_tail y) by apply Hlift.
  move => x y Hred.
  induction Hred.
  - destruct x as [[[hs1 s1] f1] es1], y as [[[hs2 s2] f2] es2].
    apply rt_step => /=.
    by eapply r_label with (lh := LH_base nil tail); eauto.
  - apply rt_refl.
  - by eapply rt_trans; eauto.
Qed.

Lemma interp_const_stack_sound hs s f es vs ws :
  interp_const_stack s f es vs = Some ws ->
  reduce_trans (hs, s, f, v_to_e_list (rev vs) ++ to_e_list es)
               (hs, s, f, v_to_e_list (rev ws)).
Proof.
  move: vs ws.
  induction es as [|e es IH]; move => vs ws Heval.
  - simpl in Heval; injection Heval as <-.
    rewrite /= cats0. apply rt_refl.
  - cbn [interp_const_stack] in Heval.
    destruct (interp_const_step s f e vs) as [vs'|] eqn:Hstep => //.
    eapply rt_trans; last by eapply IH; eauto.
    change (reduce_trans
      (hs, s, f, v_to_e_list (rev vs) ++ [::AI_basic e] ++ to_e_list es)
      (hs, s, f, v_to_e_list (rev vs') ++ to_e_list es)).
    rewrite catA.
    apply const_reduce_trans_suffix.
    by apply interp_const_step_sound.
Qed.

Lemma init_reduce_trans_suffix hs s later f es es' tail :
  reduce_trans (hs, s, f, es) (hs, later, f, es') ->
  reduce_trans (hs, s, f, es ++ tail) (hs, later, f, es' ++ tail).
Proof.
  let append_tail := constr:(fun x : host_state * store_record * frame * list administrative_instruction =>
    let '(hs, s, f, es) := x in (hs, s, f, es ++ tail)) in
  suff Hlift : forall x y, reduce_trans x y ->
    reduce_trans (append_tail x) (append_tail y) by apply Hlift.
  move => x y Hred. induction Hred.
  - destruct x as [[[hs1 s1] f1] es1], y as [[[hs2 s2] f2] es2].
    apply rt_step => /=.
    by eapply r_label with (lh := LH_base nil tail); eauto.
  - apply rt_refl.
  - by eapply rt_trans; eauto.
Qed.

Lemma interp_init_step_sound hs s f instruction stack later values :
  interp_init_step s f instruction stack = Some (later, values) ->
  reduce_trans (hs, s, f, v_to_e_list (rev stack) ++ [::AI_basic instruction])
    (hs, later, f, v_to_e_list (rev values)).
Proof.
  destruct instruction; cbn [interp_init_step];
    try solve [
      match goal with
      | |- option_map _ ?evaluation = _ -> _ =>
          destruct evaluation as [result|] eqn:Evaluated; last discriminate;
          move => [<- <-]; by apply interp_const_step_sound
      end].
  destruct (resolve_struct_type s (f_inst f) t) as [[id fields]|] eqn:Resolved;
    last discriminate.
  set arity := if b then 0%nat else length fields.
  destruct (arity <= length stack); last discriminate.
  destruct (interp_struct_new s (f_inst f) b t (rev (take arity stack)))
    as [[allocated ref]|] eqn:Allocated; last discriminate.
  move => [<- <-].
  apply rt_step.
  rewrite rev_cons /v_to_e_list map_rcons -cats1.
  rewrite -{1}(cat_take_drop arity stack) rev_cat map_cat -catA.
  eapply r_label with (lh := LH_base (rev (drop arity stack)) nil)
    (es := v_to_e_list (rev (take arity stack)) ++ [::AI_basic (BI_struct_new b t)])
    (es' := [::$V (VAL_ref ref)]).
  - by apply r_struct_new.
  - by simpl; rewrite ?cats0.
  - by simpl; rewrite ?cats0.
Qed.

Theorem interp_init_stack_sound hs s f instructions stack later values :
  interp_init_stack s f instructions stack = Some (later, values) ->
  reduce_trans (hs, s, f, v_to_e_list (rev stack) ++ to_e_list instructions)
    (hs, later, f, v_to_e_list (rev values)).
Proof.
  move: s stack later values.
  induction instructions as [|instruction rest IH]; move => s stack later values Evaluated.
  - simpl in Evaluated. injection Evaluated as <- <-.
    rewrite /= cats0. apply rt_refl.
  - cbn [interp_init_stack] in Evaluated.
    destruct (interp_init_step s f instruction stack) as [[next produced]|] eqn:Step;
      last discriminate.
    eapply rt_trans; last exact (IH _ _ _ _ Evaluated).
    change (reduce_trans
      (hs, s, f, v_to_e_list (rev stack) ++ [::AI_basic instruction] ++ to_e_list rest)
      (hs, next, f, v_to_e_list (rev produced) ++ to_e_list rest)).
    rewrite catA. apply init_reduce_trans_suffix.
    by apply interp_init_step_sound.
Qed.

Theorem interp_init_expr_sound hs s f instructions later value :
  interp_init_expr s f instructions = Some (later, value) ->
  reduce_trans (hs, s, f, to_e_list instructions) (hs, later, f, [::v_to_e value]).
Proof.
  unfold interp_init_expr.
  destruct (interp_init_stack s f instructions nil) as [[result values]|] eqn:Evaluated;
    last discriminate.
  destruct values as [|produced [|extra rest]]; try discriminate.
  move => [<- <-].
  exact (interp_init_stack_sound hs s f instructions nil result [::produced] Evaluated).
Qed.

Theorem init_global_chain_sound hs s f globals later final values :
  interp_global_chain s f globals = Some (later, final, values) ->
  global_init_chain hs s f globals later final values.
Proof.
  move: s f later final values.
  induction globals as [|global rest IH]; move => s f later final values;
    cbn [interp_global_chain].
  - move => [<- <- <-]. constructor.
  - destruct (interp_init_expr s f (modglob_init global)) as [[evaluated value]|] eqn:Evaluated;
      last discriminate.
    destruct (close_global_type (inst_defined_types (f_inst f)) (modglob_type global))
      as [closed|] eqn:Closed; last discriminate.
    destruct (closed_value_typing evaluated value (tg_t closed)); last discriminate.
    destruct (alloc_glob evaluated (closed, value)) as [next address] eqn:Allocated.
    destruct (interp_global_chain next (const_frame_add_global f address (modglob_type global)) rest)
      as [[[result frame] tail]|] eqn:Tail; last discriminate.
    move => [<- <- <-].
    eapply global_init_chain_cons; eauto.
    by apply interp_init_expr_sound.
Qed.

Theorem init_element_exprs_sound hs s f expressions later refs :
  interp_elem_exprs s f expressions = Some (later, refs) ->
  element_exprs_init hs f s expressions later refs.
Proof.
  move: s later refs.
  induction expressions as [|expression rest IH]; move => s later refs;
    cbn [interp_elem_exprs].
  - move => [<- <-]. constructor.
  - unfold interp_init_ref.
    destruct (interp_init_expr s f expression) as [[next [number|vector|ref]]|] eqn:Evaluated;
      try discriminate.
    destruct (interp_elem_exprs next f rest) as [[result values]|] eqn:Tail;
      last discriminate.
    move => [<- <-]. econstructor; eauto.
    by apply interp_init_expr_sound.
Qed.

Theorem init_elements_sound hs s f elements later refs :
  get_elem_inits s f elements = Some (later, refs) ->
  elements_init_chain hs f s elements later refs.
Proof.
  move: s later refs.
  induction elements as [|element rest IH]; move => s later refs;
    cbn [get_elem_inits].
  - move => [<- <-]. constructor.
  - destruct (interp_elem_exprs s f (modelem_init element)) as [[next values]|] eqn:Evaluated;
      last discriminate.
    destruct (get_elem_inits next f rest) as [[result tail]|] eqn:Tail;
      last discriminate.
    move => [<- <-]. econstructor; eauto.
    by apply init_element_exprs_sound.
Qed.

Definition init_heap_growth (before after : store_record) : Prop :=
  exists objects, after = upd_s_gc before (s_gc before ++ objects).

Lemma init_heap_growth_refl s : init_heap_growth s s.
Proof. exists nil. rewrite cats0. by destruct s. Qed.

Lemma init_heap_growth_trans a b c :
  init_heap_growth a b -> init_heap_growth b c -> init_heap_growth a c.
Proof.
  move => [first ->] [second ->].
  exists (first ++ second). by rewrite /upd_s_gc /= catA.
Qed.

Lemma interp_init_step_heap_growth s f instruction stack later values :
  interp_init_step s f instruction stack = Some (later, values) ->
  init_heap_growth s later.
Proof.
  destruct instruction; cbn [interp_init_step];
    try solve [
      match goal with
      | |- option_map _ ?evaluation = _ -> _ =>
          destruct evaluation as [result|]; last discriminate;
          move => [<- _]; exact (init_heap_growth_refl s)
      end].
  destruct (resolve_struct_type s (f_inst f) t) as [[id fields]|] eqn:Resolved;
    last discriminate.
  destruct (_ <= _); last discriminate.
  unfold interp_struct_new. rewrite Resolved.
  destruct b.
  - destruct (_ == _); last discriminate.
    destruct (those _) as [defaults|]; last discriminate.
    unfold alloc_struct.
    destruct (_ == _); last discriminate.
    destruct (those _) as [packed|]; last discriminate.
    move => [<- _]. by eexists.
  - unfold alloc_struct.
    destruct (_ == _); last discriminate.
    destruct (those _) as [packed|]; last discriminate.
    move => [<- _]. by eexists.
Qed.

Theorem interp_init_stack_heap_growth s f instructions stack later values :
  interp_init_stack s f instructions stack = Some (later, values) ->
  init_heap_growth s later.
Proof.
  move: s stack later values.
  induction instructions as [|instruction rest IH]; move => s stack later values Evaluated.
  - simpl in Evaluated. injection Evaluated as <- _. exact (init_heap_growth_refl _).
  - cbn [interp_init_stack] in Evaluated.
    destruct (interp_init_step s f instruction stack) as [[next produced]|] eqn:Step;
      last discriminate.
    eapply init_heap_growth_trans; [by eapply interp_init_step_heap_growth; eauto|].
    exact (IH _ _ _ _ Evaluated).
Qed.

Lemma init_heap_growth_extension s later :
  init_heap_growth s later -> store_extension s later.
Proof.
  move => [objects ->].
  unfold store_extension, upd_s_gc; simpl.
  have Same := store_extension_same s.
  unfold store_extension in Same.
  apply/andP. split; first by move/andP: Same => [Old _].
  unfold component_extension.
  rewrite !length_is_size size_cat leq_addr /= take_size_cat;
    [apply all2_gc_extension_same|reflexivity].
Qed.

Theorem interp_init_expr_heap_growth s f instructions later value :
  interp_init_expr s f instructions = Some (later, value) ->
  init_heap_growth s later.
Proof.
  unfold interp_init_expr.
  destruct (interp_init_stack s f instructions nil) as [[result values]|] eqn:Evaluated;
    last discriminate.
  destruct values as [|produced [|extra rest]]; try discriminate.
  move => [<- _].
  exact (interp_init_stack_heap_growth s f instructions nil result [::produced] Evaluated).
Qed.

Theorem interp_init_expr_extension s f instructions later value :
  interp_init_expr s f instructions = Some (later, value) ->
  store_extension s later.
Proof.
  move => Evaluated. apply init_heap_growth_extension.
  by eapply interp_init_expr_heap_growth; eauto.
Qed.

Lemma init_consume_fields s names expected values types remaining :
  List.Forall2 (fun value type => value_typing s names value type) values types ->
  consume_fields (Build_checker_type types false) expected = Some remaining ->
  exists consumed rest rest_types,
    values = consumed ++ rest /\
    remaining = Build_checker_type rest_types false /\
    List.length consumed = List.length expected /\
    List.Forall2 (fun value type => value_typing s names value type) rest rest_types /\
    all2 (fun value type => value_typing s names value type) consumed expected.
Proof.
  move: values types remaining.
  induction expected as [|target expected IH]; move => values types remaining Typed Consumed.
  - simpl in Consumed. injection Consumed as <-.
    exists nil, values, types. by repeat split.
  - destruct values as [|value values], types as [|type types];
      inversion Typed; subst; simpl in Consumed; try discriminate.
    destruct (field_operand_matches type target) eqn:Matching; last discriminate.
    destruct (IH _ _ _ ltac:(eassumption) Consumed)
      as [consumed [rest [rest_types [Values [Remaining [Length [Rest Accepted]]]]]]].
    exists (value :: consumed), rest, rest_types. repeat split; try assumption.
    + by rewrite Values.
    + simpl. by rewrite Length.
    + apply/andP. split; last exact Accepted.
      by eapply field_operand_acceptance; eauto.
Qed.

Theorem init_struct_checker_step_complete s f C default index types values checked :
  canonical_registry_valid (s_types s) ->
  tc_types C = inst_types (f_inst f) ->
  source_type_identitiesb (s_types s) (inst_defined_types (f_inst f))
    (inst_types (f_inst f)) (inst_defined_types (f_inst f)) ->
  List.Forall2 (fun value type =>
    value_typing s (inst_defined_types (f_inst f)) value type) values types ->
  check_single (context_reverse C) (Some (Build_checker_type types false))
    (BI_struct_new default index) = Some checked ->
  exists later produced output_types,
    checked = Build_checker_type output_types false /\
    interp_init_step s f (BI_struct_new default index) values = Some (later, produced) /\
    store_extension s later /\
    List.Forall2 (fun value type =>
      value_typing later (inst_defined_types (f_inst f)) value type) produced output_types /\
    (List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
     List.Forall (fun object => gcinst_typing later object = true) (s_gc later)).
Proof.
  move => Registry Types Identities Typed Checked.
  cbn [check_single context_reverse] in Checked.
  rewrite lookup_struct_type_reverse Types in Checked.
  destruct (lookup_struct_type (inst_types (f_inst f)) index) as [fields|] eqn:Lookup;
    last discriminate.
  destruct (struct_new_valid default fields) eqn:Valid; last discriminate.
  unfold type_update_fields in Checked.
  destruct (consume_fields (Build_checker_type types false) (rev (struct_new_inputs default fields)))
    as [remaining|] eqn:Consumed; last discriminate.
  destruct (init_consume_fields _ _ _ _ _ _ Typed Consumed)
    as [consumed [rest [rest_types [Values [Remaining [Length [Rest Accepted]]]]]]].
  subst remaining. injection Checked as <-.
  have Arguments : closed_operands_typing s (rev consumed)
    (interpret_operand_results (inst_defined_types (f_inst f)) (struct_new_inputs default fields)).
  { rewrite interpret_results_acceptance /values_typing.
    apply all2_rev in Accepted. by rewrite revK in Accepted. }
  destruct (initializer_struct_new_typed Registry Identities Lookup Valid Arguments)
    as [later [ref [id [object [Allocated [Identity [World [Object Result]]]]]]]].
  have Extension := interp_struct_new_extension Allocated.
  destruct (initializer_struct_agreement Identities Lookup)
    as [actual_id [closed_fields [declaration [Resolve [Expanded [Kind [Closed Runtime]]]]]]].
  have FieldCount := those_length Closed. rewrite List.length_map in FieldCount.
  have Arity : (if default then 0%nat else List.length closed_fields) = List.length consumed.
  { rewrite Length (length_is_size (rev (struct_new_inputs default fields)))
      size_rev -length_is_size /struct_new_inputs.
    destruct default; first reflexivity.
    by rewrite /struct_field_types List.length_map FieldCount. }
  exists later, (VAL_ref ref :: rest),
    (T_ref (Ref_type false (HT_type index)) :: rest_types).
  split; first reflexivity. split.
  - unfold interp_init_step. rewrite Runtime Arity Values.
    have Enough : List.length consumed <= List.length (consumed ++ rest).
    { by rewrite !length_is_size size_cat leq_addr. }
    rewrite Enough /=.
    rewrite !length_is_size take_size_cat; last reflexivity.
    rewrite drop_size_cat; last reflexivity.
    by rewrite Allocated.
  - split; first exact Extension. split.
    + constructor.
      * rewrite -interpret_operand_acceptance (resolved_reference_operand false Identity).
        exact Result.
      * eapply List.Forall2_impl; last exact Rest.
        move => value type Value. by eapply value_typing_extension; eauto.
    + move => OldHeap.
      have OldTyped := gcinsts_extension Extension OldHeap.
      have HeapWorld : s_gc later = s_gc s ++ [::object] by rewrite World.
      rewrite HeapWorld.
      apply List.Forall_app. split; first exact OldTyped.
      by constructor; [|constructor].
Qed.

Lemma init_elements_length s f elements later values :
  get_elem_inits s f elements = Some (later, values) ->
  List.length values = List.length elements.
Proof.
  move: s later values.
  induction elements as [|element rest IH]; move => s later values;
    cbn [get_elem_inits].
  - by move => [_ <-].
  - destruct (interp_elem_exprs s f (modelem_init element)) as [[next refs]|];
      last discriminate.
    destruct (get_elem_inits next f rest) as [[result tail]|] eqn:Tail;
      last discriminate.
    move => [_ <-]. simpl. by rewrite (IH _ _ _ Tail).
Qed.

Lemma init_globals_functions s f globals later final values :
  interp_global_chain s f globals = Some (later, final, values) ->
  s_funcs later = s_funcs s.
Proof.
  move: s f later final values.
  induction globals as [|global rest IH]; move => s f later final values;
    cbn [interp_global_chain].
  - by move => [<- _ _].
  - destruct (interp_init_expr s f (modglob_init global)) as [[evaluated value]|] eqn:Evaluated;
      last discriminate.
    destruct (interp_init_expr_heap_growth _ _ _ _ _ Evaluated) as [objects ->].
    destruct (close_global_type (inst_defined_types (f_inst f)) (modglob_type global))
      as [descriptor|]; last discriminate.
    destruct (closed_value_typing (upd_s_gc s (s_gc s ++ objects)) value (tg_t descriptor));
      last discriminate.
    cbn [alloc_glob].
    destruct (interp_global_chain _ _ rest) as [[[result frame] tail]|] eqn:Tail;
      last discriminate.
    move => [<- _ _]. exact (IH _ _ _ _ _ Tail).
Qed.

End Host.
