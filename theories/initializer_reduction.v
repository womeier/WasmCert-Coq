(** Core-reduction correspondence for the actual initializer evaluator.
    This administrative fold is a proof device for core reduction contexts;
    source initialization is the existing interp_init_stack, not another runtime. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List Relations Relation_Operators NArith Arith.PeanoNat Lia.
From Wasm Require Import instantiation_func constant_evaluation initializer_progress
  type_checker properties gc_struct_properties gc_declaration_typing
  gc_declaration_typing_properties gc_closed_runtime_properties type_preservation.
Import seq.

Set SsrOldRewriteGoalsOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Definition initializer_admin (instruction : administrative_instruction) : bool :=
  match instruction with
  | AI_basic (BI_const_num _) | AI_basic (BI_const_vec _)
  | AI_basic (BI_ref_null _) | AI_basic (BI_ref_func _)
  | AI_basic (BI_global_get _) | AI_basic BI_ref_i31
  | AI_basic (BI_struct_new _ _) => true
  | AI_basic (BI_binop type op) => const_binop type op
  | AI_ref_null _ | AI_ref _ | AI_ref_extern _ | AI_ref_i31 _ | AI_ref_gc _ | AI_trap => true
  | _ => false
  end.

Definition initializer_admin_step s f instruction values :
    option (store_record * list value) :=
  match instruction with
  | AI_basic instruction => interp_init_step s f instruction values
  | AI_ref_null heap => Some (s, VAL_ref (VAL_ref_null heap) :: values)
  | AI_ref address => Some (s, VAL_ref (VAL_ref_func address) :: values)
  | AI_ref_extern address => Some (s, VAL_ref (VAL_ref_extern address) :: values)
  | AI_ref_i31 bits => Some (s, VAL_ref (VAL_ref_i31 bits) :: values)
  | AI_ref_gc address => Some (s, VAL_ref (VAL_ref_gc address) :: values)
  | _ => None
  end.

Fixpoint initializer_admin_eval s f instructions values :
    option (store_record * list value) :=
  match instructions with
  | nil => Some (s, values)
  | instruction :: rest =>
      match initializer_admin_step s f instruction values with
      | Some (next, values') => initializer_admin_eval next f rest values'
      | None => None
      end
  end.

Lemma initializer_admin_source s f instructions values :
  initializer_admin_eval s f (to_e_list instructions) values =
    interp_init_stack s f instructions values.
Proof.
  move: s values. induction instructions as [|instruction rest IH]; move => s values;
    first reflexivity.
  cbn [to_e_list seq.map initializer_admin_eval initializer_admin_step interp_init_stack].
  destruct (interp_init_step s f instruction values) as [[next produced]|];
    [apply IH|reflexivity].
Qed.

Lemma initializer_admin_literal s f value values :
  initializer_admin_step s f (v_to_e value) values = Some (s, value :: values).
Proof. by destruct value as [number|vector|ref]; [|destruct vector|destruct ref]. Qed.

Lemma initializer_admin_append s f left right values :
  initializer_admin_eval s f (left ++ right) values =
    match initializer_admin_eval s f left values with
    | Some (next, produced) => initializer_admin_eval next f right produced
    | None => None
    end.
Proof.
  move: s values. induction left as [|instruction rest IH]; move => s values;
    first reflexivity.
  cbn [cat initializer_admin_eval].
  destruct (initializer_admin_step s f instruction values) as [[next produced]|];
    [apply IH|reflexivity].
Qed.

Lemma initializer_admin_values s f prefix instructions values :
  initializer_admin_eval s f (v_to_e_list prefix ++ instructions) values =
    initializer_admin_eval s f instructions (rev prefix ++ values).
Proof.
  move: values. induction prefix as [|value prefix IH]; move => values; first reflexivity.
  cbn [v_to_e_list seq.map cat initializer_admin_eval].
  rewrite initializer_admin_literal IH rev_cons -cats1 -catA. reflexivity.
Qed.

Lemma initializer_admin_values_reversed s f prefix instructions values :
  initializer_admin_eval s f (v_to_e_list (rev prefix) ++ instructions) values =
    initializer_admin_eval s f instructions (prefix ++ values).
Proof. by rewrite initializer_admin_values revK. Qed.

Lemma initializer_admin_value_code values : all initializer_admin (v_to_e_list values).
Proof.
  apply/allP => instruction. rewrite /v_to_e_list => /mapP [value _ ->].
  by destruct value as [number|vector|ref]; [|destruct vector|destruct ref].
Qed.

Lemma initializer_source_code C instructions :
  const_exprs C instructions -> all initializer_admin (to_e_list instructions).
Proof.
  induction instructions as [|instruction rest IH]; first reflexivity.
  move/andP => [Head Tail]. cbn [to_e_list seq.map all].
  rewrite (IH Tail) andbT. by destruct instruction.
Qed.

Lemma initializer_new_prefix s f default index consumed later ref stack :
  interp_struct_new s (f_inst f) default index consumed = Some (later, ref) ->
  interp_init_step s f (BI_struct_new default index) (rev consumed ++ stack) =
    Some (later, VAL_ref ref :: stack).
Proof.
  move => Allocated.
  have Runtime : exists id fields, resolve_struct_type s (f_inst f) index = Some (id, fields).
  { unfold interp_struct_new in Allocated.
    destruct (resolve_struct_type s (f_inst f) index) as [[id fields]|]; last discriminate.
    by exists id, fields. }
  destruct Runtime as [id [fields Runtime]].
  have Count := interp_struct_new_arity Runtime Allocated.
  unfold interp_init_step. rewrite Runtime -Count.
  have RevCount : List.length consumed = size (rev consumed).
  { by rewrite size_rev -length_is_size. }
  have Enough : List.length consumed <= List.length (rev consumed ++ stack).
  { by rewrite !length_is_size size_cat size_rev leq_addr. }
  rewrite Enough RevCount take_size_cat; last reflexivity.
  rewrite drop_size_cat; last reflexivity.
  by rewrite revK Allocated.
Qed.

Lemma initializer_reduce_shape hs s f instructions hs' later final result :
  reduce hs s f instructions hs' later final result ->
  all initializer_admin instructions ->
  hs' = hs /\ final = f /\ all initializer_admin result.
Proof.
  move => Reduced.
  induction Reduced; move => Code; subst;
    try solve [repeat rewrite all_cat in Code; simpl in Code;
      rewrite ?andbF ?andFb in Code; discriminate].
  - repeat split => //.
    inversion H; subst; simpl in Code |- *;
      try solve [repeat rewrite all_cat in Code; simpl in Code;
        rewrite ?andbF ?andFb in Code; discriminate].
    all: try exact (initializer_admin_value_code _).
    all: try by rewrite /initializer_admin /=.
  - repeat split => //. exact (initializer_admin_value_code [::VAL_ref ref]).
  - repeat split => //. exact (initializer_admin_value_code [::v]).
  - destruct lh as [prefix tail|depth prefix arity body hole tail].
    + simpl in *. rewrite !all_cat in Code.
      move/andP: Code => [Prefix /andP [Inner Tail]].
      destruct (IHReduced Inner) as [Host [Frame Out]].
      repeat split; try assumption. by rewrite !all_cat Prefix Out Tail.
    + simpl in Code. by rewrite all_cat /= andbF in Code.
  - repeat split => //. exact (initializer_admin_value_code [::VAL_ref ref]).
Qed.

Lemma initializer_reduce_backwards hs s f instructions hs' later final result :
  reduce hs s f instructions hs' later final result ->
  all initializer_admin instructions ->
  forall stack output produced,
    initializer_admin_eval later final result stack = Some (output, produced) ->
    initializer_admin_eval s f instructions stack = Some (output, produced).
Proof.
  move => Reduced.
  induction Reduced; move => Code stack output produced Evaluated; subst;
    try solve [repeat rewrite all_cat in Code; simpl in Code;
      rewrite ?andbF ?andFb in Code; discriminate].
  - inversion H; subst;
      try solve [repeat rewrite all_cat in Code; simpl in Code;
        rewrite ?andbF ?andFb in Code; discriminate];
      cbn [initializer_admin_eval initializer_admin_step interp_init_step interp_const_step]
        in Evaluated |- *; try discriminate; try exact Evaluated.
    cbn [option_map] in Evaluated |- *.
    have Constant : const_binop t op.
    { move: Code. by rewrite /initializer_admin /= andbT. }
    by rewrite Constant H0 H1.
  - cbn [initializer_admin_eval initializer_admin_step interp_init_step interp_const_step]
      in Evaluated |- *.
    by rewrite H.
  - change (initializer_admin_eval s f (v_to_e_list [::VAL_ref ref] ++ nil) stack =
      Some (output, produced)) in Evaluated.
    rewrite initializer_admin_values /= in Evaluated.
    cbn [initializer_admin_eval initializer_admin_step interp_init_step interp_const_step].
    by rewrite H.
  - change (initializer_admin_eval s f (v_to_e_list [::v] ++ nil) stack =
      Some (output, produced)) in Evaluated.
    rewrite initializer_admin_values /= in Evaluated.
    cbn [initializer_admin_eval initializer_admin_step interp_init_step interp_const_step].
    by rewrite H.
  - destruct lh as [prefix tail|depth prefix arity body hole tail].
    + simpl in Code, Evaluated |- *.
      rewrite !all_cat in Code.
      move/andP: Code => [Prefix /andP [Inner Tail]].
      destruct (initializer_reduce_shape Reduced Inner) as [Host [Frame Out]].
      subst f'.
      rewrite initializer_admin_values initializer_admin_append in Evaluated.
      rewrite initializer_admin_values initializer_admin_append.
      destruct (initializer_admin_eval s' f es' (rev prefix ++ stack))
        as [[middle values]|] eqn:Middle; last discriminate.
      rewrite (IHReduced Inner _ _ _ Middle).
      exact Evaluated.
    + simpl in Code. by rewrite all_cat /= andbF in Code.
  - rewrite initializer_admin_values.
    cbn [initializer_admin_eval initializer_admin_step].
    rewrite (initializer_new_prefix stack H).
    change (initializer_admin_eval later f (v_to_e_list [::VAL_ref ref] ++ nil) stack =
      Some (output, produced)) in Evaluated.
    rewrite initializer_admin_values /= in Evaluated.
    exact Evaluated.
Qed.

Lemma initializer_trace_shape x y :
  reduce_trans x y ->
  let '(hs, s, f, instructions) := x in
  let '(hs', later, final, result) := y in
  all initializer_admin instructions ->
  hs' = hs /\ final = f /\ all initializer_admin result.
Proof.
  move => Reduced. induction Reduced.
  - destruct x as [[[hs s] f] instructions], y as [[[hs' later] final] result].
    exact (initializer_reduce_shape H).
  - destruct x as [[[hs s] f] instructions]. by repeat split.
  - destruct x as [[[hs s] f] instructions], y as [[[hs1 s1] f1] middle],
      z as [[[hs2 s2] f2] result].
    move => Code.
    destruct (IHReduced1 Code) as [-> [-> Middle]].
    exact (IHReduced2 Middle).
Qed.

Theorem initializer_trace_backwards x y :
  reduce_trans x y ->
  let '(hs, s, f, instructions) := x in
  let '(hs', later, final, result) := y in
  all initializer_admin instructions ->
  forall stack output produced,
    initializer_admin_eval later final result stack = Some (output, produced) ->
    initializer_admin_eval s f instructions stack = Some (output, produced).
Proof.
  move => Reduced. induction Reduced.
  - destruct x as [[[hs s] f] instructions], y as [[[hs' later] final] result].
    exact (initializer_reduce_backwards H).
  - destruct x as [[[hs s] f] instructions]. by move => _ stack output produced.
  - destruct x as [[[hs s] f] instructions], y as [[[hs1 s1] f1] middle],
      z as [[[hs2 s2] f2] result].
    move => Code stack output produced Evaluated.
    destruct (initializer_trace_shape Reduced1 Code) as [_ [_ Middle]].
    apply (IHReduced1 Code stack output produced).
    exact (IHReduced2 Middle stack output produced Evaluated).
Qed.

Theorem initializer_expression_reduction C hs s f instructions later value :
  const_exprs C instructions ->
  reduce_trans (hs, s, f, to_e_list instructions) (hs, later, f, [::v_to_e value]) ->
  interp_init_expr s f instructions = Some (later, value).
Proof.
  move => Constant Reduced.
  have Final : initializer_admin_eval later f [::v_to_e value] nil = Some (later, [::value]).
  { change (initializer_admin_eval later f (v_to_e_list [::value] ++ nil) nil =
      Some (later, [::value])).
    by rewrite initializer_admin_values /=. }
  have Initial := initializer_trace_backwards Reduced (initializer_source_code Constant) nil
    later [::value] Final.
  rewrite initializer_admin_source in Initial.
  by rewrite /interp_init_expr Initial.
Qed.

Theorem initializer_globals_reduction hs s f globals later final values C :
  global_init_chain hs s f globals later final values ->
  initializer_environment s f C ->
  List.length (inst_globals (f_inst f)) = List.length (tc_globals C) ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  extended_globals_typing C globals ->
  interp_global_chain s f globals = Some (later, final, values) /\
  store_extension s later /\
  initializer_environment later final
    (const_context_add_globals C (List.map modglob_type globals)) /\
  List.length (inst_globals (f_inst final)) =
    List.length (tc_globals (const_context_add_globals C (List.map modglob_type globals))) /\
  inst_defined_types (f_inst final) = inst_defined_types (f_inst f) /\
  List.Forall2 (fun global value => value_typing later (inst_defined_types (f_inst f))
    value (tg_t (modglob_type global))) globals values /\
  List.Forall (fun object => gcinst_typing later object = true) (s_gc later).
Proof.
  move => Chain. move: C.
  induction Chain as [s f|s f global globals evaluated value descriptor next address later final values
    Reduced Closed Allocated Chain IH]; move => C Environment Count Heap Typed.
  - split; first reflexivity. split; first exact (store_extension_same _).
    have Context : const_context_add_globals C nil = C.
    { by destruct C; unfold const_context_add_globals; simpl; rewrite cats0. }
    rewrite Context. split; first exact Environment. split; first exact Count.
    split; first reflexivity. split; [constructor|exact Heap].
  - destruct Typed as [[Constant Typed] Tail].
    have Actual := initializer_expression_reduction Constant Reduced.
    destruct (initializer_expression_complete Environment Constant Typed)
      as [computed [result [Computed [Growth [EvalEnv [Value EvalHeap]]]]]].
    rewrite Actual in Computed. injection Computed as <- <-.
    unfold alloc_glob in Allocated. injection Allocated as Next Address.
    subst next address.
    have NextExtension := initializer_add_global_extension evaluated descriptor value.
    have NextEnv := initializer_environment_add_global descriptor EvalEnv Count Value.
    have NextHeap := gcinsts_extension NextExtension (EvalHeap Heap).
    have NextCount : List.length (inst_globals (f_inst (const_frame_add_global f
      (N.of_nat (List.length (s_globals evaluated))) (modglob_type global)))) =
      List.length (tc_globals (const_context_add_global C (modglob_type global))).
    { by rewrite /= !List.length_app Count. }
    destruct (IH _ NextEnv NextCount NextHeap Tail)
      as [Computed [Extension [FinalEnv [FinalCount [Names [Values HeapTyped]]]]]].
    have Accepted : closed_value_typing evaluated value (tg_t descriptor).
    { destruct (close_global_type_agreement _ _ _ Closed) as [_ CloseValue].
      unfold value_typing in Value. by rewrite CloseValue in Value. }
    split.
    + cbn [interp_global_chain]. rewrite Actual Closed Accepted.
      cbn [alloc_glob]. by rewrite Computed.
    + have EvalExtension := init_heap_growth_extension _ _ Growth.
      split.
      * eapply store_extension_trans; first exact EvalExtension.
        by eapply store_extension_trans; eauto.
      * rewrite const_context_add_globals_cons in FinalEnv, FinalCount.
        split; first exact FinalEnv. split; first exact FinalCount.
        split; first exact Names. split; last exact HeapTyped.
        constructor; last exact Values.
        eapply value_typing_extension; last exact Value.
        by eapply store_extension_trans; eauto.
Qed.

Theorem initializer_element_expressions_reduction hs f s expressions later refs C reference :
  element_exprs_init hs f s expressions later refs ->
  initializer_environment s f C ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  List.Forall (fun instructions =>
    const_exprs C instructions /\ initializer_typing C instructions (T_ref reference)) expressions ->
  interp_elem_exprs s f expressions = Some (later, refs) /\
  init_heap_growth s later /\
  initializer_environment later f C /\
  List.Forall (fun ref => value_typing later (inst_defined_types (f_inst f))
    (VAL_ref ref) (T_ref reference)) refs /\
  List.Forall (fun object => gcinst_typing later object = true) (s_gc later).
Proof.
  move => Chain.
  induction Chain as [s|s expression rest next ref later refs Reduced Chain IH];
    move => Environment Heap Typed.
  - split; first reflexivity. split; first exact (init_heap_growth_refl _).
    split; first exact Environment. split; [constructor|exact Heap].
  - inversion Typed as [|? ? [Constant Initializer] Tail]; subst.
    have Actual := initializer_expression_reduction Constant Reduced.
    destruct (initializer_expression_complete Environment Constant Initializer)
      as [computed [result [Computed [Growth [NextEnv [Value NextHeap]]]]]].
    rewrite Actual in Computed. injection Computed as <- <-.
    destruct (IH NextEnv (NextHeap Heap) Tail)
      as [Computed [TailGrowth [FinalEnv [Accepted HeapTyped]]]].
    split.
    + cbn [interp_elem_exprs]. by rewrite /interp_init_ref Actual Computed.
    + split; first by eapply init_heap_growth_trans; eauto.
      split; first exact FinalEnv. split; last exact HeapTyped.
      constructor; last exact Accepted.
      eapply value_typing_extension; last exact Value.
      by apply init_heap_growth_extension.
Qed.

Theorem initializer_elements_reduction hs f s elements later values C :
  elements_init_chain hs f s elements later values ->
  initializer_environment s f C ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  List.Forall (fun element =>
    List.Forall (fun instructions => const_exprs C instructions /\
      initializer_typing C instructions (T_ref (modelem_type element))) (modelem_init element))
    elements ->
  get_elem_inits s f elements = Some (later, values) /\
  init_heap_growth s later /\
  initializer_environment later f C /\
  List.Forall2 (fun element refs => List.Forall (fun ref =>
    value_typing later (inst_defined_types (f_inst f))
      (VAL_ref ref) (T_ref (modelem_type element))) refs) elements values /\
  List.Forall (fun object => gcinst_typing later object = true) (s_gc later).
Proof.
  move => Chain.
  induction Chain as [s|s element rest next refs later values Expressions Chain IH];
    move => Environment Heap Typed.
  - split; first reflexivity. split; first exact (init_heap_growth_refl _).
    split; first exact Environment. split; [constructor|exact Heap].
  - inversion Typed as [|? ? Initializers Tail]; subst.
    destruct (initializer_element_expressions_reduction Expressions Environment Heap Initializers)
      as [Evaluated [Growth [NextEnv [Accepted NextHeap]]]].
    destruct (IH NextEnv NextHeap Tail)
      as [Computed [TailGrowth [FinalEnv [TailTyped HeapTyped]]]].
    split; first by cbn [get_elem_inits]; rewrite Evaluated Computed.
    split; first by eapply init_heap_growth_trans; eauto.
    split; first exact FinalEnv. split; last exact HeapTyped.
    constructor; last exact TailTyped.
    eapply List.Forall_impl; last exact Accepted.
    move => ref Value. eapply value_typing_extension; last exact Value.
    by apply init_heap_growth_extension.
Qed.

Lemma initializer_global_reduction_length hs s f globals later final values :
  global_init_chain hs s f globals later final values ->
  List.length values = List.length globals.
Proof. move => Chain. induction Chain; simpl; congruence. Qed.

Lemma initializer_elements_reduction_length hs f s elements later values :
  elements_init_chain hs f s elements later values ->
  List.length values = List.length elements.
Proof. move => Chain. induction Chain; simpl; congruence. Qed.

End Host.
