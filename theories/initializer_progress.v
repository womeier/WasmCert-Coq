(** Termination and typed results of the main, store-threading initializer.
    The producer preview need not be a fully typed module store: its function
    addresses and canonical declarations are checked independently. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List NArith Lia Arith.Compare_dec Arith.PeanoNat.
From Wasm Require Import instantiation_func constant_evaluation type_checker
  type_checker_reflects_typing type_preservation gc_type_context
  gc_type_context_properties gc_declaration_typing gc_declaration_typing_properties
  gc_struct_properties gc_closed_runtime_properties closed_operand_properties.

Set SsrOldRewriteGoalsOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Definition initializer_value_environment s f (C : t_context) : Prop :=
  (forall i, (N.to_nat i < List.length (tc_funcs C))%coq_nat ->
    exists address, lookup_N (inst_funcs (f_inst f)) i = Some address /\
      value_typing s (inst_defined_types (f_inst f))
        (VAL_ref (VAL_ref_func address)) (T_ref T_funcref)) /\
  (forall i descriptor, lookup_N (tc_globals C) i = Some descriptor ->
    exists value, sglob_val s (f_inst f) i = Some value /\
      value_typing s (inst_defined_types (f_inst f)) value (tg_t descriptor)) /\
  canonical_registry_valid (s_types s) /\
  List.length (tc_types C) = List.length (inst_defined_types (f_inst f)) /\
  List.Forall (fun id => exists declaration,
    expand_defined_type (s_types s) id = Some declaration) (inst_defined_types (f_inst f)).

Definition initializer_environment s f (C : t_context) : Prop :=
  initializer_value_environment s f C /\
  tc_types C = inst_types (f_inst f) /\
  source_type_identitiesb (s_types s) (inst_defined_types (f_inst f))
    (inst_types (f_inst f)) (inst_defined_types (f_inst f)).

Definition nonallocating_instruction instruction : bool :=
  match instruction with BI_struct_new _ _ => false | _ => true end.

Lemma initializer_registered_null s inst types heap :
  List.length types = List.length (inst_defined_types inst) ->
  List.Forall (fun id => exists declaration,
    expand_defined_type (s_types s) id = Some declaration) (inst_defined_types inst) ->
  source_heap_scopedb types heap ->
  exists ref, lower_source_null s inst heap = Some ref.
Proof.
  move => Length Registered Scoped.
  destruct heap; try by eexists.
  unfold source_heap_scopedb in Scoped.
  destruct (lookup_N types t) as [source|] eqn:Source; last discriminate.
  have Bound := nth_error_Some_length Source.
  rewrite Length in Bound.
  destruct (lookup_N (inst_defined_types inst) t) as [id|] eqn:Name.
  2: { unfold lookup_N in Name. apply List.nth_error_None in Name. lia. }
  have Member := List.nth_error_In _ _ Name.
  apply List.Forall_forall with (x := id) in Registered; last exact Member.
  destruct Registered as [declaration Expanded].
  have NBound : (t < N.of_nat (List.length (inst_defined_types inst)))%N by lia.
  unfold lower_source_null, close_heap_type.
  rewrite (close_type_index_prior _ _ _ _ NBound Name). simpl.
  unfold lower_closed_null, defined_heap_kind. rewrite Expanded.
  destruct (subtype_composite declaration); by eexists.
Qed.

Lemma initializer_value_environment_reverse s f C :
  initializer_value_environment s f C ->
  initializer_value_environment s f (context_reverse C).
Proof.
  move => [Functions [Globals [Registry [Scope Registered]]]].
  split.
  - move => index Bound. apply Functions.
    by rewrite /= List.length_map in Bound.
  - repeat split => //.
    by rewrite /= List.length_map.
Qed.

Lemma initializer_environment_growth s later f C :
  initializer_environment s f C ->
  init_heap_growth s later ->
  initializer_environment later f C.
Proof.
  move => [[Functions [Globals [Registry [Scope Registered]]]] [Types Identities]] Growth.
  have Extension := init_heap_growth_extension s later Growth.
  destruct Growth as [objects ->].
  split; last by split.
  split.
  - move => index Bound. destruct (Functions _ Bound) as [address [Lookup Typed]].
    exists address. split; first exact Lookup.
    by eapply value_typing_extension; eauto.
  - split.
    + move => index descriptor Lookup.
      destruct (Globals _ _ Lookup) as [value [Get Typed]].
      exists value. split; first exact Get.
      by eapply value_typing_extension; eauto.
    + split; first exact Registry. by split.
Qed.

Lemma init_number_inversion s names value type :
  value_typing s names value (T_num type) ->
  exists number, value = VAL_num number /\ typeof_num number = type.
Proof.
  destruct value as [number|vector|ref].
  - exists number; split => //. by destruct number, type.
  - by destruct vector, type.
  - unfold value_typing, closed_value_typing, typeof_closed_value.
    destruct (typeof_closed_ref s ref); simpl; by rewrite ?andbF.
Qed.

Lemma init_binop_total type op left right :
  const_binop type op ->
  binop_typecheck left right type op ->
  exists value, app_binop op left right = Some value /\ typeof_num value = type.
Proof.
  destruct type, op as [op|op]; destruct op => //;
    destruct left, right => //=; eauto.
Qed.

Lemma initializer_pure_step_complete s f C instruction types values checked :
  initializer_value_environment s f C ->
  const_expr C instruction ->
  nonallocating_instruction instruction ->
  List.Forall2 (fun value type =>
    value_typing s (inst_defined_types (f_inst f)) value type) values types ->
  check_single C (Some (Build_checker_type types false)) instruction = Some checked ->
  exists output_types produced,
    checked = Build_checker_type output_types false /\
    interp_const_step s f instruction values = Some produced /\
    List.Forall2 (fun value type =>
      value_typing s (inst_defined_types (f_inst f)) value type) produced output_types.
Proof.
  move => [Functions [Globals [Registry [Scope Registered]]]] Constant Pure Typed Checked.
  destruct instruction; cbn [const_expr nonallocating_instruction] in Constant, Pure => //.
  - cbn [check_single type_update consume produce] in Checked.
    injection Checked as <-. do 2 eexists; split; first reflexivity.
    split; first reflexivity. constructor => //. apply value_num_principal_typing.
  - cbn [check_single] in Checked.
    destruct (binop_type_agree n b) eqn:Agree; last discriminate.
    unfold type_update in Checked.
    destruct types as [|right_type types]; first discriminate.
    cbn [consume CT_type CT_unr] in Checked.
    destruct (right_type <t: T_num n) eqn:Right; last discriminate.
    destruct types as [|left_type types]; first discriminate.
    cbn [consume CT_type CT_unr] in Checked.
    destruct (left_type <t: T_num n) eqn:Left; last discriminate.
    cbn [produce] in Checked. injection Checked as <-.
    inversion Typed as [|right ? ? ? RightTyped Tail]; subst.
    inversion Tail as [|left ? ? ? LeftTyped Rest]; subst.
    destruct (init_number_inversion (value_typing_trans RightTyped Right))
      as [right_number [-> RightType]].
    destruct (init_number_inversion (value_typing_trans LeftTyped Left))
      as [left_number [-> LeftType]].
    have Compatible : binop_typecheck left_number right_number n b.
    { by rewrite /binop_typecheck LeftType RightType Agree !eq_refl. }
    destruct (init_binop_total Constant Compatible) as [result [Computed ResultType]].
    do 2 eexists; split; first reflexivity.
    split; first by rewrite /interp_const_step Constant Compatible Computed.
    constructor => //. rewrite -ResultType. apply value_num_principal_typing.
  - cbn [check_single type_update consume produce] in Checked.
    injection Checked as <-. do 2 eexists; split; first reflexivity.
    split; first reflexivity. by constructor.
  - cbn [check_single] in Checked.
    destruct (source_heap_scopedb (tc_types C) h) eqn:Scoped; last discriminate.
    cbn [type_update consume produce] in Checked. injection Checked as <-.
    destruct (initializer_registered_null Scope Registered Scoped) as [ref Lower].
    do 2 eexists; split; first reflexivity.
    split; first by rewrite /interp_const_step Lower.
    constructor => //. by apply lower_source_null_typed.
  - cbn [check_single] in Checked.
    destruct (lookup_N (tc_funcs C) f0) as [type|] eqn:Lookup; last discriminate.
    destruct (f0 \in tc_refs C); last discriminate.
    cbn [type_update consume produce] in Checked. injection Checked as <-.
    have Bound := nth_error_Some_length Lookup.
    destruct (Functions _ Bound) as [address [Address Value]].
    do 2 eexists; split; first reflexivity.
    split; first by rewrite /interp_const_step Address.
    by constructor.
  - cbn [check_single] in Checked.
    destruct (lookup_N (tc_globals C) g) as [descriptor|] eqn:Lookup; last discriminate.
    cbn [type_update consume produce] in Checked. injection Checked as <-.
    destruct (Globals _ _ Lookup) as [value [Get Value]].
    do 2 eexists; split; first reflexivity.
    split; first by rewrite /interp_const_step Get.
    by constructor.
  - cbn [check_single] in Checked. unfold type_update in Checked.
    destruct types as [|type types]; first discriminate.
    cbn [consume CT_type CT_unr] in Checked.
    destruct (type <t: T_num T_i32) eqn:Subtype; last discriminate.
    cbn [produce] in Checked. injection Checked as <-.
    inversion Typed as [|value ? ? ? Value Rest]; subst.
    destruct (init_number_inversion (value_typing_trans Value Subtype))
      as [number [-> NumberType]].
    destruct number => //.
    do 2 eexists; split; first reflexivity.
    split; first reflexivity. by constructor.
Qed.

Lemma const_expr_context_reverse C instruction :
  const_expr (context_reverse C) instruction = const_expr C instruction.
Proof. by destruct instruction. Qed.

Lemma interp_init_step_nonallocating s f instruction values :
  nonallocating_instruction instruction ->
  interp_init_step s f instruction values =
    option_map (fun produced => (s, produced)) (interp_const_step s f instruction values).
Proof. by destruct instruction. Qed.

Theorem initializer_step_complete s f C instruction types values checked :
  initializer_environment s f C ->
  const_expr C instruction ->
  List.Forall2 (fun value type =>
    value_typing s (inst_defined_types (f_inst f)) value type) values types ->
  check_single (context_reverse C) (Some (Build_checker_type types false))
    instruction = Some checked ->
  exists later produced output_types,
    checked = Build_checker_type output_types false /\
    interp_init_step s f instruction values = Some (later, produced) /\
    init_heap_growth s later /\
    initializer_environment later f C /\
    List.Forall2 (fun value type =>
      value_typing later (inst_defined_types (f_inst f)) value type) produced output_types /\
    (List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
     List.Forall (fun object => gcinst_typing later object = true) (s_gc later)).
Proof.
  move => Environment Constant Typed Checked.
  have CompletePure : nonallocating_instruction instruction ->
      exists output_types produced,
        checked = Build_checker_type output_types false /\
        interp_const_step s f instruction values = Some produced /\
        List.Forall2 (fun value type =>
          value_typing s (inst_defined_types (f_inst f)) value type) produced output_types.
  { move => Pure. eapply initializer_pure_step_complete with (C := context_reverse C); eauto.
    - apply initializer_value_environment_reverse. exact (proj1 Environment).
  }
  destruct (nonallocating_instruction instruction) eqn:Pure.
  { destruct (CompletePure ltac:(reflexivity))
      as [output_types [produced [Result [Computed Accepted]]]].
    exists s, produced, output_types. split; first exact Result.
    split; first by rewrite (interp_init_step_nonallocating s f values Pure) Computed.
    split; first exact (init_heap_growth_refl s).
    split; first exact Environment. by split. }
  destruct instruction; simpl in Pure; try discriminate.
  have InitialEnvironment := Environment.
  destruct Environment as [[Functions [Globals [Registry [Scope Registered]]]] [Types Identities]].
  destruct (init_struct_checker_step_complete s f C b t types values checked
    Registry Types Identities Typed Checked)
    as [later [produced [output_types [Result [Computed [Extension [Accepted Heap]]]]]]].
  have Growth := interp_init_step_heap_growth s f _ _ _ _ Computed.
  exists later, produced, output_types.
  split; first exact Result. split; first exact Computed.
  split; first exact Growth. split; last by split.
  eapply initializer_environment_growth; last exact Growth.
  exact InitialEnvironment.
Qed.

Theorem initializer_stack_complete s f C instructions types values checked :
  initializer_environment s f C ->
  const_exprs C instructions ->
  List.Forall2 (fun value type =>
    value_typing s (inst_defined_types (f_inst f)) value type) values types ->
  check (context_reverse C) instructions (Some (Build_checker_type types false)) = Some checked ->
  exists later produced output_types,
    checked = Build_checker_type output_types false /\
    interp_init_stack s f instructions values = Some (later, produced) /\
    init_heap_growth s later /\
    initializer_environment later f C /\
    List.Forall2 (fun value type =>
      value_typing later (inst_defined_types (f_inst f)) value type) produced output_types /\
    (List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
     List.Forall (fun object => gcinst_typing later object = true) (s_gc later)).
Proof.
  move: s types values checked.
  induction instructions as [|instruction rest IH];
    move => s types values checked Environment Constant Typed Checked.
  - injection Checked as <-. exists s, values, types.
    split; first reflexivity. split; first reflexivity.
    split; first exact (init_heap_growth_refl s).
    split; first exact Environment. by split.
  - move/andP: Constant => [Head Tail].
    change (check (context_reverse C) rest
      (check_single (context_reverse C) (Some (Build_checker_type types false)) instruction) =
      Some checked) in Checked.
    destruct (check_single (context_reverse C) (Some (Build_checker_type types false)) instruction)
      as [next|] eqn:Step.
    2: by rewrite check_None in Checked.
    destruct (initializer_step_complete Environment Head Typed Step)
      as [next_store [next_values [next_types [-> [Evaluated [Growth [NextEnv [NextTyped StepHeap]]]]]]]].
    destruct (IH _ _ _ _ NextEnv Tail NextTyped Checked)
      as [later [produced [output_types [Result [Computed [TailGrowth [FinalEnv [Accepted TailHeap]]]]]]]].
    exists later, produced, output_types. split; first exact Result.
    split; first by rewrite /interp_init_stack Evaluated.
    split; first by eapply init_heap_growth_trans; eauto.
    split; first exact FinalEnv. split; first exact Accepted.
    move => Heap. by apply TailHeap, StepHeap.
Qed.

Theorem initializer_expression_complete s f C instructions expected :
  initializer_environment s f C ->
  const_exprs C instructions ->
  initializer_typing C instructions expected ->
  exists later value,
    interp_init_expr s f instructions = Some (later, value) /\
    init_heap_growth s later /\
    initializer_environment later f C /\
    value_typing later (inst_defined_types (f_inst f)) value expected /\
    (List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
     List.Forall (fun object => gcinst_typing later object = true) (s_gc later)).
Proof.
  move => Environment Constant [actual [Typed Matching]].
  have Checked : b_e_type_checker C instructions (Tf nil [::actual]).
  { by apply/b_e_type_checker_reflects_typing. }
  unfold b_e_type_checker, b_e_type_checker_aux in Checked.
  change (is_true (match check (context_reverse C) instructions (Some <<nil, false>>) with
    | Some result => c_types_agree result [::actual] | None => false end)) in Checked.
  destruct (check (context_reverse C) instructions (Some <<nil, false>>))
    as [result|] eqn:Run; last discriminate.
  destruct (initializer_stack_complete Environment Constant ltac:(constructor) Run)
    as [later [produced [output_types [Result [Computed [Growth [FinalEnv [Accepted Heap]]]]]]]].
  subst result.
  unfold c_types_agree, values_subtyping in Checked. simpl in Checked.
  destruct output_types as [|type [|extra rest]]; simpl in Checked;
    rewrite ?andbF ?andbT in Checked; try discriminate.
  have Size := List.Forall2_length Accepted.
  destruct produced as [|value [|extra rest]]; simpl in Size; try discriminate.
  inversion Accepted; subst.
  exists later, value. split.
  - by rewrite /interp_init_expr Computed.
  - split; first exact Growth. split; first exact FinalEnv.
    split; last exact Heap.
    eapply field_operand_acceptance; first exact Matching.
    by eapply value_typing_trans; eauto.
Qed.

Lemma interp_init_stack_nonallocating s f instructions values :
  all nonallocating_instruction instructions ->
  interp_init_stack s f instructions values =
    option_map (fun produced => (s, produced)) (interp_const_stack s f instructions values).
Proof.
  move: values.
  induction instructions as [|instruction rest IH]; move => values Pure; first reflexivity.
  move/andP: Pure => [Head Tail].
  cbn [interp_init_stack interp_const_stack].
  rewrite (interp_init_step_nonallocating s f values Head).
  destruct (interp_const_step s f instruction values) as [produced|]; last reflexivity.
  by rewrite /= IH.
Qed.

Lemma pure_get_const_stack s f instructions :
  interp_get_const s f instructions =
    match interp_const_stack s f instructions nil with
    | Some [::value] => Some value
    | _ => None
    end.
Proof.
  destruct instructions as [|instruction [|next rest]] => //.
  all: destruct instruction => //=.
  - by destruct (lower_source_null s (f_inst f) h).
  - by destruct (lookup_N (inst_funcs (f_inst f)) f0).
  - by destruct (sglob_val s (f_inst f) g).
Qed.

Lemma interp_init_expr_nonallocating s f instructions :
  all nonallocating_instruction instructions ->
  interp_init_expr s f instructions =
    option_map (fun value => (s, value)) (interp_get_const s f instructions).
Proof.
  move => Pure.
  rewrite /interp_init_expr (interp_init_stack_nonallocating s f nil Pure)
    pure_get_const_stack.
  destruct (interp_const_stack s f instructions nil) as [[|value [|extra rest]]|];
    reflexivity.
Qed.

Theorem initializer_nonallocating_corollary s f C instructions expected :
  initializer_environment s f C ->
  const_exprs C instructions ->
  initializer_typing C instructions expected ->
  all nonallocating_instruction instructions ->
  exists value, interp_get_const s f instructions = Some value /\
    value_typing s (inst_defined_types (f_inst f)) value expected.
Proof.
  move => Environment Constant Typed Pure.
  destruct (initializer_expression_complete Environment Constant Typed)
    as [later [value [Computed [Growth [FinalEnv [Accepted Heap]]]]]].
  unfold interp_init_expr in Computed.
  rewrite (interp_init_stack_nonallocating s f nil Pure) in Computed.
  destruct (interp_const_stack s f instructions nil) as [produced|] eqn:Evaluated;
    last discriminate.
  destruct produced as [|result [|extra rest]]; try discriminate.
  injection Computed as <- <-.
  exists result. split; last exact Accepted.
  by rewrite pure_get_const_stack Evaluated.
Qed.

Lemma initializer_add_global_extension s descriptor value :
  store_extension s (add_glob s (gen_global_instance descriptor value)).
Proof.
  have Globals : component_extension global_extension (s_globals s)
      (s_globals s ++ [::gen_global_instance descriptor value]).
  { unfold component_extension.
    rewrite !length_is_size size_cat leq_addr /= take_size_cat;
      [apply all2_global_extension_same|reflexivity]. }
  have SameGlobals : component_extension global_extension (s_globals s) (s_globals s).
  { apply component_extension_same_refl. exact global_extension_refl. }
  have Same := store_extension_same s.
  unfold store_extension in Same |- *. simpl.
  rewrite SameGlobals in Same.
  by rewrite /add_glob /= Globals.
Qed.

Lemma initializer_old_global s f source descriptor value index old :
  sglob_val s (f_inst f) index = Some old ->
  sglob_val (add_glob s (gen_global_instance descriptor value))
    (f_inst (const_frame_add_global f (N.of_nat (List.length (s_globals s))) source)) index = Some old.
Proof.
  unfold sglob_val, sglob, sglob_ind, lookup_N.
  cbn [const_frame_add_global add_glob].
  destruct (List.nth_error (inst_globals (f_inst f)) (N.to_nat index))
    as [address|] eqn:Address; last discriminate.
  rewrite List.nth_error_app1; last by apply List.nth_error_Some; rewrite Address.
  rewrite Address.
  destruct (List.nth_error (s_globals s) (N.to_nat address)) as [global|] eqn:Global;
    last discriminate.
  rewrite List.nth_error_app1; first by rewrite Global.
  by apply List.nth_error_Some; rewrite Global.
Qed.

Lemma initializer_environment_add_global s f C source descriptor value :
  initializer_environment s f C ->
  List.length (inst_globals (f_inst f)) = List.length (tc_globals C) ->
  value_typing s (inst_defined_types (f_inst f)) value (tg_t source) ->
  initializer_environment (add_glob s (gen_global_instance descriptor value))
    (const_frame_add_global f (N.of_nat (List.length (s_globals s))) source)
    (const_context_add_global C source).
Proof.
  move => [[Functions [Globals [Registry [Scope Registered]]]] [Types Identities]] Count Value.
  have Extension := initializer_add_global_extension s descriptor value.
  split; last by split.
  split.
  - move => index Bound. destruct (Functions _ Bound) as [address [Lookup Typed]].
    exists address. split; first exact Lookup.
    by eapply value_typing_extension; eauto.
  - split.
    + move => index expected Lookup.
      cbn [const_context_add_global tc_globals] in Lookup.
      destruct (lt_dec (N.to_nat index) (List.length (tc_globals C))) as [Old|New].
      * unfold lookup_N in Lookup. rewrite List.nth_error_app1 in Lookup; last exact Old.
        destruct (Globals _ _ Lookup) as [old [Get Typed]].
        exists old. split; first by apply initializer_old_global.
        by eapply value_typing_extension; eauto.
      * unfold lookup_N in Lookup. rewrite List.nth_error_app2 in Lookup; last lia.
        destruct (N.to_nat index - List.length (tc_globals C))%coq_nat as [|extra] eqn:Last.
        2: { destruct extra; discriminate. }
        simpl in Lookup. injection Lookup as <-.
        exists value. split.
        -- unfold sglob_val, sglob, sglob_ind, lookup_N.
           cbn [const_frame_add_global add_glob].
           rewrite List.nth_error_app2; last lia.
           have Offset : (N.to_nat index - List.length (inst_globals (f_inst f)))%coq_nat = 0%nat.
           { lia. }
           rewrite Offset /= Nnat.Nat2N.id List.nth_error_app2; last lia.
           by rewrite Nat.sub_diag.
        -- by eapply value_typing_extension; eauto.
    + split; first exact Registry. by split.
Qed.

Lemma const_context_add_globals_cons C source sources :
  const_context_add_globals (const_context_add_global C source) sources =
    const_context_add_globals C (source :: sources).
Proof.
  unfold const_context_add_globals, const_context_add_global.
  simpl. f_equal. by rewrite -catA.
Qed.

Theorem initializer_globals_complete s f C globals descriptors :
  initializer_environment s f C ->
  List.length (inst_globals (f_inst f)) = List.length (tc_globals C) ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  extended_globals_typing C globals ->
  those (List.map (fun global =>
    close_global_type (inst_defined_types (f_inst f)) (modglob_type global)) globals) =
    Some descriptors ->
  exists later final values,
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
  move: s f C descriptors.
  induction globals as [|global rest IH];
    move => s f C descriptors Environment Count Heap Typed Closed.
  - exists s, f, nil. split; first reflexivity.
    split; first exact (store_extension_same _).
    have Context : const_context_add_globals C nil = C.
    { by destruct C; unfold const_context_add_globals; simpl; rewrite cats0. }
    rewrite Context.
    split; first exact Environment.
    split; first exact Count.
    split; first reflexivity. split; [constructor|exact Heap].
  - destruct Typed as [[Constant Typed] Tail].
    rewrite -those_those0 /= in Closed.
    destruct (close_global_type (inst_defined_types (f_inst f)) (modglob_type global))
      as [descriptor|] eqn:Descriptor; last discriminate.
    destruct (those0 (List.map (fun global =>
      close_global_type (inst_defined_types (f_inst f)) (modglob_type global)) rest))
      as [closed_rest|] eqn:RestClosed; last discriminate.
    injection Closed as <-.
    destruct (initializer_expression_complete Environment Constant Typed)
      as [evaluated [value [Evaluated [Growth [EvalEnv [Value EvalHeap]]]]]].
    have EvalCount : List.length (inst_globals (f_inst f)) = List.length (tc_globals C) := Count.
    have Accepted : closed_value_typing evaluated value (tg_t descriptor).
    { destruct (close_global_type_agreement _ _ _ Descriptor) as [_ CloseValue].
      unfold value_typing in Value. by rewrite CloseValue in Value. }
    pose next := add_glob evaluated (gen_global_instance descriptor value).
    pose frame := const_frame_add_global f
      (N.of_nat (List.length (s_globals evaluated))) (modglob_type global).
    have NextEnv : initializer_environment next frame
      (const_context_add_global C (modglob_type global)).
    { by eapply initializer_environment_add_global; eauto. }
    have NextExtension : store_extension evaluated next.
    { exact (initializer_add_global_extension _ _ _). }
    have NextHeap : List.Forall (fun object => gcinst_typing next object = true) (s_gc next).
    { exact (gcinsts_extension NextExtension (EvalHeap Heap)). }
    have NextCount : List.length (inst_globals (f_inst frame)) =
      List.length (tc_globals (const_context_add_global C (modglob_type global))).
    { by rewrite /frame /= !List.length_app Count. }
    have RestClosure : those (List.map (fun global =>
        close_global_type (inst_defined_types (f_inst frame)) (modglob_type global)) rest) =
        Some closed_rest.
    { by rewrite /frame /= -those_those0. }
    destruct (IH _ _ _ _ NextEnv NextCount NextHeap Tail RestClosure)
      as [later [final [values [Computed [Extension [FinalEnv [FinalCount [Names [Values HeapTyped]]]]]]]]].
    exists later, final, (value :: values). split.
    + cbn [interp_global_chain]. rewrite Evaluated Descriptor Accepted.
      change (match interp_global_chain next frame rest with
        | Some (s2, f2, values) => Some (s2, f2, value :: values)
        | None => None end = Some (later, final, value :: values)).
      by rewrite Computed.
    + have EvalExtension := init_heap_growth_extension _ _ Growth.
      have TotalExtension : store_extension s later.
      { eapply store_extension_trans; first exact EvalExtension.
        by eapply store_extension_trans; eauto. }
      split; first exact TotalExtension.
      rewrite const_context_add_globals_cons in FinalEnv, FinalCount.
      split; first exact FinalEnv. split; first exact FinalCount.
      split; first exact Names. split; last exact HeapTyped.
      constructor; last exact Values.
      eapply value_typing_extension; last exact Value.
      by eapply store_extension_trans; eauto.
Qed.

Lemma initializer_reference_shape s names value reference :
  value_typing s names value (T_ref reference) ->
  exists ref, value = VAL_ref ref.
Proof.
  destruct value as [number|vector|ref]; last by exists ref.
  all: unfold value_typing; simpl;
    destruct (close_heap_type names 0 (ref_heap reference)); simpl; try discriminate;
    unfold closed_value_typing; simpl; rewrite ?andbF; discriminate.
Qed.

Theorem initializer_element_expressions_complete s f C expressions reference :
  initializer_environment s f C ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  List.Forall (fun instructions =>
    const_exprs C instructions /\ initializer_typing C instructions (T_ref reference)) expressions ->
  exists later refs,
    interp_elem_exprs s f expressions = Some (later, refs) /\
    init_heap_growth s later /\
    initializer_environment later f C /\
    List.Forall (fun ref =>
      value_typing later (inst_defined_types (f_inst f)) (VAL_ref ref) (T_ref reference)) refs /\
    List.Forall (fun object => gcinst_typing later object = true) (s_gc later).
Proof.
  move: s.
  induction expressions as [|expression rest IH]; move => s Environment Heap Typed.
  - exists s, nil. split; first reflexivity.
    split; first exact (init_heap_growth_refl _).
    split; first exact Environment. split; [constructor|exact Heap].
  - inversion Typed as [|? ? [Constant Initializer] Tail]; subst.
    destruct (initializer_expression_complete Environment Constant Initializer)
      as [next [value [Evaluated [Growth [NextEnv [Value NextHeap]]]]]].
    destruct (initializer_reference_shape Value) as [ref ->].
    have Reference : interp_init_ref s f expression = Some (next, ref).
    { by rewrite /interp_init_ref Evaluated. }
    destruct (IH _ NextEnv (NextHeap Heap) Tail)
      as [later [refs [Computed [TailGrowth [FinalEnv [Accepted HeapTyped]]]]]].
    exists later, (ref :: refs). split.
    + cbn [interp_elem_exprs]. by rewrite Reference Computed.
    + split; first by eapply init_heap_growth_trans; eauto.
      split; first exact FinalEnv. split; last exact HeapTyped.
      constructor; last exact Accepted.
      eapply value_typing_extension; last exact Value.
      by apply init_heap_growth_extension.
Qed.

Theorem initializer_elements_complete s f C elements :
  initializer_environment s f C ->
  List.Forall (fun object => gcinst_typing s object = true) (s_gc s) ->
  List.Forall (fun element =>
    List.Forall (fun instructions => const_exprs C instructions /\
      initializer_typing C instructions (T_ref (modelem_type element))) (modelem_init element))
    elements ->
  exists later values,
    get_elem_inits s f elements = Some (later, values) /\
    init_heap_growth s later /\
    initializer_environment later f C /\
    List.Forall2 (fun element refs => List.Forall (fun ref =>
      value_typing later (inst_defined_types (f_inst f))
        (VAL_ref ref) (T_ref (modelem_type element))) refs) elements values /\
    List.Forall (fun object => gcinst_typing later object = true) (s_gc later).
Proof.
  move: s.
  induction elements as [|element rest IH]; move => s Environment Heap Typed.
  - exists s, nil. split; first reflexivity.
    split; first exact (init_heap_growth_refl _).
    split; first exact Environment. split; [constructor|exact Heap].
  - inversion Typed as [|? ? Initializers Tail]; subst.
    destruct (initializer_element_expressions_complete Environment Heap Initializers)
      as [next [refs [Evaluated [Growth [NextEnv [Accepted NextHeap]]]]]].
    destruct (IH _ NextEnv NextHeap Tail)
      as [later [values [Computed [TailGrowth [FinalEnv [TailTyped HeapTyped]]]]]].
    exists later, (refs :: values). split.
    + cbn [get_elem_inits]. by rewrite Evaluated Computed.
    + split; first by eapply init_heap_growth_trans; eauto.
      split; first exact FinalEnv. split; last exact HeapTyped.
      constructor; last exact TailTyped.
      eapply List.Forall_impl; last exact Accepted.
      move => ref Value.
      eapply value_typing_extension; last exact Value.
      by apply init_heap_growth_extension.
Qed.

Lemma initializer_elements_typing C elements types :
  List.Forall2 (module_elem_typing C) elements types ->
  List.Forall (fun element =>
    List.Forall (fun instructions => const_exprs C instructions /\
      initializer_typing C instructions (T_ref (modelem_type element)))
      (modelem_init element)) elements.
Proof.
  move => Typed.
  induction Typed as [|element reference es refs Typed Rest IH]; constructor; last exact IH.
  destruct element as [type inits mode].
  destruct Typed as [Equal [Inits Mode]]. simpl in Equal |- *.
  by rewrite -Equal.
Qed.

End Host.
