(** Typed results of the independent, core-reduction initialization phases.
    The actual allocations are retained; no replay in a final store is used. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List NArith Arith.Compare_dec Lia.
From Wasm Require Import instantiation_func instantiation_properties
  initializer_progress initializer_reduction constant_evaluation extended_const
  extended_const_complete gc_declaration_typing closed_initializer_properties
  closed_instantiation_properties type_preservation gc_type_context.

Set SsrOldRewriteGoalsOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Theorem module_relational_initializers_typed s m imports actual expected_source exports message
    registry names source expected preview addresses descriptors
    hs s_globals f_globals global_values s_elements element_values :
  store_typing s ->
  module_type_checker m = (Some (expected_source, exports), message) ->
  List.Forall2 (external_typing s) imports actual ->
  close_and_validate_type_groups (s_types s) (module_type_groups m) = Some (registry, names) ->
  source_type_identitiesb registry names (List.concat (mod_types m)) names ->
  module_source_context m = Some source ->
  those (map (close_import_desc registry names) (map imp_desc (mod_imports m))) = Some expected ->
  List.Forall2 (closed_import_subtyping registry) actual expected ->
  alloc_funcs s (mod_funcs m) (module_runtime_instance s m imports names source) =
    (preview, addresses) ->
  those (map (close_global_type names) (map modglob_type (mod_globals m))) = Some descriptors ->
  global_init_chain hs (upd_s_types preview registry) (module_init_frame s m imports names source)
    (mod_globals m) s_globals f_globals global_values ->
  elements_init_chain hs f_globals s_globals (mod_elems m) s_elements element_values ->
  store_extension s s_elements /\
  s_types s_elements = registry /\
  s_funcs s_elements = s_funcs preview /\
  List.Forall2 (fun global value => value_typing s_elements names value
    (tg_t (modglob_type global))) (mod_globals m) global_values /\
  List.Forall2 (fun element refs => List.Forall (fun ref =>
    value_typing s_elements names (VAL_ref ref) (T_ref (modelem_type element))) refs)
    (mod_elems m) element_values /\
  List.Forall (fun object => gcinst_typing s_elements object = true) (s_gc s_elements).
Proof.
  move => Store Checked Imports Closed Identity Source ImportsClosed Matching Preview GlobalsClosed
    Globals Elements.
  destruct (module_initializers_complete s m imports actual expected_source exports message
    registry names source expected preview addresses descriptors Store Checked Imports Closed
    Identity Source ImportsClosed Matching Preview GlobalsClosed)
    as [computed_globals [computed_frame [computed_values [computed_elements [computed_refs
      [_ [_ [_ [_ [C [Environment [Count [Heap [GlobalTyping ElementTyping]]]]]]]]]]]]]].
  destruct (initializer_globals_reduction Globals Environment Count Heap GlobalTyping)
    as [GlobalEval [GlobalExtension [FinalEnv [FinalCount [Names [GlobalValues GlobalHeap]]]]]].
  destruct (initializer_elements_reduction Elements FinalEnv GlobalHeap ElementTyping)
    as [ElementEval [Growth [ElementEnv [ElementValues ElementHeap]]]].
  destruct (function_preview_properties Store Closed Identity Source Preview)
    as [PreviewExtension _].
  split.
  - eapply store_extension_trans; first exact PreviewExtension.
    eapply store_extension_trans; first exact GlobalExtension.
    by apply init_heap_growth_extension.
  - destruct (interp_global_chain_type_world _ _ _ _ _ _ GlobalEval) as [Types _].
    have Functions := init_globals_functions _ _ _ _ _ _ GlobalEval.
    have ElementExtension := init_heap_growth_extension _ _ Growth.
    destruct Growth as [objects ->].
    split; first exact Types.
    split; first exact Functions.
    split.
    + eapply List.Forall2_impl; last exact GlobalValues.
      move => global value Typed.
      by eapply value_typing_extension; eauto.
    + split; last exact ElementHeap.
      change (inst_defined_types (f_inst f_globals) = names) in Names.
      by rewrite -Names.
Qed.

Lemma initializer_function_identity_world before after functions codes producer consumer :
  s_types before = s_types after ->
  s_funcs before = functions ++ seq.map (fun code => gen_func_instance code producer) codes ->
  s_funcs after = functions ++ seq.map (fun code => gen_func_instance code consumer) codes ->
  inst_defined_types producer = inst_defined_types consumer ->
  forall address, lookup_func_defined_type before address =
    lookup_func_defined_type after address.
Proof.
  move => Types Before After Names address.
  unfold lookup_func_defined_type, lookup_N. rewrite Before After.
  destruct (lt_dec (N.to_nat address) (List.length functions)) as [Old|New].
  - rewrite !List.nth_error_app1; try exact Old.
    destruct (List.nth_error functions (N.to_nat address)) as [function|]; last reflexivity.
    destruct function; unfold funcinst_defined_type; [reflexivity|by rewrite Types].
  - rewrite !List.nth_error_app2; try lia.
    rewrite !nth_error_map'.
    destruct (List.nth_error codes (N.to_nat address - List.length functions)%coq_nat)
      as [code|]; last reflexivity.
    cbn [option_map].
    unfold gen_func_instance.
    destruct (lookup_function_type (inst_types producer) (modfunc_type code)),
      (lookup_function_type (inst_types consumer) (modfunc_type code));
      unfold funcinst_defined_type, resolve_inst_type; simpl; by rewrite Names.
Qed.

Lemma initializer_closed_value_world before after value expected :
  s_types before = s_types after ->
  s_gc before = s_gc after ->
  (forall address, lookup_func_defined_type before address =
    lookup_func_defined_type after address) ->
  closed_value_typing before value expected = closed_value_typing after value expected.
Proof.
  move => Types Objects Functions.
  unfold closed_value_typing, typeof_closed_value.
  destruct value as [number|vector|ref]; first by rewrite Types.
  - by rewrite Types.
  - unfold typeof_closed_ref.
    destruct ref; by rewrite ?Types ?Objects ?Functions.
Qed.

Lemma initializer_source_value_world before after names value expected :
  s_types before = s_types after ->
  s_gc before = s_gc after ->
  (forall address, lookup_func_defined_type before address =
    lookup_func_defined_type after address) ->
  value_typing before names value expected = value_typing after names value expected.
Proof.
  move => Types Objects Functions.
  unfold value_typing.
  destruct (close_value_type names 0 expected); last reflexivity.
  by apply initializer_closed_value_world.
Qed.

Lemma initializer_object_world before after object :
  s_types before = s_types after ->
  s_gc before = s_gc after ->
  (forall address, lookup_func_defined_type before address =
    lookup_func_defined_type after address) ->
  gcinst_typing before object = gcinst_typing after object.
Proof.
  move => Types Objects Functions.
  have Payloads : forall values fields,
      all2 (fun value field => closed_value_typing before value
        (closed_storage_value_type (field_storage field))) values fields =
      all2 (fun value field => closed_value_typing after value
        (closed_storage_value_type (field_storage field))) values fields.
  { move => values. induction values as [|value values IH]; move => [|field fields]; simpl => //.
    by rewrite (initializer_closed_value_world _ _ Types Objects Functions) IH. }
  unfold gcinst_typing. rewrite Types.
  destruct (expand_defined_type (s_types after) (gcinst_type object)) as [declaration|];
    last reflexivity.
  destruct (subtype_composite declaration); try reflexivity.
  by rewrite Payloads.
Qed.

Theorem initializer_final_heap_typed before after :
  s_types before = s_types after ->
  s_gc before = s_gc after ->
  (forall address, lookup_func_defined_type before address =
    lookup_func_defined_type after address) ->
  List.Forall (fun object => gcinst_typing before object = true) (s_gc before) ->
  List.Forall (fun object => gcinst_typing after object = true) (s_gc after).
Proof.
  move => Types Objects Functions Typed.
  rewrite -Objects. eapply List.Forall_impl; last exact Typed.
  move => object Accepted.
  by rewrite -(initializer_object_world object Types Objects Functions).
Qed.

End Host.
