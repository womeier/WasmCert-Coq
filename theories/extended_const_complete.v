(** Completion of the actual allocating initializer and module instantiator.
    All intermediate result typing refers to the store returned by evaluation.
    There is no fixed typing-store heap or initializer-success premise. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import NArith List Arith.PeanoNat Lia.
From Wasm Require Import instantiation_func extended_const initializer_progress
  constant_evaluation instantiation_properties type_checker type_checker_reflects_typing
  interp_instantiate_sound module_validation_complete gc_declaration_typing
  gc_declaration_typing_properties gc_type_transport closed_initializer_properties
  closed_instantiation_properties canonical_import_properties gc_closed_runtime_properties
  gc_type_context gc_runtime_type_properties.

Set SsrOldRewriteGoalsOrder.
Section Host.
Context `{ho : host}.

Lemma const_initial_environment old preview f C v_imps actual expected added :
  store_typing old ->
  store_extension old preview ->
  canonical_registry_valid preview.(s_types) ->
  registered_function_references preview ->
  List.Forall2 (external_typing old) v_imps actual ->
  List.Forall2 (closed_import_subtyping preview.(s_types)) actual expected ->
  preview.(s_funcs) = old.(s_funcs) ++ added ->
  preview.(s_globals) = old.(s_globals) ->
  f.(f_inst).(inst_funcs) = ext_funcs v_imps ++
    iota_N (length old.(s_funcs)) (length added) ->
  f.(f_inst).(inst_globals) = ext_globals v_imps ->
  length f.(f_inst).(inst_funcs) = length C.(tc_funcs) ->
  those (map (close_global_type f.(f_inst).(inst_defined_types)) C.(tc_globals)) =
    Some (closed_ext_t_globals expected) ->
  length C.(tc_types) = length f.(f_inst).(inst_defined_types) ->
  List.Forall (fun id => exists declaration,
    expand_defined_type preview.(s_types) id = Some declaration)
      f.(f_inst).(inst_defined_types) ->
  initializer_value_environment preview f C /\
  length f.(f_inst).(inst_globals) = length C.(tc_globals).
Proof.
  move => HST Extension Registry Registered Himps Hsub Hstore Hglobals Hfunc Hglob
    Hnfunc ClosedGlobals Scope Expansions.
  specialize (vt_imps_comp_len Himps) as [Hflen [_ [_ Hglen]]].
  specialize (closed_import_component_lengths Hsub) as [_ [_ [_ Hglen']]].
  have Count : length (inst_globals (f_inst f)) = length (tc_globals C).
  { have Length := those_length ClosedGlobals. rewrite List.length_map in Length.
    by rewrite Hglob Hglen Hglen' Length. }
  split; last exact Count.
  split.
  - move => i Hbound.
    have Hlen : (N.to_nat i < length (inst_funcs (f_inst f)))%coq_nat by rewrite Hnfunc.
    destruct (lookup_N (inst_funcs (f_inst f)) i) as [addr|] eqn:Haddr.
    2: { apply List.nth_error_None in Haddr; lia. }
    exists addr; split; first reflexivity.
    have Haddrbound : (N.to_nat addr < length (s_funcs preview))%coq_nat.
    { rewrite Hfunc in Haddr. unfold lookup_N in Haddr.
      apply cat_lookup in Haddr as [Himport|Hdefined].
      - apply ext_funcs_lookup_exist in Himport as [n Hnth].
        destruct (Forall2_lookup Himps Hnth) as [et [Hntht Htype]].
        unfold external_typing, ext_typing, lookup_func_defined_type in Htype.
        destruct (lookup_N (s_funcs old) addr) as [cl|] eqn:Hcl; last discriminate.
        have Bound := nth_error_Some_length Hcl.
        rewrite Hstore List.length_app. by lias.
      - apply iota_N_lookup_Some in Hdefined as [-> Hrange].
        rewrite Nnat.Nat2N.id Hstore List.length_app. by lias. }
    destruct (lookup_N (s_funcs preview) addr) as [cl|] eqn:Hcl.
    + exact (Registered addr cl Hcl).
    + apply List.nth_error_None in Hcl. lia.
  - split.
    + move => i gt Hlookup.
      destruct (those_map_lookup ClosedGlobals Hlookup) as [expected_global [Closed Slot]].
      destruct (closed_import_globals_lookup Hsub Slot) as [gt' [Hnthsub Hsubgt]].
      destruct (vt_imps_globals_typing Himps Hnthsub) as [addr [Haddr Htext]].
      change (lookup_N (ext_globals v_imps) i = Some addr) in Haddr.
      unfold external_typing, ext_typing, ext_global_typing in Htext.
      destruct (lookup_N (s_globals old) addr) as [gi|] eqn:Hgi; last discriminate.
      injection Htext as <-.
      exists (g_val gi); split.
      * by unfold sglob_val, sglob, sglob_ind; rewrite Hglob Haddr Hglobals Hgi.
      * have Get : sglob_val preview (f_inst f) i = Some (g_val gi)
          by unfold sglob_val, sglob, sglob_ind; rewrite Hglob Haddr Hglobals Hgi.
        have Value : closed_value_typing preview (g_val gi) (tg_t expected_global).
        { eapply imported_global_value_typing with (s := old) (v_imps := v_imps)
            (t_imps := actual) (t_imps_mod := expected) (added_globals := nil)
            (added_addrs := nil); try eassumption; by rewrite cats0. }
        destruct (close_global_type_agreement _ _ _ Closed) as [_ ValueClosed].
        by unfold value_typing; rewrite ValueClosed.
    + split; first exact Registry. by split.
Qed.

Theorem module_initializers_complete s m v_imps t_imps t_imps_mod t_exps message
    registry typeids source expected allocated addresses descriptors :
  store_typing s ->
  module_type_checker m = (Some (t_imps_mod, t_exps), message) ->
  List.Forall2 (external_typing s) v_imps t_imps ->
  close_and_validate_type_groups (s_types s) (module_type_groups m) = Some (registry, typeids) ->
  source_type_identitiesb registry typeids (List.concat (mod_types m)) typeids ->
  module_source_context m = Some source ->
  those (map (close_import_desc registry typeids) (map imp_desc (mod_imports m))) = Some expected ->
  List.Forall2 (closed_import_subtyping registry) t_imps expected ->
  alloc_funcs s (mod_funcs m) (module_runtime_instance s m v_imps typeids source) =
    (allocated, addresses) ->
  those (map (close_global_type typeids) (map modglob_type (mod_globals m))) = Some descriptors ->
  exists s_init f_init g_inits s_elements r_inits,
    interp_global_chain (upd_s_types allocated registry)
      (module_init_frame s m v_imps typeids source) (mod_globals m) =
      Some (s_init, f_init, g_inits) /\
    get_elem_inits s_init f_init (mod_elems m) = Some (s_elements, r_inits) /\
    List.Forall2 (fun g v => value_typing s_elements typeids v (tg_t (modglob_type g)))
      (mod_globals m) g_inits /\
    List.Forall (fun object => gcinst_typing s_elements object = true) (s_gc s_elements) /\
    exists C,
      initializer_environment (upd_s_types allocated registry)
        (module_init_frame s m v_imps typeids source) C /\
      length (inst_globals (f_inst (module_init_frame s m v_imps typeids source))) =
        length (tc_globals C) /\
      List.Forall (fun object => gcinst_typing (upd_s_types allocated registry) object = true)
        (s_gc (upd_s_types allocated registry)) /\
      extended_globals_typing C (mod_globals m) /\
      List.Forall (fun element => List.Forall (fun instructions =>
        const_exprs (const_context_add_globals C (map modglob_type (mod_globals m))) instructions /\
        initializer_typing (const_context_add_globals C (map modglob_type (mod_globals m)))
          instructions (T_ref (modelem_type element))) (modelem_init element)) (mod_elems m).
Proof.
  move => HST Hcheck Himps Hclosed Hidentity Hsource Hexpected Hsub Hallocated GlobalClosures.
  destruct (function_preview_properties HST Hclosed Hidentity Hsource Hallocated)
    as [Extension [Registry Registered]].
  have Allocation := alloc_func_iota_N Hallocated.
  have Hvalid := module_type_checker_sound _ _ _ _ Hcheck.
  destruct m.
  cbn [datatypes.mod_types datatypes.mod_imports datatypes.mod_funcs]
    in Hidentity, Hexpected, Hallocated, Allocation.
  destruct Hvalid as [Hdecl Hvalid].
  unfold module_components_typing in Hvalid.
  destruct Hvalid as [fts [tts [mts [gts [rts [dts
    [Hmtypes [Hmfuncs [Hmtabs [Hmmems [Hmemcount [[Hgts Hglobals]
    [Hmelems [Hmdatas [Hstart [Hmimports [Hmexports Hnames]]]]]]]]]]]]]]]]].
  match type of Hglobals with extended_globals_typing ?C0 _ => pose Cinit := C0 end.
  change (extended_globals_typing Cinit mod_globals) in Hglobals.
  pose added := (map (fun mf => gen_func_instance mf
    (module_runtime_instance s (Build_module mod_types mod_funcs mod_tables mod_mems
      mod_globals mod_elems mod_datas mod_start mod_imports mod_exports)
      v_imps typeids source)) mod_funcs : list (@funcinst hfc)).
  pose preview := upd_s_types allocated registry.
  have Initial : initializer_value_environment preview
    (module_init_frame s (Build_module mod_types mod_funcs mod_tables mod_mems
      mod_globals mod_elems mod_datas mod_start mod_imports mod_exports) v_imps typeids source)
    Cinit /\
    length (inst_globals (f_inst (module_init_frame s
      (Build_module mod_types mod_funcs mod_tables mod_mems mod_globals mod_elems
        mod_datas mod_start mod_imports mod_exports) v_imps typeids source))) =
      length (tc_globals Cinit).
  { eapply const_initial_environment with (old := s) (actual := t_imps)
      (expected := expected) (added := added); try eassumption.
    - destruct Allocation as [_ [Functions _]]. exact Functions.
    - destruct Allocation as [_ [_ [_ [_ [Globals _]]]]]. symmetry. exact Globals.
    - change (ext_funcs v_imps ++ iota_N (length (s_funcs s)) (length mod_funcs) =
        ext_funcs v_imps ++ iota_N (length (s_funcs s)) (length added)).
      by rewrite /added List.length_map.
    - reflexivity.
    - change (length (ext_funcs v_imps ++ iota_N (length (s_funcs s)) (length mod_funcs)) =
        length (ext_t_funcs t_imps_mod ++ fts)).
      have Count := closed_import_function_count Hmimports Hexpected.
      destruct (closed_import_component_lengths Hsub) as [MatchLength _].
      destruct (vt_imps_comp_len Himps) as [ImportLength _].
      rewrite !List.length_app iota_N_length.
      have FunctionsLength := List.Forall2_length Hmfuncs. lia.
    - exact (closed_import_global_projection Hmimports Hexpected).
    - have Identity := Hidentity. apply source_type_identitiesb_correct in Identity.
      exact (List.Forall2_length Identity).
    - exact (registered_type_expansions Hidentity). }
  destruct Initial as [ValueEnv Count].
  have Env : initializer_environment preview
    (module_init_frame s (Build_module mod_types mod_funcs mod_tables mod_mems
      mod_globals mod_elems mod_datas mod_start mod_imports mod_exports) v_imps typeids source) Cinit.
  { split; first exact ValueEnv. split; first reflexivity. exact Hidentity. }
  have Heap : List.Forall (fun object => gcinst_typing preview object = true) (s_gc preview).
  { have OldHeap : List.Forall (fun object => gcinst_typing s object = true) (s_gc s).
    { unfold store_typing in HST. destruct s; simpl in *; tauto. }
    have Preserved := gcinsts_extension Extension OldHeap.
    have Objects := alloc_funcs_gc_unchanged Hallocated.
    have HeapWorld : s_gc preview = s_gc s by rewrite /preview /= Objects.
    by rewrite HeapWorld. }
  have Closures : those (map (fun global => close_global_type typeids (modglob_type global))
      mod_globals) = Some descriptors.
  { by rewrite -List.map_map. }
  destruct (initializer_globals_complete Env Count Heap Hglobals Closures)
    as [s_init [f_init [g_inits [Globals [GlobalExtension [FinalEnv
      [FinalCount [Names [GlobalValues GlobalHeap]]]]]]]]].
  have ElementTyping : List.Forall (fun element =>
    List.Forall (fun instructions => const_exprs
      (const_context_add_globals Cinit (map modglob_type mod_globals)) instructions /\
      initializer_typing (const_context_add_globals Cinit (map modglob_type mod_globals))
        instructions (T_ref (modelem_type element))) (modelem_init element)) mod_elems.
  { rewrite Hgts in Hmelems.
    change (List.Forall2 (module_elem_typing
      (const_context_add_globals Cinit (map modglob_type mod_globals))) mod_elems rts) in Hmelems.
    by eapply initializer_elements_typing; eauto. }
  destruct (initializer_elements_complete FinalEnv GlobalHeap ElementTyping)
    as [s_elements [r_inits [Elements [Growth [ElementEnv [ElementValues ElementHeap]]]]]].
  exists s_init, f_init, g_inits, s_elements, r_inits.
  split; first exact Globals. split; first exact Elements.
  split; last first.
  { split; first exact ElementHeap.
    exists Cinit. split; first exact Env. split; first exact Count.
    split; first exact Heap. by split. }
  eapply List.Forall2_impl; last exact GlobalValues.
  move => global value Typed.
  eapply value_typing_extension; last exact Typed.
  by apply init_heap_growth_extension.
Qed.

Theorem interp_instantiate_complete hs s m v_imps t_imps t_imps_mod t_exps message :
  store_typing s ->
  module_type_checker m = (Some (t_imps_mod, t_exps), message) ->
  List.Forall2 (external_typing s) v_imps t_imps ->
  canonical_module_imports s m t_imps ->
  exists s' f es, interp_instantiate hs s m v_imps =
    (Some (hs, s', f, es), String.EmptyString).
Proof.
  move => HST Hcheck Himps Hsub.
  have Hvalid := module_type_checker_sound _ _ _ _ Hcheck.
  destruct Hvalid as [[old_registry [old_names [Hclosed [Hconsistent Hruntime]]]] Hcomponents].
  have Hregistry : canonical_registry_valid (s_types s).
  { apply canonical_registry_validb_correct. exact (proj1 HST). }
  destruct Hsub as [registry [typeids [expected [Hcanonical [Hexpected Matching]]]]].
  destruct (validated_closing_portable _ _ _ _ Hregistry Hclosed Hconsistent)
    as [portable_registry [portable_names [Hportable Hidentities]]].
  rewrite Hcanonical in Hportable. injection Hportable as <- <-.
  have Registry := proj1 (close_and_validate_type_groups_sound _ _ _ _ Hcanonical).
  have Hmatch : List.Forall2 (closed_import_subtyping registry) t_imps expected.
  { eapply Forall2_impl; last exact Matching.
    move => actual expected_type Match.
    exact (proj2 (canonical_extern_matching_correct _ _ Registry) Match). }
  have Runtime := Hruntime. unfold module_runtime_types_closedb in Runtime.
  destruct (module_source_context m) as [source|] eqn:Hsource; last discriminate.
  have OldIdentity := Hconsistent. apply source_type_identitiesb_correct in OldIdentity.
  have NewIdentity := Hidentities. apply source_type_identitiesb_correct in NewIdentity.
  have OldLength := List.Forall2_length OldIdentity.
  have NewLength := List.Forall2_length NewIdentity.
  have NamesLength : length old_names = length typeids by rewrite -OldLength.
  have ValidTables : List.Forall tabletype_valid (map modtab_type (mod_tables m)).
  { destruct m. unfold module_components_typing in Hcomponents.
    destruct Hcomponents as [fts [tts [mts [gts [rts [dts
      [Types [Functions [Tables Rest]]]]]]]]].
    change (List.Forall tabletype_valid (map modtab_type mod_tables)).
    apply Forall_spec. move => n table Table.
    rewrite nth_error_map' in Table.
    destruct (List.nth_error mod_tables n) as [entry|] eqn:Entry; last discriminate.
    injection Table as <-.
    destruct (Forall2_lookup Tables Entry) as [declared [_ Typed]].
    by move/andP: Typed => [Valid _]. }
  destruct (module_storage_closings_portable Hruntime NamesLength
      (registered_type_names Hidentities) (registered_type_expansions Hidentities) ValidTables)
    as [tables [globals [elements [TablesClosed [GlobalsClosed ElementsClosed]]]]].
  destruct (alloc_funcs s (mod_funcs m) (module_runtime_instance s m v_imps typeids source))
    as [allocated addresses] eqn:Hallocated.
  destruct (module_initializers_complete s m v_imps t_imps t_imps_mod t_exps message
    registry typeids source expected allocated addresses globals HST Hcheck Himps
    Hcanonical Hidentities Hsource Hexpected Hmatch Hallocated GlobalsClosed)
    as [s_init [f_init [g_inits [s_elements [r_inits
      [Hglobals [Helems [GlobalValues [HeapValues Setup]]]]]]]]].
  have Himports : those (map (external_type_checker s) v_imps) = Some t_imps.
  { apply those_spec.
    - rewrite List.length_map. by apply List.Forall2_length in Himps.
    - move => n t Hnth. rewrite nth_error_map'.
      destruct (Forall2_nth_impl' Himps Hnth) as [v [Hnthv Htype]].
      by rewrite Hnthv /= /external_type_checker Htype. }
  have Hmatchb : all2 (closed_import_subtyping registry) t_imps expected by apply Forall2_all2.
  have GlobalCount := interp_global_chain_length _ _ _ _ _ _ Hglobals.
  have ElementCount := init_elements_length s_init f_init (mod_elems m) s_elements r_inits Helems.
  have ClosedGlobalCount := those_length GlobalsClosed.
  have ClosedElementCount := those_length ElementsClosed.
  rewrite !List.length_map in ClosedGlobalCount, ClosedElementCount.
  have GLength : length g_inits = length globals by lia.
  have ELength : length r_inits = length elements by lia.
  have Allocated : exists s' inst,
    interp_alloc_module (upd_s_gc s (s_gc s_elements)) m v_imps g_inits r_inits
      registry typeids = Some (s', inst).
  { unfold interp_alloc_module.
    rewrite Hsource TablesClosed GlobalsClosed ElementsClosed GLength ELength !eq_refl /=.
    destruct (alloc_funcs (upd_s_gc s (s_gc s_elements)) (mod_funcs m)
      (module_runtime_instance (upd_s_gc s (s_gc s_elements)) m v_imps typeids source))
      as [s1 function_addresses].
    destruct (alloc_tabs s1 tables) as [s2 table_addresses].
    destruct (alloc_mems s2 (seq.map modmem_type (mod_mems m))) as [s3 memory_addresses].
    destruct (alloc_globs s3 globals g_inits) as [s4 global_addresses].
    destruct (alloc_elems s4 elements r_inits) as [s5 element_addresses].
    destruct (alloc_datas s5 (mod_datas m)) as [s6 data_addresses].
    by do 2 eexists. }
  destruct Allocated as [s' [inst Allocated]].
  unfold interp_instantiate.
  rewrite Hcheck Hcanonical Hidentities Himports Hexpected Hsource Hmatchb Hallocated
    Hglobals Helems Allocated.
  by do 3 eexists.
Qed.

End Host.
