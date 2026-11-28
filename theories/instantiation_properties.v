(** Properties of instantiation spec **)

From mathcomp Require Import ssreflect eqtype seq ssrbool ssrfun ssrnat.
From Stdlib Require Import Program.Equality NArith.
Require Export instantiation_spec.
Require Export type_preservation properties.
From Wasm Require Import gc_runtime_type_properties.
From Wasm Require Import extended_const.
From Wasm Require Import closed_initializer_properties closed_operand_properties
  gc_closed_runtime_properties gc_type_context_properties gc_declaration_typing
  gc_declaration_typing_properties.

(* see common.v *)
Set SsrOldRewriteGoalsOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section CanonicalTags.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

(** Canonical tag matching is equivalence, not directed function subtyping and
    not equality of expanded payloads. The cache check is a separate portable
    source-runtime boundary, and is not used as the nominal identity. *)
Definition tag_import_agreement s registry names index value : Prop :=
  exists address actual expected parameters actual_ps expected_ps,
    value = EV_tag address /\
    lookup_N s.(s_tag_ids) address = Some actual /\
    lookup_N names index = Some expected /\
    lookup_N s.(s_tags) address = Some parameters /\
    gc_type_context.expand_function_type s.(s_types) actual =
      Some (Closed_ft actual_ps nil) /\
    gc_type_context.expand_function_type registry expected =
      Some (Closed_ft expected_ps nil) /\
    gc_type_context.close_function_type nil 0 (Tf parameters nil) =
      Some (Closed_ft actual_ps nil) /\
    gc_type_context.defined_type_matches registry actual expected = true /\
    gc_type_context.defined_type_matches registry expected actual = true.

Theorem tag_import_matching_correct s registry names index value :
  tag_import_matching s registry names index value = true <->
  tag_import_agreement s registry names index value.
Proof.
  split.
  - unfold tag_import_matching; destruct value => //.
    destruct (lookup_N (s_tag_ids s) t) as [actual|] eqn:Actual => //.
    destruct (lookup_N names index) as [expected|] eqn:Expected => //.
    destruct (lookup_N (s_tags s) t) as [parameters|] eqn:Parameters => //.
    destruct (gc_type_context.expand_function_type (s_types s) actual)
      as [[actual_ps actual_rs]|] eqn:A => //.
    destruct actual_rs => //.
    destruct (gc_type_context.expand_function_type registry expected)
      as [[expected_ps expected_rs]|] eqn:E => //.
    destruct expected_rs => //.
    destruct (gc_type_context.close_function_type nil 0 (Tf parameters nil))
      as [cache|] eqn:Cache => //.
    destruct (gc_type_context.closed_function_type_eq_dec cache
      (Closed_ft actual_ps nil)) as [Same|] => //.
    subst cache.
    rewrite /gc_type_context.defined_type_equiv /= => /andP [Forward Backward].
    exists t, actual, expected, parameters, actual_ps, expected_ps.
    by repeat split.
  - move => [address [actual [expected [parameters [actual_ps [expected_ps
      [-> [Actual [Expected [Parameters [A [E [Cache [Forward Backward]]]]]]]]]]]]]].
    unfold tag_import_matching.
    rewrite Actual Expected Parameters A E Cache.
    destruct (gc_type_context.closed_function_type_eq_dec
      (Closed_ft actual_ps nil) (Closed_ft actual_ps nil)) => //.
    by rewrite /gc_type_context.defined_type_equiv Forward Backward.
Qed.

Theorem tag_import_matching_store_extension s s' registry names index value :
  store_extension s s' ->
  tag_import_matching s registry names index value = true ->
  tag_import_matching s' registry names index value = true.
Proof.
  move => Extension /tag_import_matching_correct
    [address [actual [expected [parameters [actual_ps [expected_ps
      [-> [Actual [Expected [Parameters [A [E [Cache [Forward Backward]]]]]]]]]]]]]].
  apply/tag_import_matching_correct.
  exists address, actual, expected, parameters, actual_ps, expected_ps.
  repeat split => //.
  - exact (store_extension_lookup_tag_id Extension Actual).
  - exact (store_extension_lookup_tag Extension Parameters).
  - by eapply store_extension_function_expansion; eauto.
Qed.

Theorem tag_import_matching_registry_extension s registry suffix names index value :
  gc_type_context_properties.canonical_registry_super_wf registry ->
  tag_import_matching s registry names index value = true ->
  tag_import_matching s (registry ++ suffix) names index value = true.
Proof.
  move => WF /tag_import_matching_correct
    [address [actual [expected [parameters [actual_ps [expected_ps
      [-> [Actual [Expected [Parameters [A [E [Cache [Forward Backward]]]]]]]]]]]]]].
  have Equivalent: gc_type_context.defined_type_equiv registry actual expected = true.
  { by rewrite /gc_type_context.defined_type_equiv Forward Backward. }
  have Same := proj1 (gc_type_context_properties.defined_type_equiv_eq _ _ _ WF) Equivalent.
  have Expanded:
      gc_type_context.expand_function_type (registry ++ suffix) expected =
        Some (Closed_ft expected_ps nil).
  { rewrite gc_type_context_properties.expand_function_type_extension; first exact E.
    unfold gc_type_context.expand_function_type, gc_type_context.expand_defined_type in E.
    destruct (gc_type_context.lookup_defined_type registry expected) eqn:Lookup => //.
    unfold gc_type_context.lookup_defined_type in Lookup.
    destruct (List.nth_error registry (N.to_nat (defined_group expected))) eqn:Group => //.
    by apply gc_type_context_properties.nth_error_index_bound in Group.
  }
  apply/tag_import_matching_correct.
  exists address, actual, expected, parameters, actual_ps, expected_ps.
  repeat split => //; subst expected; apply gc_type_context_properties.defined_type_matches_refl.
Qed.

Theorem tag_import_matching_closed_signature_agreement
    s registry names index address :
  gc_type_context_properties.canonical_registry_super_wf registry ->
  (exists suffix, registry = s.(s_types) ++ suffix) ->
  tag_import_matching s registry names index (EV_tag address) = true ->
  exists actual expected parameters closed_ps,
    lookup_N s.(s_tag_ids) address = Some actual /\
    lookup_N names index = Some expected /\
    lookup_N s.(s_tags) address = Some parameters /\
    gc_type_context.expand_function_type s.(s_types) actual =
      Some (Closed_ft closed_ps nil) /\
    gc_type_context.expand_function_type registry expected =
      Some (Closed_ft closed_ps nil) /\
    gc_type_context.close_function_type nil 0 (Tf parameters nil) =
      Some (Closed_ft closed_ps nil).
Proof.
  move => WF [suffix Prefix] /tag_import_matching_correct
    [a [actual [expected [parameters [actual_ps [expected_ps
      [Value [Actual [Expected [Parameters [A [E [Cache [Forward Backward]]]]]]]]]]]]]].
  injection Value as <-.
  have Equivalent: gc_type_context.defined_type_equiv registry actual expected = true.
  { by rewrite /gc_type_context.defined_type_equiv Forward Backward. }
  have Same := proj1 (gc_type_context_properties.defined_type_equiv_eq _ _ _ WF) Equivalent.
  have Expanded: gc_type_context.expand_function_type registry actual =
      Some (Closed_ft actual_ps nil).
  { rewrite Prefix gc_type_context_properties.expand_function_type_extension; first exact A.
    unfold gc_type_context.expand_function_type, gc_type_context.expand_defined_type in A.
    destruct (gc_type_context.lookup_defined_type (s_types s) actual) eqn:Lookup => //.
    unfold gc_type_context.lookup_defined_type in Lookup.
    destruct (List.nth_error (s_types s) (N.to_nat (defined_group actual))) eqn:Group => //.
    by apply gc_type_context_properties.nth_error_index_bound in Group.
  }
  rewrite Same E in Expanded.
  injection Expanded as Equal; subst expected_ps.
  exists actual, expected, parameters, actual_ps.
  by repeat split.
Qed.

End CanonicalTags.

(* Some of the proofs were adapted from the Iris branch -- therefore the stdpp notations *)

(* Getting the count of each type of imports from a module. This is to calculate the correct shift for indices of the exports in the Wasm store later. *)
Definition get_import_func_count (m: module) :=
  length (pmap (fun x => match x.(imp_desc) with
                      | MID_func id => Some id
                      | _ => None
                      end) m.(mod_imports)).

Definition get_import_table_count (m: module) :=
  length (pmap (fun x => match x.(imp_desc) with
                      | MID_table id => Some id
                      | _ => None
                      end) m.(mod_imports)).
Definition get_import_mem_count (m: module) :=
  length (pmap (fun x => match x.(imp_desc) with
                      | MID_mem id => Some id
                      | _ => None
                      end) m.(mod_imports)).

Definition get_import_global_count (m: module) :=
  length (pmap (fun x => match x.(imp_desc) with
                      | MID_global id => Some id
                      | _ => None
                      end) m.(mod_imports)).

Lemma ext_funcs_lookup_exist (modexps: list extern_value) n fn:
  List.nth_error (ext_funcs modexps) n = Some fn ->
  exists k, List.nth_error modexps k = Some (EV_func fn).
Proof.
  move: n fn.
  induction modexps; move => n tn Hextfunclookup; try by destruct n => //=.
  simpl in Hextfunclookup.
  destruct a => //. 
  { simpl in *.
    destruct n; simpl in *; first by inversion Hextfunclookup; subst; exists 0.
    apply IHmodexps in Hextfunclookup.
    destruct Hextfunclookup as [k ?].
    by exists (S k).
  }
  all: simpl in *. 
  all: apply IHmodexps in Hextfunclookup.
  all: destruct Hextfunclookup as [k ?].
  all: by exists (S k).
Qed.

Lemma ext_tables_lookup_exist (modexps: list extern_value) n tn:
  List.nth_error (ext_tables modexps) n = Some tn ->
  exists k, List.nth_error modexps k = Some (EV_table tn).
Proof.
  move: n tn.
  induction modexps; move => n tn Hexttablookup; try by destruct n => //=.
  simpl in Hexttablookup.
  destruct a => //. 
  2: { simpl in *.
       destruct n; simpl in *; first by inversion Hexttablookup; subst; exists 0.
       apply IHmodexps in Hexttablookup.
       destruct Hexttablookup as [k ?].
       by exists (S k).
  }
  all: simpl in *. 
  all: apply IHmodexps in Hexttablookup.
  all: destruct Hexttablookup as [k ?].
  all: by exists (S k).
Qed.

Lemma ext_mems_lookup_exist (modexps: list extern_value) n mn:
  List.nth_error (ext_mems modexps) n = Some mn ->
  exists k, List.nth_error modexps k = Some (EV_mem mn).
Proof.
  move: n mn.
  induction modexps; move => n mn Hextmemlookup; try by destruct n => //=.
  simpl in Hextmemlookup.
  destruct a => //. 
  3: { simpl in *.
       destruct n; simpl in *; first try by inversion Hextmemlookup; subst; exists 0.
       apply IHmodexps in Hextmemlookup.
       destruct Hextmemlookup as [k ?].
       by exists (S k).
  }
  all: simpl in *. 
  all: apply IHmodexps in Hextmemlookup.
  all: destruct Hextmemlookup as [k ?].
  all: by exists (S k).
Qed.

Lemma ext_globals_lookup_exist (modexps: list extern_value) n fn:
  List.nth_error (ext_globals modexps) n = Some fn ->
  exists k, List.nth_error modexps k = Some (EV_global fn).
Proof.
  move: n fn.
  induction modexps; move => n tn Hextgloblookup; try by destruct n => //=.
  simpl in Hextgloblookup.
  destruct a => //. 
  4: { simpl in *.
       destruct n; simpl in *; first by inversion Hextgloblookup; subst; exists 0.
       apply IHmodexps in Hextgloblookup.
       destruct Hextgloblookup as [k ?].
       by exists (S k).
  }
  all: simpl in *. 
  all: apply IHmodexps in Hextgloblookup.
  all: destruct Hextgloblookup as [k ?].
  all: by exists (S k).
Qed.

Lemma ext_funcs_lookup_exist_inv (modexps: list extern_value) n idx:
  List.nth_error modexps n = Some (EV_func idx) ->
  exists k, (List.nth_error (ext_funcs modexps) k = Some idx).
Proof.
  move : n idx.
  induction modexps; move => n idx H; try by destruct n => //=.
  destruct n; simpl in *.
  { inversion H; subst; by exists 0 => /=. }
  apply IHmodexps in H.
  destruct H as [k Hl].
  destruct a; try by exists k.
  by exists (S k).
Qed.

Lemma ext_tables_lookup_exist_inv (modexps: list extern_value) n idx:
  List.nth_error modexps n = Some (EV_table idx) ->
  exists k, (List.nth_error (ext_tables modexps) k = Some idx).
Proof.
  move : n idx.
  induction modexps; move => n idx H; try by destruct n => //=.
  destruct n; simpl in *.
  { inversion H; subst; by exists 0 => /=. }
  apply IHmodexps in H.
  destruct H as [k Hl].
  destruct a; try by exists k.
  by exists (S k).
Qed.

Lemma ext_mems_lookup_exist_inv (modexps: list extern_value) n idx:
  List.nth_error modexps n = Some (EV_mem idx) ->
  exists k, (List.nth_error (ext_mems modexps) k = Some idx).
Proof.
  move : n idx.
  induction modexps; move => n idx H; try by destruct n => //=.
  destruct n; simpl in *.
  { inversion H; subst; by exists 0 => /=. }
  apply IHmodexps in H.
  destruct H as [k Hl].
  destruct a; try by exists k.
  by exists (S k).
Qed.

Lemma ext_globals_lookup_exist_inv (modexps: list extern_value) n idx:
  List.nth_error modexps n = Some (EV_global idx) ->
  exists k, (List.nth_error (ext_globals modexps) k = Some idx).
Proof.
  move : n idx.
  induction modexps; move => n idx H; try by destruct n => //=.
  destruct n; simpl in *.
  { inversion H; subst; by exists 0 => /=. }
  apply IHmodexps in H.
  destruct H as [k Hl].
  destruct a; try by exists k.
  by exists (S k).
Qed.

Section Host.

Context `{ho: host}.

(* Proving relations between stores obtained by alloc_Xs *)
Lemma alloc_Xs_IP {A B: Type} (f: store_record -> A -> store_record * B) s_init xs s_end ys (R: store_record -> store_record -> list A -> list B -> Prop) :
  alloc_Xs f s_init xs = (s_end, ys) ->
  (R s_init s_init [::] [::]) ->
  (forall s s0 x xs' ys' s' y,
    (s, y) = f s' x ->
    R s0 s' xs' ys' ->
    R s0 s (xs' ++ [::x]) (ys' ++ [::y])) ->
  R s_init s_end xs ys.
Proof.
  move: s_init s_end ys.
  induction xs using List.rev_ind => //=; move => s_init s_end ys Hallocxs Hinit IH; simpl in *.
  - unfold alloc_Xs in Hallocxs.
    simpl in Hallocxs.
    by injection Hallocxs as ->; subst.
  - unfold alloc_Xs in Hallocxs.
    rewrite List.fold_left_app in Hallocxs.
    simpl in Hallocxs.
    
    remember (List.fold_left _ xs _) as fold_res.
    destruct fold_res as [s0 ys0].
    remember (f s0 x) as sf.
    destruct sf as [s' y'].
    injection Hallocxs as ->; subst.
    eapply IH; eauto.
    apply IHxs; eauto.
    unfold alloc_Xs.
    by rewrite <- Heqfold_res.
Qed.

Lemma alloc_func_iota_N modfuncs ws inst ws' l:
  alloc_funcs ws modfuncs inst = (ws', l) ->
  l = iota_N (length (s_funcs ws)) (length modfuncs) /\
  ws'.(s_funcs) = ws.(s_funcs) ++ map (fun mf => gen_func_instance mf inst) modfuncs /\
  ws.(s_tables) = ws'.(s_tables) /\
  ws.(s_mems) = ws'.(s_mems) /\
  ws.(s_globals) = ws'.(s_globals) /\
  ws.(s_elems) = ws'.(s_elems) /\
  ws.(s_datas) = ws'.(s_datas).
Proof.
  unfold alloc_funcs.
  move => Halloc.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => ys = iota_N _ (length xs) /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split.
    by rewrite cats0.
  - move => s s0 x xs' ys' s' y Hallocx [Hys [Hcomp [? [? [?[??]]]]]].
    repeat rewrite -> iota_N_iota_N in *.
    unfold alloc_func, add_func in Hallocx; injection Hallocx as ->; subst => /=.
    rewrite List.length_app map_cat iota_N_extend Hcomp => /=.
    repeat split => //=.
    + by rewrite List.length_app List.length_map.
    + by rewrite catA => /=.
Qed.

Lemma alloc_Xs_preserves {A B C: Type}
    (f: store_record -> A -> store_record * B) (project: store_record -> C)
    s xs s' ys :
  (forall s x, project (fst (f s x)) = project s) ->
  alloc_Xs f s xs = (s', ys) ->
  project s' = project s.
Proof.
  move => Hf Halloc.
  eapply alloc_Xs_IP with
    (R := fun si se _ _ => project se = project si) in Halloc; eauto => //.
  move => se si x xs' ys' sprev y Heq Hr.
  specialize (Hf sprev x).
  rewrite -Heq in Hf => /=.
  by rewrite Hf Hr.
Qed.

Lemma alloc_funcs_tags s fs inst s' addrs :
  alloc_funcs s fs inst = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_funcs; apply alloc_Xs_preserves.
  by move => st x; unfold alloc_func, add_func.
Qed.

Lemma alloc_funcs_tag_ids s fs inst s' addrs :
  alloc_funcs s fs inst = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_funcs; apply alloc_Xs_preserves.
  by move => st x; unfold alloc_func, add_func.
Qed.

Lemma alloc_tabs_tag_ids s ts s' addrs :
  alloc_tabs s ts = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_tabs; apply alloc_Xs_preserves.
  by move => st [[lim rt] ref]; destruct lim.
Qed.

Lemma alloc_mems_tag_ids s ms s' addrs :
  alloc_mems s ms = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_mems; apply alloc_Xs_preserves.
  by move => st [lo hi].
Qed.

Lemma alloc_globs_tag_ids s gs vs s' addrs :
  alloc_globs s gs vs = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_globs; apply alloc_Xs_preserves.
  by move => st [g v]; unfold alloc_glob, add_glob.
Qed.

Lemma alloc_elems_tag_ids s es vs s' addrs :
  alloc_elems s es vs = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_elems; apply alloc_Xs_preserves.
  by move => st [e rs]; unfold alloc_elem, add_elem.
Qed.

Lemma alloc_datas_tag_ids s ds s' addrs :
  alloc_datas s ds = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_datas; apply alloc_Xs_preserves.
  by move => st d; unfold alloc_data, add_data.
Qed.

Lemma alloc_tags_tag_ids s types tags s' addrs :
  alloc_tags s types tags = (s', addrs) -> s_tag_ids s' = s_tag_ids s.
Proof.
  unfold alloc_tags; apply alloc_Xs_preserves.
  by move => st d; unfold alloc_tag, upd_s_tags.
Qed.

Lemma alloc_tabs_tags s ts s' addrs :
  alloc_tabs s ts = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_tabs; apply alloc_Xs_preserves.
  move => st [[lim rt] ref]; destruct lim; reflexivity.
Qed.

Lemma alloc_mems_tags s ms s' addrs :
  alloc_mems s ms = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_mems; apply alloc_Xs_preserves.
  move => st [lo hi]; reflexivity.
Qed.

Lemma alloc_globs_tags s gs vs s' addrs :
  alloc_globs s gs vs = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_globs; apply alloc_Xs_preserves.
  by move => st [g v]; unfold alloc_glob, add_glob.
Qed.

Lemma alloc_elems_tags s es vs s' addrs :
  alloc_elems s es vs = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_elems; apply alloc_Xs_preserves.
  by move => st [e rs]; unfold alloc_elem, add_elem.
Qed.

Lemma alloc_datas_tags s ds s' addrs :
  alloc_datas s ds = (s', addrs) -> s_tags s' = s_tags s.
Proof.
  unfold alloc_datas; apply alloc_Xs_preserves.
  by move => st d; unfold alloc_data, add_data.
Qed.

Lemma alloc_tags_iota_N types tags s s' addrs :
  alloc_tags s types tags = (s', addrs) ->
  addrs = iota_N (length s.(s_tags)) (length tags) /\
  s'.(s_tags) = s.(s_tags) ++ map (gen_tag_instance types) tags /\
  s.(s_funcs) = s'.(s_funcs) /\
  s.(s_tables) = s'.(s_tables) /\
  s.(s_mems) = s'.(s_mems) /\
  s.(s_globals) = s'.(s_globals) /\
  s.(s_elems) = s'.(s_elems) /\
  s.(s_datas) = s'.(s_datas).
Proof.
  unfold alloc_tags; move => Halloc.
  eapply alloc_Xs_IP with
    (R := fun si se xs ys =>
       ys = iota_N (length si.(s_tags)) (length xs) /\ _)
    in Halloc; eauto => //=.
  - unfold iota_N => /=; repeat split.
    by rewrite cats0.
  - move => se si x xs' ys' sprev y Heq [Hys [Htags [? [? [? [? [??]]]]]]].
    repeat rewrite -> iota_N_iota_N in *.
    unfold alloc_tag, upd_s_tags in Heq; injection Heq as ->; subst => /=.
    rewrite List.length_app map_cat iota_N_extend Htags => /=.
    repeat split => //=.
    + by rewrite List.length_app List.length_map.
    + by rewrite catA.
Qed.

Lemma alloc_funcs_exns s fs inst s' addrs :
  alloc_funcs s fs inst = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_funcs; apply alloc_Xs_preserves.
  by move => st x; unfold alloc_func, add_func.
Qed.

Lemma alloc_tabs_exns s ts s' addrs :
  alloc_tabs s ts = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_tabs; apply alloc_Xs_preserves.
  move => st [[lim rt] ref]; destruct lim; reflexivity.
Qed.

Lemma alloc_mems_exns s ms s' addrs :
  alloc_mems s ms = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_mems; apply alloc_Xs_preserves.
  move => st [lo hi]; reflexivity.
Qed.

Lemma alloc_globs_exns s gs vs s' addrs :
  alloc_globs s gs vs = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_globs; apply alloc_Xs_preserves.
  by move => st [g v]; unfold alloc_glob, add_glob.
Qed.

Lemma alloc_elems_exns s es vs s' addrs :
  alloc_elems s es vs = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_elems; apply alloc_Xs_preserves.
  by move => st [e rs]; unfold alloc_elem, add_elem.
Qed.

Lemma alloc_datas_exns s ds s' addrs :
  alloc_datas s ds = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_datas; apply alloc_Xs_preserves.
  by move => st d; unfold alloc_data, add_data.
Qed.

Lemma alloc_tags_exns s types tags s' addrs :
  alloc_tags s types tags = (s', addrs) -> s_exns s' = s_exns s.
Proof.
  unfold alloc_tags; apply alloc_Xs_preserves.
  by move => st x; unfold alloc_tag, upd_s_tags.
Qed.

Lemma alloc_table_iota_N modtables ws ws' l:
  alloc_tabs ws modtables = (ws', l) ->
  l = iota_N (length (s_tables ws)) (length modtables) /\
  ws.(s_funcs) = ws'.(s_funcs) /\
  ws'.(s_tables) = ws.(s_tables) ++ map (fun '(mf, ref) => gen_table_instance mf ref) modtables /\
  ws.(s_mems) = ws'.(s_mems) /\
  ws.(s_globals) = ws'.(s_globals) /\
  ws.(s_elems) = ws'.(s_elems) /\
  ws.(s_datas) = ws'.(s_datas).
Proof.
  unfold alloc_tabs.
  move => Halloc.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => ys = iota_N _ (length xs) /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split.
    by rewrite cats0.
  - move => s s0 x xs' ys' s' y Hallocx [Hys [? [Hcomp [? [?[??]]]]]].
    repeat rewrite -> iota_N_iota_N in *.
    unfold alloc_tab, alloc_tab_ref, add_table in Hallocx.
    destruct x as [[[minimum maximum] reference] ref].
    injection Hallocx as ->; subst => /=.
    rewrite List.length_app map_cat iota_N_extend Hcomp => /=.
    repeat split => //=.
    + by rewrite List.length_app List.length_map => /=.
    + by rewrite catA => /=.
Qed.

Lemma alloc_tags_lookup types tags s s' addrs n x ps :
  alloc_tags s types tags = (s', addrs) ->
  List.nth_error tags n = Some x ->
  lookup_function_type types x = Some (Tf ps nil) ->
  exists a, List.nth_error addrs n = Some a /\
            lookup_N s'.(s_tags) a = Some ps.
Proof.
  move => Halloc Hnth Htype.
  destruct (alloc_tags_iota_N Halloc) as [Haddrs [Htags _]].
  exists (N.of_nat (length s.(s_tags) + n)); split.
  - rewrite Haddrs; apply iota_N_lookup.
    apply nth_error_Some_length in Hnth; by lias.
  - rewrite Htags; unfold lookup_N; rewrite Nnat.Nat2N.id.
    rewrite List.nth_error_app2; last by lias.
    replace (length s.(s_tags) + n - length s.(s_tags))%coq_nat
      with n by lias.
    rewrite nth_error_map' Hnth => /=.
    by unfold gen_tag_instance; rewrite Htype.
Qed.

Lemma alloc_module_tags_lookup s m imps gvs rvs s' inst n x ps :
  alloc_module s m imps gvs rvs (s', inst) ->
  List.nth_error m.(mod_tags) n = Some x ->
  lookup_function_type (List.concat m.(mod_types)) x = Some (Tf ps nil) ->
  exists a, List.nth_error inst.(inst_tags) (length (ext_tags imps) + n) = Some a /\
            lookup_N s'.(s_tags) a = Some ps.
Proof.
  unfold alloc_module.
  move => [registry [typeids [source [tables [globals [elements
    [Hclosed [Hidentities [Hids [SourceContext [InstContext
      [Tables [Globals [Elements Halloc]]]]]]]]]]]]]].
  destruct (alloc_funcs _ _ _) as [s1 ifs].
  destruct (alloc_tabs _ _) as [s2 its].
  destruct (alloc_mems _ _) as [s3 ims].
  destruct (alloc_globs _ _ _) as [s4 igs].
  destruct (alloc_elems _ _ _) as [s5 ies].
  destruct (alloc_datas _ _) as [s6 ids].
  destruct (alloc_tags _ _ _) as [s7 itags] eqn:Halloctags.
  destruct Halloc as [Hstore [Htypes [Hfuncs [Htables [Hmems [Hglobals
    [Helems [Hdatas [Hexports Htags]]]]]]]]].
  move => Hnth Htype.
  subst s'; rewrite Htags; simpl.
  rewrite List.nth_error_app2; last by lias.
  replace (length (ext_tags imps) + n - length (ext_tags imps))%coq_nat with n by lias.
  by eapply alloc_tags_lookup; eauto.
Qed.

Lemma alloc_module_tag_defined_identity s m imps gvs rvs s' inst n x id :
  store_typing s ->
  alloc_module s m imps gvs rvs (s', inst) ->
  List.nth_error m.(mod_tags) n = Some x ->
  lookup_N inst.(inst_defined_types) x = Some id ->
  exists a,
    List.nth_error inst.(inst_tags) (length (ext_tags imps) + n) = Some a /\
    lookup_N s'.(s_tag_ids) a = Some id.
Proof.
  move => Typed.
  have Size := store_typing_tag_ids_length Typed.
  unfold alloc_module.
  move => [registry [names [source [tables [globals [elements
    [Closed [Identity [Names [SourceContext [InstContext
      [Tables [Globals [Elements Allocated]]]]]]]]]]]]]].
  destruct (alloc_funcs _ _ _) as [s1 fs] eqn:F.
  destruct (alloc_tabs _ _) as [s2 ts] eqn:T.
  destruct (alloc_mems _ _) as [s3 ms] eqn:M.
  destruct (alloc_globs _ _ _) as [s4 gs] eqn:G.
  destruct (alloc_elems _ _ _) as [s5 es] eqn:E.
  destruct (alloc_datas _ _) as [s6 ds] eqn:D.
  destruct (alloc_tags _ _ _) as [s7 tags] eqn:J.
  move => Nth Lookup.
  have HT1 := alloc_funcs_tags F.
  have HT2 := alloc_tabs_tags T.
  have HT3 := alloc_mems_tags M.
  have HT4 := alloc_globs_tags G.
  have HT5 := alloc_elems_tags E.
  have HT6 := alloc_datas_tags D.
  have Before: s_tags s6 = s_tags s by rewrite HT6 HT5 HT4 HT3 HT2 HT1.
  destruct (alloc_tags_iota_N J) as [Addresses _].
  destruct Allocated as [End [_ [_ [_ [_ [_ [_ [_ [_ TagAddresses]]]]]]]]].
  exists (N.of_nat (length s.(s_tags) + n)); split.
  - rewrite TagAddresses List.nth_error_app2; last by lias.
    replace (length (ext_tags imps) + n - length (ext_tags imps))%coq_nat with n by lias.
    rewrite Addresses Before; apply iota_N_lookup.
    apply nth_error_Some_length in Nth; by lias.
  - subst s'; simpl.
    unfold lookup_N; rewrite Nnat.Nat2N.id List.nth_error_app2; last by rewrite Size; lias.
    replace (length (s_tags s) + n - length (s_tag_ids s))%coq_nat with n
      by (rewrite Size; lias).
    rewrite /tag_defined_ids nth_error_map' Nth => /=.
    rewrite Names in Lookup; unfold lookup_N in Lookup.
    f_equal; by eapply List.nth_error_nth; eauto.
Qed.

Lemma alloc_module_source_types s m imps gvs rvs s' inst :
  alloc_module s m imps gvs rvs (s', inst) ->
  inst.(inst_types) = List.concat m.(mod_types).
Proof.
  unfold alloc_module.
  move => [registry [names [source [tables [globals [elements
    [Closed [Identity [Names [SourceContext [InstContext
      [Tables [Globals [Elements Allocated]]]]]]]]]]]]]].
  destruct (alloc_funcs _ _ _) as [s1 fs].
  destruct (alloc_tabs _ _) as [s2 ts].
  destruct (alloc_mems _ _) as [s3 ms].
  destruct (alloc_globs _ _ _) as [s4 gs].
  destruct (alloc_elems _ _ _) as [s5 es].
  destruct (alloc_datas _ _) as [s6 ds].
  destruct (alloc_tags _ _ _) as [s7 tags].
  by destruct Allocated as [_ [Types _]].
Qed.

Lemma alloc_mem_iota_N modmems ws ws' l:
  alloc_mems ws modmems = (ws', l) ->
  l = iota_N (length (s_mems ws)) (length modmems) /\
  ws.(s_funcs) = ws'.(s_funcs) /\
  ws.(s_tables) = ws'.(s_tables) /\
  ws'.(s_mems) = ws.(s_mems) ++ map (fun mf => gen_mem_instance mf) modmems /\
  ws.(s_globals) = ws'.(s_globals) /\
  ws.(s_elems) = ws'.(s_elems) /\
  ws.(s_datas) = ws'.(s_datas).
Proof.
  unfold alloc_mems.
  move => Halloc.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => ys = iota_N _ (length xs) /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split.
    by rewrite cats0.
  - move => s s0 x xs' ys' s' y Hallocx [Hys [? [? [Hcomp [?[??]]]]]].
    repeat rewrite -> iota_N_iota_N in *.
    unfold alloc_mem, add_mem in Hallocx.
    destruct x.
    injection Hallocx as ->; subst => /=.
    rewrite List.length_app map_cat iota_N_extend Hcomp => /=.
    repeat split => //=.
    + by rewrite List.length_app List.length_map => /=.
    + by rewrite catA => /=.
Qed.

Lemma combine_snoc {T1 T2: Type}: forall (l1: list T1) (l2: list T2) lc x,
  lc ++ [::x] = List.combine l1 l2 ->
  length l1 = length l2 ->
  exists l1' l2' a b,
    (l1 = l1' ++ [::a] /\ l2 = l2' ++ [::b] /\ lc = List.combine l1' l2' /\ x = (a, b)).
Proof.
  induction l1 as [| a l1']; move => l2 lc x Hcomb Hlen; first by destruct lc.
  destruct l2 as [|b l2'], lc as [|p lc'] => //; simpl in *; try by rewrite combine_nil in Hcomb.
  - destruct l1', l2' => //; simpl in *.
    injection Hcomb as ->.
    by exists nil, nil, a, b.
  - simpl in *.
    injection Hlen as Hlen.
    injection Hcomb as ->.
    apply IHl1' in H => //.
    destruct H as [l1'' [l2'' [a' [b' [-> [-> [-> ->]]]]]]].
    by exists (a :: l1''), (b :: l2''), a', b'.
Qed.

Lemma alloc_global_iota_N modglobals g_inits ws ws' l:
  alloc_globs ws modglobals g_inits = (ws', l) ->
  length g_inits = length modglobals ->
  l = iota_N (length (s_globals ws)) (length modglobals) /\
  ws.(s_funcs) = ws'.(s_funcs) /\
  ws.(s_tables) = ws'.(s_tables) /\
  ws.(s_mems) = ws'.(s_mems) /\
  ws'.(s_globals) = ws.(s_globals) ++ map (fun '(gt, v) => {| g_type := gt; g_val := v |} ) (List.combine modglobals g_inits) /\
  ws.(s_elems) = ws'.(s_elems) /\
  ws.(s_datas) = ws'.(s_datas).
Proof.
  unfold alloc_globs.
  move => Halloc.
  remember (List.combine modglobals g_inits) as comb.
  move : modglobals g_inits Heqcomb.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => forall globs g_inits, xs = List.combine globs g_inits -> length g_inits = length globs -> ys = iota_N _ _ /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split; last by rewrite cats0.
    by destruct globs, g_inits => //.
  - repeat setoid_rewrite iota_N_iota_N.
    move => s s0 x xs' ys' s' y Hallocx Hind modglobs g_inits Hcomb Hgloblen.
    apply combine_snoc in Hcomb; last by lias.
    destruct Hcomb as [modglobs' [g_inits' [g [v [-> [-> [-> ->]]]]]]].
    destruct (Hind modglobs' g_inits') as [Hys [? [? [? [Hcomp [??]]]]]] => //; clear Hind.
    { repeat rewrite List.length_app in Hgloblen; simpl in Hgloblen. by lias. }
    unfold alloc_glob, add_glob in Hallocx. injection Hallocx as ->; subst => /=.
    rewrite map_cat List.length_app iota_N_extend Hcomp => /=.
    rewrite List.length_app.
    repeat split => //=.
    + do 3 f_equal.
      repeat rewrite List.length_app in Hgloblen; simpl in Hgloblen.
      rewrite List.length_map List.length_combine.
      by lias.
    + rewrite -catA.
      by destruct g.
Qed.

Lemma alloc_elem_iota_N modelems r_inits ws ws' l:
  alloc_elems ws modelems r_inits = (ws', l) ->
  length r_inits = length modelems ->
  l = iota_N (length (s_elems ws)) (length modelems) /\
  ws.(s_funcs) = ws'.(s_funcs) /\
  ws.(s_tables) = ws'.(s_tables) /\
  ws.(s_mems) = ws'.(s_mems) /\
  ws.(s_globals) = ws'.(s_globals) /\
  ws'.(s_elems) = ws.(s_elems) ++ map (fun '(elem, refs) => {| eleminst_type := elem; eleminst_elem := refs |} ) (List.combine modelems r_inits) /\
  ws.(s_datas) = ws'.(s_datas).
Proof.
  unfold alloc_elems.
  move => Halloc.
  remember (List.combine modelems r_inits) as comb.
  move : modelems r_inits Heqcomb.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => forall elems r_inits, xs = List.combine elems r_inits -> length r_inits = length elems -> ys = iota_N _ _ /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split; last by rewrite cats0.
    by destruct elems, r_inits => //.
  - repeat setoid_rewrite iota_N_iota_N.
    move => s s0 x xs' ys' s' y Hallocx Hind modelems r_inits Hcomb Helemlen.
    apply combine_snoc in Hcomb; last by lias.
    destruct Hcomb as [modelems' [r_inits' [r [v [-> [-> [-> ->]]]]]]].
    destruct (Hind modelems' r_inits') as [Hys [? [? [? [? [Hcomp ?]]]]]] => //; clear Hind.
    { repeat rewrite List.length_app in Helemlen; simpl in Helemlen. by lias. }
    unfold alloc_elem, add_elem in Hallocx. injection Hallocx as ->; subst => /=.
    rewrite map_cat List.length_app iota_N_extend Hcomp => /=.
    rewrite List.length_app.
    repeat split => //=.
    + do 3 f_equal.
      repeat rewrite List.length_app in Helemlen; simpl in Helemlen.
      rewrite List.length_map List.length_combine.
      by lias.
    + rewrite -catA.
      by destruct r.
Qed.

Lemma alloc_data_iota_N moddatas ws ws' l:
  alloc_datas ws moddatas = (ws', l) ->
  l = iota_N (length (s_datas ws)) (length moddatas) /\
  ws.(s_funcs) = ws'.(s_funcs) /\
  ws.(s_tables) = ws'.(s_tables) /\
  ws.(s_mems) = ws'.(s_mems) /\
  ws.(s_globals) = ws'.(s_globals) /\
  ws.(s_elems) = ws'.(s_elems) /\
  ws'.(s_datas) = ws.(s_datas) ++ map (fun md => {| datainst_data := md.(moddata_init) |} ) moddatas.
Proof.
  unfold alloc_datas.
  move => Halloc.
  eapply alloc_Xs_IP with
    (R := (fun s_i s_e xs ys => ys = iota_N _ (length xs) /\ _))
    in Halloc; eauto => //=.
  - unfold iota_N => /=.
    repeat split.
    by rewrite cats0.
  - move => s s0 x xs' ys' s' y Hallocx [Hys [? [? [? [? [? Hcomp]]]]]].
    repeat rewrite -> iota_N_iota_N in *.
    unfold alloc_data, add_data in Hallocx.
    destruct x.
    injection Hallocx as ->; subst => /=.
    rewrite List.length_app map_cat iota_N_extend Hcomp => /=.
    repeat split => //=.
    + by rewrite List.length_app List.length_map => /=.
    + by rewrite catA => /=.
Qed.

Lemma value_no_reduce (hs hs': host_state) s f v s' f' e':
  reduce hs s f [::$V v] hs' s' f' e' ->
  False.
Proof.
  move => Hred.
  dependent induction Hred; subst; (try by repeat destruct vcs => //; destruct v as [v | v | v]; destruct v => //).
  (* simple *)
  { inversion H; subst; clear H; try by destruct v as [v | v | v]; destruct v => //.
    all: try (by destruct lh as [vs ? | ? vs | ? vs]; simpl in H1; destruct v as [v | v | v]; destruct v; do 2 destruct vs => //).
    destruct vs as [|v0 vs]; simpl in H0.
    - by destruct v as [v | v | v]; destruct v.
    - destruct vs, es; discriminate H0.
  }
  (* block *)
  { by repeat destruct vs => //; destruct v as [v|v|v]; destruct v => //. }
  (* loop *)
  { by repeat destruct vs => //; destruct v as [v|v|v]; destruct v => //. }
  (* invoke *)
  { destruct vs => //; first by destruct v as [v|v|v]; destruct v => //.
    by destruct vs => //.
  }
  (* label *)
  { destruct lh as [vs ? | ? vs | ? vs] => //=; simpl in H; try by destruct v as [v | v | v]; destruct v => //; do 2 destruct vs => //=.
    destruct vs => //=; last first.
    { destruct vs, es, l => //=.
      by apply reduce_not_nil in Hred.
    }
    destruct es => //=; first by apply reduce_not_nil in Hred.
    by destruct es, l => //=.
  }
  destruct vs as [|v0 vs]; simpl in x.
  - by destruct v as [v | v | v]; destruct v.
  - destruct vs; discriminate x.
  destruct vs as [|v0 vs]; simpl in x.
  - by destruct v as [v | v | v]; destruct v.
  - destruct vs; discriminate x.
Qed.

Lemma reduce_trans_value hs1 s1 f1 v1 hs2 s2 f2 v2:
  reduce_trans (hs1, s1, f1, [::$V v1]) (hs2, s2, f2, [::$V v2]) ->
  v1 = v2.
Proof.
  move => Hred.
  unfold reduce_trans in Hred.
  apply Operators_Properties.clos_rt_rt1n_iff in Hred.
  inversion Hred => //; first by apply ve_inj.
  unfold reduce_tuple in H.
  destruct y as [[[??]?]?].
  by apply value_no_reduce in H.
Qed.

Lemma reduce_ref_func hs s f hs' s' f' i e:
  reduce hs s f [::AI_basic (BI_ref_func i)] hs' s' f' e ->
  exists addr, lookup_N f.(f_inst).(inst_funcs) i = Some addr /\ e = [::$V (VAL_ref (VAL_ref_func addr))].
Proof.
  move => Hred.
  dependent induction Hred; subst; (try by repeat destruct vcs => //); (try by repeat destruct vs => //).
  { inversion H; subst; clear H; try by repeat destruct vs => //.
    destruct lh as [vs ? | ? vs | ? vs]; simpl in H1; by do 2 destruct vs => //=.
  }
  { by exists addr. }
  { destruct lh as [vs ? | ? vs | ? vs] => //=; simpl in H; try by do 2 destruct vs => //.
    destruct vs as [ | v ?]; last by destruct v as [v | v | v]; destruct v => //=.
    destruct es => //=; first by apply reduce_not_nil in Hred.
    destruct es, l => //=.
    simpl in *.
    inversion H; subst; clear H.
    rewrite cats0.
    by eapply IHHred.
  }
Qed.

Lemma reduce_trans_ref_func hs1 s1 f1 x hs2 s2 f2 v:
  reduce_trans (hs1, s1, f1, [:: AI_basic (BI_ref_func x)]) (hs2, s2, f2, [::$V v]) ->
  exists addr, lookup_N f1.(f_inst).(inst_funcs) x = Some addr /\ v = VAL_ref (VAL_ref_func addr).
Proof.
  move => Hred.
  unfold reduce_trans in Hred.
  apply Operators_Properties.clos_rt_rt1n_iff in Hred.
  inversion Hred; subst; clear Hred; first by (apply (f_equal e_to_v_opt) in H3; simpl in *; rewrite v2e2v in H3).
  destruct y as [[[??]?]?].
  unfold reduce_tuple, opsem.reduce_tuple in H.
  apply reduce_ref_func in H.
  destruct H as [addr [Hnth ->]].
  inversion H0; subst; clear H0 => //.
  - apply (f_equal e_to_v_opt) in H4; rewrite v2e2v in H4; simpl in H4.
    injection H4 as <-.
    by exists addr.
  - unfold reduce_tuple, opsem.reduce_tuple in H.
    destruct y as [[[??]?]?].
    by apply value_no_reduce in H.
Qed.

Lemma reduce_global_get hs s f hs' s' f' i e:
  reduce hs s f [::AI_basic (BI_global_get i)] hs' s' f' e ->
  exists v, sglob_val s (f_inst f) i = Some v /\ e = [::$V v].
Proof.
  move => Hred.
  dependent induction Hred; subst; (try by repeat destruct vcs => //); (try by repeat destruct vs => //).
  { inversion H; subst; clear H; try by repeat destruct vs => //.
    destruct lh as [vs ? | ? vs | ? vs]; simpl in H1; by do 2 destruct vs => //=.
  }
  { by exists v. }
  { destruct lh as [vs ? | ? vs | ? vs] => //=; simpl in H; try by do 2 destruct vs => //.
    destruct vs as [ | v ?]; last by destruct v as [v | v | v]; destruct v => //=.
    destruct es => //=; first by apply reduce_not_nil in Hred.
    destruct es, l => //=.
    simpl in *.
    inversion H; subst; clear H.
    rewrite cats0.
    by eapply IHHred.
  }
Qed.
    
Lemma reduce_trans_global_get hs s f hs' s' f' i v:
  reduce_trans (hs, s, f, [::AI_basic (BI_global_get i)]) (hs', s', f', [::$V v]) ->
  sglob_val s (f_inst f) i = Some v.
Proof.
  move => Hred.
  unfold reduce_trans, opsem.reduce_trans in *.
  apply Operators_Properties.clos_rt_rt1n_iff in Hred.
  inversion Hred; subst; clear Hred; first by do 2 destruct v.
  destruct y as [[[??]?]?].
  unfold reduce_tuple, opsem.reduce_tuple in H.
  apply reduce_global_get in H.
  destruct H as [v' [Hsgv ->]].
  inversion H0; subst; clear H0 => //.
  - uapply Hsgv; f_equal.
    by apply ve_inj.
  - unfold reduce_tuple, opsem.reduce_tuple in H.
    destruct y as [[[??]?]?].
    by apply value_no_reduce in H.
Qed.

Lemma vt_imps_comp_len s (v_imps: list extern_value) t_imps:
  List.Forall2 (external_typing s) v_imps t_imps ->
  (length (ext_funcs v_imps) = length (closed_ext_t_funcs t_imps) /\
    length (ext_tables v_imps) = length (closed_ext_t_tables t_imps) /\
    length (ext_mems v_imps) = length (closed_ext_t_mems t_imps) /\
    length (ext_globals v_imps) = length (closed_ext_t_globals t_imps)).
Proof.
  move: t_imps.
  induction v_imps; move => t_imps Hexttype; destruct t_imps as [|e t_imps]; try by apply List.Forall2_length in Hexttype.
  inversion Hexttype; subst; clear Hexttype.
  apply IHv_imps in H4.
  destruct H4 as [Hft [Htt [Hmt Hgt]]].
  unfold external_typing, ext_typing in H2.
  destruct a, e; simpl in H2; remove_bools_options => //=; repeat split; try by f_equal.
Qed.

Lemma import_subtyping_comp_len t_imps1 t_imps2:
  List.Forall2 import_subtyping t_imps1 t_imps2->
  (length (ext_t_funcs t_imps1) = length (ext_t_funcs t_imps2) /\
    length (ext_t_tables t_imps1) = length (ext_t_tables t_imps2) /\
    length (ext_t_mems t_imps1) = length (ext_t_mems t_imps2) /\
    length (ext_t_globals t_imps1) = length (ext_t_globals t_imps2)).
Proof.
  move: t_imps2.
  induction t_imps1; move => t_imps2 Hexttype; destruct t_imps2; try by apply List.Forall2_length in Hexttype.
  inversion Hexttype; subst; clear Hexttype.
  apply IHt_imps1 in H4.
  destruct H4 as [Hft [Htt [Hmt Hgt]]].
  unfold import_subtyping in H2.
  destruct a, e; simpl in H2; remove_bools_options => //=; repeat split; try by lias.
Qed.

Lemma import_subtyping_components: forall t_imps1 t_imps2,
    List.Forall2 import_subtyping t_imps1 t_imps2 ->
    List.Forall2 import_func_subtyping (ext_t_funcs t_imps1) (ext_t_funcs t_imps2) /\
    List.Forall2 import_table_subtyping (ext_t_tables t_imps1) (ext_t_tables t_imps2) /\
    List.Forall2 import_mem_subtyping (ext_t_mems t_imps1) (ext_t_mems t_imps2) /\
    List.Forall2 import_global_subtyping (ext_t_globals t_imps1) (ext_t_globals t_imps2).
Proof.
  induction t_imps1; destruct t_imps2 => //=; move => Hall2; inversion Hall2; subst; clear Hall2 => /=.
  destruct a, e => //=; repeat split; (try constructor) => //; by apply IHt_imps1.
Qed.

Lemma vt_imps_funcs_lookup s v_imps t_imps gt (k: nat):
  List.Forall2 (external_typing s) v_imps t_imps ->
  List.nth_error (closed_ext_t_funcs t_imps) k = Some gt ->
  exists n gn,
    List.nth_error (ext_funcs v_imps) k = Some gn /\
    List.nth_error v_imps n = Some (EV_func gn) /\
    List.nth_error t_imps n = Some (CET_func gt).
Proof.
  move: t_imps k gt.
  induction v_imps; destruct t_imps as [|e t_imps]; move => k gt Hall2; (try by inversion Hall2); (try by destruct k).
  move => Ht.
  inversion Hall2; subst; clear Hall2.
  unfold external_typing, ext_typing in H2.
   destruct a, e => //; (try by simpl in H2); remove_bools_options; simpl closed_ext_t_funcs in Ht.
  1 : {
    destruct k; first by exists 0, f => /=; simpl in Ht; inversion Ht; subst.
    simpl in *.
    eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto.
    by exists (S n), v.
  }
  all: eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto; by exists (S n), v.
Qed.

Lemma vt_imps_tables_lookup s v_imps t_imps gt (k: nat):
  List.Forall2 (external_typing s) v_imps t_imps ->
  List.nth_error (closed_ext_t_tables t_imps) k = Some gt ->
  exists n gn,
    List.nth_error (ext_tables v_imps) k = Some gn /\
    List.nth_error v_imps n = Some (EV_table gn) /\
    List.nth_error t_imps n = Some (CET_table gt).
Proof.
  move: t_imps k gt.
  induction v_imps; destruct t_imps as [|e t_imps]; move => k gt Hall2; (try by inversion Hall2); (try by destruct k).
  move => Ht.
  inversion Hall2; subst; clear Hall2.
  unfold external_typing, ext_typing in H2.
   destruct a, e => //; (try by simpl in H2); remove_bools_options; simpl closed_ext_t_tables in Ht.
  2 : {
    destruct k; first by exists 0, t => /=; simpl in Ht; inversion Ht; subst.
    simpl in *.
    eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto.
    by exists (S n), v.
  }
  all: eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto; by exists (S n), v.
Qed.

Lemma vt_imps_mems_lookup s v_imps t_imps gt (k: nat):
  List.Forall2 (external_typing s) v_imps t_imps ->
  List.nth_error (closed_ext_t_mems t_imps) k = Some gt ->
  exists n gn,
    List.nth_error (ext_mems v_imps) k = Some gn /\
    List.nth_error v_imps n = Some (EV_mem gn) /\
    List.nth_error t_imps n = Some (CET_mem gt).
Proof.
  move: t_imps k gt.
  induction v_imps; destruct t_imps as [|e t_imps]; move => k gt Hall2; (try by inversion Hall2); (try by destruct k).
  move => Ht.
  inversion Hall2; subst; clear Hall2.
  unfold external_typing, ext_typing in H2.
   destruct a, e => //; (try by simpl in H2); remove_bools_options; simpl closed_ext_t_mems in Ht.
  3 : {
    destruct k; first by exists 0, m => /=; simpl in Ht; inversion Ht; subst.
    simpl in *.
    eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto.
    by exists (S n), v.
  }
  all: eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto; by exists (S n), v.
Qed.

Lemma vt_imps_globals_lookup s v_imps t_imps gt (k: nat):
  List.Forall2 (external_typing s) v_imps t_imps ->
  List.nth_error (closed_ext_t_globals t_imps) k = Some gt ->
  exists n gn,
    List.nth_error (ext_globals v_imps) k = Some gn /\
    List.nth_error v_imps n = Some (EV_global gn) /\
    List.nth_error t_imps n = Some (CET_global gt).
Proof.
  move: t_imps k gt.
  induction v_imps; destruct t_imps as [|e t_imps]; move => k gt Hall2; (try by inversion Hall2); (try by destruct k).
  move => Ht.
  inversion Hall2; subst; clear Hall2.
  unfold external_typing, ext_typing in H2.
   destruct a, e => //; (try by simpl in H2); remove_bools_options; simpl closed_ext_t_globals in Ht.
  4 : {
    destruct k; first by exists 0, g => /=; simpl in Ht; inversion Ht; subst.
    simpl in *.
    eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto.
    by exists (S n), v.
  }
  all: eapply IHv_imps in H4 as [n [v [Hnthv Hntht]]]; eauto; by exists (S n), v.
Qed.

Lemma combine_lookup_spec {T1 T2: Type}: forall (l1: list T1) (l2: list T2) n v1 v2,
    List.nth_error l1 n = Some v1 ->
    List.nth_error l2 n = Some v2 ->
    List.nth_error (List.combine l1 l2) n = Some (v1, v2).
Proof.
  induction l1; destruct l2; destruct n => /=; move => v1 v2 Hnth1 Hnth2 => //=; first by inversion Hnth1; inversion Hnth2.
  by apply IHl1.
Qed.

Lemma import_subtyping_globs_impl': forall t_imps_mod t_imps i gt,
    List.Forall2 import_subtyping t_imps t_imps_mod ->
    List.nth_error (ext_t_globals t_imps_mod) i = Some gt ->
    exists gt', List.nth_error (ext_t_globals t_imps) i = Some gt' /\ import_global_subtyping gt' gt.
Proof.
  induction t_imps_mod; destruct t_imps => //; (try by destruct i); first by move => ?? Hcontra; inversion Hcontra.
  move => i gt Hall2 Hnth.
  inversion Hall2; subst; clear Hall2.
  unfold import_subtyping in H2.
  destruct a, e => //; (try by simpl in H2); remove_bools_options; subst; simpl in *.
  4: { destruct i; simpl in * => //.
       - exists g0; by inversion Hnth; subst.
       - by eapply IHt_imps_mod => //.
  }
  all: by eapply IHt_imps_mod; eauto.
Qed.            

Lemma vt_imps_globals_typing s v_imps t_imps gt (k: nat):
  List.Forall2 (external_typing s) v_imps t_imps ->
  List.nth_error (closed_ext_t_globals t_imps) k = Some gt ->
  exists gn, List.nth_error (ext_globals v_imps) k = Some gn /\
          external_typing s (EV_global gn) (CET_global gt).
Proof.
  move => HForall2 Htl.
  eapply vt_imps_globals_lookup in Htl as [n [gn [Hvl [Hnth Ht]]]] => //; eauto.
  eapply Forall2_lookup in HForall2; eauto.
  destruct HForall2 as [y [Htl'' HR']].
  exists gn.
  by simplify_multieq.
Qed.

Lemma init_value_typing: forall C closed hs s f bes v t,
  reduce_trans (hs, s, f, (to_e_list bes)) (hs, s, f, [::$V v]) ->
  const_exprs C bes ->
  be_typing C bes (Tf nil [::t]) ->
  canonical_registry_valid s.(s_types) ->
  registered_function_references s ->
  close_t_context C = Some closed ->
  C.(tc_defined_types) = f.(f_inst).(inst_defined_types) ->
  (forall n addr, List.nth_error f.(f_inst).(inst_funcs) n = Some addr ->
             (addr < N.of_nat (length s.(s_funcs)))%N) ->
  (forall gidx v t, sglob_val s f.(f_inst) gidx = Some v ->
               lookup_N C.(tc_globals) gidx = Some t ->
                value_typing s f.(f_inst).(inst_defined_types) v t.(tg_t)) ->
  value_typing s f.(f_inst).(inst_defined_types) v t.
Proof.
  move => C closed hs s f bes v t Hreduce Hconst Hbet Registry Registered
    Closed Names Hsfunc Hsglobtype.
  by eapply extended_init_value_typing; eauto.
Qed.

Lemma closed_import_globals_lookup registry actual expected index gt :
  List.Forall2 (closed_import_subtyping registry) actual expected ->
  List.nth_error (closed_ext_t_globals expected) index = Some gt ->
  exists gt',
    List.nth_error (closed_ext_t_globals actual) index = Some gt' /\
    closed_value_matchesb registry gt'.(tg_t) gt.(tg_t).
Proof.
  move: actual index.
  induction expected as [|e expected IH]; move => [|a actual] index Hall Lookup;
    inversion Hall; subst; clear Hall; try by destruct index.
  unfold closed_import_subtyping in H2.
  destruct a, e => //; simpl in H2; remove_bools_options;
    cbn [closed_ext_t_globals pmap] in Lookup |- *.
  all: try by eapply IH; eauto.
  destruct index as [|index].
  - injection Lookup as <-. eexists; split; [reflexivity|eassumption].
  - by eapply IH; eauto.
Qed.

Lemma imported_global_value_typing s s' f v_imps t_imps t_imps_mod added_globals added_addrs :
  store_typing s ->
  store_extension s s' ->
  List.Forall2 (external_typing s) v_imps t_imps ->
  canonical_registry_valid s'.(s_types) ->
  List.Forall2 (closed_import_subtyping s'.(s_types)) t_imps t_imps_mod ->
  s'.(s_globals) = s.(s_globals) ++ added_globals ->
  f.(f_inst).(inst_globals) = ext_globals v_imps ++ added_addrs ->
  forall idx v gt, sglob_val s' f.(f_inst) idx = Some v ->
    lookup_N (closed_ext_t_globals t_imps_mod) idx = Some gt ->
    closed_value_typing s' v gt.(tg_t).
Proof.
  move => HST Hext Himps Registry Hsub Hgs Hinst idx v gt Hget Hlookup.
  destruct (closed_import_globals_lookup Hsub Hlookup) as [gt' [Hnthsub Match]].
  eapply vt_imps_globals_typing in Hnthsub as [addr [Haddr Htext]]; eauto.
  unfold external_typing, ext_typing, ext_global_typing in Htext.
  destruct (lookup_N (s_globals s) addr) as [gi|] eqn:Hgi => //.
  injection Htext as Descriptor.
  unfold sglob_val, sglob, sglob_ind in Hget.
  rewrite Hinst /lookup_N in Hget.
  rewrite List.nth_error_app1 in Hget; last by apply nth_error_Some_length in Haddr.
  rewrite Haddr Hgs in Hget.
  unfold lookup_N in Hgi.
  rewrite List.nth_error_app1 in Hget; last by apply nth_error_Some_length in Hgi.
  rewrite Hgi /= in Hget.
  injection Hget as <-.
  destruct HST as [_ Hcomponents].
  have Hglobals : List.Forall
      (fun x => exists t, globalinst_typing s x = Some t) (s_globals s).
  { destruct s; exact (proj1 (proj2 (proj2 (proj2 Hcomponents)))). }
  eapply Forall_lookup in Hglobals as [gtype Htyped]; eauto.
  unfold globalinst_typing in Htyped.
  destruct gi as [descriptor value]. simpl in *.
  remove_bools_options; subst.
  change (closed_operand_typing s' value (CO_value (tg_t gt))).
  eapply operand_subtyping_acceptance with (actual := CO_value (tg_t gtype)).
  - exact Registry.
  - change (closed_value_typing s' value (tg_t gtype)).
    by eapply closed_value_typing_store_extension; eauto.
  - by apply csv_match.
Qed.

End Host.
