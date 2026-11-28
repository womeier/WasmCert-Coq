(* Lemmas and Tactics for dealing with subtypings *)

From Wasm Require Export operations subtyping properties.
From Wasm Require Import gc_function_subtyping_properties
  gc_declaration_typing gc_declaration_typing_properties gc_type_context_properties.
From mathcomp Require Import ssreflect ssrfun ssrnat ssrbool eqtype seq.

(* see common.v *)
Set SsrOldRewriteGoalsOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Final Abstract_heap_sub and Ref_sub, restricted only by the exception
    hierarchy, on the SHARED heap/reference descriptors. *)
Inductive exception_heap_matches : heap_type -> heap_type -> Prop :=
| ehm_exn : exception_heap_matches HT_exn HT_exn
| ehm_noexn : exception_heap_matches HT_noexn HT_noexn
| ehm_noexn_exn : exception_heap_matches HT_noexn HT_exn.

Definition exception_reference_matches (r1 r2: reference_type) : Prop :=
  exception_heap_matches (ref_heap r1) (ref_heap r2) /\
  (ref_nullable r1 = false \/ ref_nullable r2 = true).

Lemma exception_heap_subtyping_spec h1 h2 :
  reflect (exception_heap_matches h1 h2) (exception_heap_subtyping h1 h2).
Proof.
  destruct h1, h2 => /=; constructor; try constructor;
    by move => H; inversion H.
Qed.

Lemma exception_reference_subtyping_spec r1 r2 :
  reflect (exception_reference_matches r1 r2)
    (exception_reference_subtyping r1 r2).
Proof.
  apply: (iffP andP).
  - move => [Hheap Hnullable]; split.
    + by apply/exception_heap_subtyping_spec.
    + move/orP: Hnullable => [Hnonnullable|Hnullable].
      * left; by move/negP: Hnonnullable; case: (ref_nullable r1).
      * by right.
  - move => [Hheap [Hnonnullable|Hnullable]]; split;
      try by apply/exception_heap_subtyping_spec.
    + by rewrite Hnonnullable.
    + by rewrite Hnullable orbT.
Qed.

Lemma exception_reference_subtyping_refl r :
  exception_heap (ref_heap r) -> exception_reference_subtyping r r.
Proof.
  destruct r as [n h]; destruct h => //; by destruct n.
Qed.

Lemma reference_type_match_exception_spec C r1 r2 :
  exception_heap (ref_heap r1) ->
  reflect (exception_reference_matches r1 r2)
    (reference_type_match C r1 r2).
Proof.
  move => Hkind.
  rewrite /reference_type_match /reference_subtyping.
  case Heq: (r1 == r2).
  - move/eqP: Heq => <-.
    rewrite (exception_reference_subtyping_refl Hkind).
    constructor; apply/exception_reference_subtyping_spec.
    by apply exception_reference_subtyping_refl.
  - exact (exception_reference_subtyping_spec r1 r2).
Qed.

Lemma exception_reference_subtyping_domain r1 r2 :
  exception_reference_subtyping r1 r2 ->
  exception_heap (ref_heap r1) && exception_heap (ref_heap r2).
Proof.
  destruct r1 as [n1 h1], r2 as [n2 h2].
  by destruct h1, h2 => /=; unfold exception_reference_subtyping => /=.
Qed.

Lemma exception_reference_subtyping_trans r1 r2 r3 :
  exception_reference_subtyping r1 r2 ->
  exception_reference_subtyping r2 r3 ->
  exception_reference_subtyping r1 r3.
Proof.
  destruct r1 as [n1 h1], r2 as [n2 h2], r3 as [n3 h3].
  unfold exception_reference_subtyping => /=.
  move => H12 H23.
  destruct h1, h2; simpl in H12 => //;
    destruct h3; simpl in H23 => //; by destruct n1, n2, n3.
Qed.

Lemma reference_subtyping_trans r1 r2 r3 :
  reference_subtyping r1 r2 ->
  reference_subtyping r2 r3 ->
  reference_subtyping r1 r3.
Proof.
  unfold reference_subtyping.
  move/orP => [/eqP ->|H12]; first done.
  move/orP => [/eqP <-|H23]; first by rewrite H12 orbT.
  by rewrite (exception_reference_subtyping_trans H12 H23) orbT.
Qed.

Lemma value_subtyping_ref r1 r2 :
  value_subtyping (T_ref r1) (T_ref r2) = reference_subtyping r1 r2.
Proof.
  have Heq: (T_ref r1 == T_ref r2) = (r1 == r2).
  { apply/idP/idP => /eqP H; apply/eqP; by congruence. }
  have Hbot: (T_ref r1 == T_bot) = false.
  { apply Bool.not_true_is_false; move/eqP => H; discriminate H. }
  by rewrite /value_subtyping /reference_subtyping Heq Hbot orbF.
Qed.

Lemma value_subtyping_ref_inv r t :
  T_ref r <t: t ->
  exists r', t = T_ref r' /\ reference_subtyping r r'.
Proof.
  destruct t => /=; try (by unfold value_subtyping; simpl).
  rewrite value_subtyping_ref.
  by move => H; eexists; split; eauto.
Qed.

Lemma reference_subtyping_from_exception r1 r2 :
  exception_heap (ref_heap r1) ->
  reference_subtyping r1 r2 ->
  exception_heap (ref_heap r2).
Proof.
  move => Hkind /orP [/eqP <-|Hsub]; first exact Hkind.
  by move/andP: (exception_reference_subtyping_domain Hsub) => [_ Htarget].
Qed.

Lemma reference_subtyping_to_exception r1 r2 :
  exception_heap (ref_heap r2) ->
  reference_subtyping r1 r2 ->
  exception_heap (ref_heap r1).
Proof.
  move => Hkind /orP [/eqP ->|Hsub]; first exact Hkind.
  by move/andP: (exception_reference_subtyping_domain Hsub) => [Hsource _].
Qed.

Lemma reference_subtyping_from_nonexception r1 r2 :
  exception_heap (ref_heap r1) = false ->
  reference_subtyping r1 r2 -> r1 = r2.
Proof.
  move => Hkind /orP [/eqP Heq|Hsub]; first exact Heq.
  have Hdomain := exception_reference_subtyping_domain Hsub.
  by rewrite Hkind in Hdomain.
Qed.

Lemma reference_subtyping_to_nonexception r1 r2 :
  exception_heap (ref_heap r2) = false ->
  reference_subtyping r1 r2 -> r1 = r2.
Proof.
  move => Hkind /orP [/eqP Heq|Hsub]; first exact Heq.
  have Hdomain := exception_reference_subtyping_domain Hsub.
  by rewrite Hkind andbF in Hdomain.
Qed.

Lemma value_subtyping_bot t : T_bot <t: t.
Proof. by rewrite /value_subtyping eq_refl orbT. Qed.

Lemma value_subtyping_cases t1 t2 :
  t1 <t: t2 ->
  t1 = t2 \/ t1 = T_bot \/
  exists r1 r2, t1 = T_ref r1 /\ t2 = T_ref r2 /\
    exception_reference_subtyping r1 r2.
Proof.
  move/orP => [/orP [/eqP Heq|/eqP Hbot]|Hreference]; first by left.
  - by right; left.
  - right; right; destruct t1, t2 => //; by do 2 eexists; eauto.
Qed.

Lemma value_subtyping_eq: forall t,
    t <t: t.
Proof.
  move => t.
  unfold value_subtyping => /=.
  rewrite eq_refl.
  by lias.
Qed.

Lemma value_subtyping_trans: forall t1 t2 t3,
    t1 <t: t2 ->
    t2 <t: t3 ->
    t1 <t: t3.
Proof.
  move => t1 t2 t3 H12 H23.
  move/orP: H12 => [/orP [/eqP ->|/eqP ->]|Href]; first done.
  - by rewrite /value_subtyping eq_refl orbT.
  - destruct t1, t2 => //.
    destruct (value_subtyping_ref_inv H23) as [r3 [-> Hr3]].
    rewrite value_subtyping_ref /reference_subtyping.
    move/orP: Hr3 => [/eqP <-|Hr3]; first by rewrite Href orbT.
    by rewrite (exception_reference_subtyping_trans Href Hr3) orbT.
Qed.

Lemma values_subtyping_eq: forall ts,
    ts <ts: ts.
Proof.
  induction ts => //=.
  by rewrite value_subtyping_eq.
Qed.

Lemma values_subtyping_size: forall ts1 ts2,
    ts1 <ts: ts2 ->
    size ts1 = size ts2.
Proof.
  move => ts1 ts2 Hsub.
  by apply all2_size in Hsub.
Qed.

Lemma values_subtyping_trans: forall ts1 ts2 ts3,
    ts1 <ts: ts2 ->
    ts2 <ts: ts3 ->
    ts1 <ts: ts3.
Proof.
  induction ts1 as [ | x ts1]; destruct ts2 as [ | y ts2] => //; destruct ts3 as [ | z ts3] => //=; move => Hs1 Hs2; remove_bools_options.
  by erewrite value_subtyping_trans; eauto.
Qed.

Lemma values_subtyping_cat_trans: forall ts1 ts2 ts3 ts4,
    ts1 <ts: ts2 ->
    (ts2 ++ ts3) <ts: ts4 ->
    (ts1 ++ ts3) <ts: ts4.                        
Proof.
  induction ts1 as [ | x ts1]; destruct ts2 as [ | y ts2]; destruct ts4 as [ | z ts4] => //=.
  move => Hsub1 Hsub2; remove_bools_options.
  by erewrite value_subtyping_trans; eauto.
Qed.

Lemma values_subtyping_cat: forall tx1 tx2 ty1 ty2,
  size tx1 = size ty1 ->  
  (tx1 ++ tx2) <ts: (ty1 ++ ty2) = (tx1 <ts: ty1) && (tx2 <ts: ty2).
Proof.
  move => tx1 tx2 ty1 ty2 Hsize.
  unfold values_subtyping.
  by rewrite all2_cat => //.
Qed.

Lemma values_subtyping_cat': forall tx1 tx2 ty1 ty2,
  (tx1 <ts: ty1) ->
  (tx2 <ts: ty2) ->
  (tx1 ++ tx2) <ts: (ty1 ++ ty2).
Proof.
  intros.
  unfold values_subtyping in *.
  rewrite all2_cat => //; first by lias.
  by apply all2_size in H.
Qed.

Lemma values_subtyping_rev: forall ts1 ts2,
    ts1 <ts: ts2 ->
    rev ts1 <ts: rev ts2.
Proof.
  move => ts1 ts2 Hsub.
  by apply all2_rev.
Qed.

Lemma values_subtyping_split1: forall ts ts1 ts2,
    ts <ts: (ts1 ++ ts2) ->
    ((take (size ts1) ts) <ts: ts1) && ((drop (size ts1) ts) <ts: ts2).
Proof.
  move => ts ts1 ts2; unfold values_subtyping.
  by apply all2_split1.
Qed.

Lemma values_subtyping_split2: forall ts ts1 ts2,
    (ts1 ++ ts2) <ts: ts ->
    (ts1 <ts: (take (size ts1) ts)) && (ts2 <ts: (drop (size ts1) ts)).
Proof.
  move => ts ts1 ts2; unfold values_subtyping.
  by apply all2_split2.
Qed.

Lemma values_subtyping_split: forall ts1 ts2 n,
    n <= size ts1 ->
    (ts1 <ts: ts2) ->
    ((take n ts1) <ts: (take n ts2)) /\
    ((drop n ts1) <ts: (drop n ts2)).
Proof.
  move => ts1 ts2 n Hbound Hsub.
  rewrite - (cat_take_drop n ts1) in Hsub.
  apply values_subtyping_split2 in Hsub; remove_bools_options.
  rewrite size_takel in H => //.
  by rewrite size_takel in H0.
Qed.

Lemma func_subtyping_eq: forall tf,
    tf <tf: tf.
Proof.
  move => [??] => /=; by repeat rewrite values_subtyping_eq.
Qed.

Lemma func_subtyping_trans: forall tf1 tf2 tf3,
    tf1 <tf: tf2 ->
    tf2 <tf: tf3 ->
    tf1 <tf: tf3.
Proof.
  move => [tx1 ty1] [tx2 ty2] [tx3 ty3] => /= /andP [Hsubx21 Hsuby21] /andP [Hsubx32 Hsuby32].
  rewrite (@values_subtyping_trans _ tx2); eauto.
  by rewrite (@values_subtyping_trans _ ty2); eauto.
Qed.

Lemma instr_subtyping_eq: forall tf,
    tf <ti: tf.
Proof.
  move => [ts1 ts2].
  unfold instr_subtyping.
  exists nil, nil, ts1, ts2; repeat split => //; by apply values_subtyping_eq.
Qed.

Lemma instr_subtyping_trans: forall tf1 tf2 tf3,
    tf1 <ti: tf2 ->
    tf2 <ti: tf3 ->
    tf1 <ti: tf3.
Proof.
  move => [tx1 ty1] [tx2 ty2] [tx3 ty3].
  unfold instr_subtyping.
  move => [ts1 [ts1' [tsubx12 [tsuby12 [-> [-> [Hsub1 [Hsubx1 Hsuby1]]]]]]]].
  move => [ts2 [ts2' [tsubx23 [tsuby23 [-> [-> [Hsub2 [Hsubx2 Hsuby2]]]]]]]].
  apply values_subtyping_split1 in Hsubx2.
  apply values_subtyping_split2 in Hsuby2.
  remove_bools_options.
  (* Slightly difficult -- draw it out on paper *)
  exists (ts2 ++ (take (size ts1) tsubx23)), (ts2' ++ (take (size ts1') tsuby23)), (drop (size ts1) tsubx23), (drop (size ts1') tsuby23); repeat rewrite -catA cat_take_drop.
  repeat split => //; try by eapply values_subtyping_trans; eauto.
  rewrite values_subtyping_cat => //; last by apply values_subtyping_size.
  rewrite Hsub2 => /=.
  by (do 2 (eapply values_subtyping_trans; eauto)).
Qed.

(* All the subtyping relations are preorders *)
#[global]
Instance value_sub_preorder: RelationClasses.PreOrder value_subtyping.
Proof.
  constructor.
  - move => x. by apply value_subtyping_eq.
  - move => ???. by apply value_subtyping_trans.
Qed.

#[global]
Instance values_sub_preorder: RelationClasses.PreOrder values_subtyping.
Proof.
  constructor.
  - move => x. by apply values_subtyping_eq.
  - move => ???. by apply values_subtyping_trans.
Qed.

#[global]
Instance func_sub_preorder: RelationClasses.PreOrder func_subtyping.
Proof.
  constructor.
  - move => x. by apply func_subtyping_eq.
  - move => ???. by apply func_subtyping_trans.
Qed.

#[global]
Instance instr_sub_preorder: RelationClasses.PreOrder instr_subtyping.
Proof.
  constructor.
  - move => x. by apply instr_subtyping_eq.
  - move => x y z. by apply instr_subtyping_trans.
Qed.

Lemma values_subtyping_cat_suffix: forall ts1 ts2 ts3 ts4 tx ty n,
    ts1 ++ ts2 = ts3 ++ ts4 ->
    (tx <ts: ts2) ->
    (drop n ts4 <ts: ty) ->
    size tx = size ty ->
    tx <ts: ty.
Proof.
  intros ??????? Hcat Hsubs1 Hsubs2 Hsize.
  rewrite - (cat_take_drop n ts4) catA in Hcat.
  apply concat_cancel_last_n in Hcat; last first.
  { apply values_subtyping_size in Hsubs1, Hsubs2.
    by lias.
  }
  remove_bools_options; subst.
  by eapply values_subtyping_trans; eauto.
Qed.

(* Any subtyping relation with a non-bot type on the LHS reduces to an equality
as of Wasm 2.0.
*)
Lemma num_subtyping: forall tn t,
    (T_num tn <t: t) ->
    t = T_num tn.
Proof.
  by intros; unfold value_subtyping in *; remove_bools_options.
Qed.

Lemma vec_subtyping: forall tn t,
    (T_vec tn <t: t) ->
    t = T_vec tn.
Proof.
  by intros; unfold value_subtyping in *; remove_bools_options.
Qed.

Lemma ref_subtyping: forall tn t,
    exception_heap (ref_heap tn) = false ->
    (T_ref tn <t: t) ->
    t = T_ref tn.
Proof.
  move => tn t Hlegacy Hsub.
  destruct (value_subtyping_ref_inv Hsub) as [r [-> Href]].
  move/orP: Href => [/eqP ->|Hexn]; first reflexivity.
  have Hdom := exception_reference_subtyping_domain Hexn.
  by rewrite Hlegacy in Hdom.
Qed.

Lemma value_values_subtyping: forall t1 t2,
    t1 <t: t2 = [::t1] <ts: [::t2].
Proof.
  intros.
  by unfold values_subtyping => /=; lias.
Qed.

(* It is generally a really bad idea to unfold instruction subtyping definition due to its complexity. Instead, it is much better to prove lemmas for any use cases. *)
Lemma instr_subtyping_empty_impl: forall ts1 ts2,
    ts1 <ts: ts2 ->
    (Tf nil nil <ti: Tf ts1 ts2).
Proof.
  intros.
  exists ts1, ts2, nil, nil.
  by repeat rewrite cats0.
Qed.

Lemma instr_subtyping_empty_impl': forall ts1 ts2,
    (Tf nil nil <ti: Tf ts1 ts2) -> 
    ts1 <ts: ts2.
Proof.
  intros.
  unfold instr_subtyping in H.
  destruct H as [ts [ts' [sub1 [sub2 [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  destruct sub1, sub2 => //.
  by repeat rewrite cats0.
Qed.

Lemma instr_subtyping_empty1_impl: forall ts ts1 ts2,
    ((ts1 ++ ts) <ts: ts2) ->
    (Tf nil ts <ti: Tf ts1 ts2).
Proof.
  intros.
  apply values_subtyping_split2 in H; remove_bools_options.
  exists ts1, (take (size ts1) ts2), nil, (drop (size ts1) ts2).
  rewrite cats0.
  repeat split => //.
  by rewrite cat_take_drop.
Qed.

Lemma instr_subtyping_empty1_impl': forall ts ts1 ts2,
    (Tf nil ts <ti: Tf ts1 ts2) ->
    ((ts1 ++ ts) <ts: ts2).
Proof.
  intros.
  unfold instr_subtyping in H.
  destruct H as [ts0 [ts' [sub1 [sub2 [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  destruct sub1 => //.
  rewrite cats0.
  rewrite values_subtyping_cat; first by lias.
  by apply all2_size in Hsub1.
Qed.

Lemma values_subtyping_weaken: forall ts1 ts2 ts,
    (ts1 <ts: ts2) ->
    ((ts ++ ts1) <ts: (ts ++ ts2)).
Proof.
  intros.
  rewrite values_subtyping_cat => //.
  rewrite H.
  by rewrite values_subtyping_eq.
Qed.

Lemma values_subtyping_take: forall ts1 ts2 n,
    (ts1 <ts: ts2) ->
    (take n ts1 <ts: take n ts2).
Proof.
  intros.
  unfold values_subtyping.
  by rewrite all2_take.
Qed.

Lemma values_subtyping_drop: forall ts1 ts2 n,
    (ts1 <ts: ts2) ->
    (drop n ts1 <ts: drop n ts2).
Proof.
  intros.
  unfold values_subtyping.
  by rewrite all2_drop.
Qed.

Lemma instr_subtyping_weaken: forall ts1 ts2 ts3 ts4 ts,
    (Tf ts1 ts2 <ti: Tf ts3 ts4) ->
    (Tf ts1 ts2 <ti: Tf (ts ++ ts3) (ts ++ ts4)).
Proof.
  intros; unfold instr_subtyping in *.
  destruct H as [ts0 [ts' [sub1 [sub2 [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  exists (ts ++ ts0), (ts ++ ts'), sub1, sub2; repeat split => //; try by rewrite catA.
  by apply values_subtyping_weaken.
Qed.

Lemma instr_subtyping_weaken1: forall tx1 ty1 tx2 ty2 ts,
    ((Tf tx1 ty1) <ti: (Tf tx2 ty2)) ->
    (tx1 <ts: ts) ->
    ((Tf ts ty1) <ti: (Tf tx2 ty2)).
Proof.
  intros.
  unfold instr_subtyping in *.
  destruct H as [ts0 [ts' [ts1_s [ts2_s [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  exists ts0, ts', ts1_s, ts2_s.
  repeat split => //; by eapply values_subtyping_trans; eauto.
Qed.

Lemma instr_subtyping_weaken2: forall tx1 ty1 tx2 ty2 ts,
    ((Tf tx1 ty1) <ti: (Tf tx2 ty2)) ->
    (ty2 <ts: ts) ->
    ((Tf tx1 ty1) <ti: (Tf tx2 ts)).
Proof.
  intros ?????? Hsub.
  unfold instr_subtyping in *.
  destruct H as [ts0 [ts' [ts1_s [ts2_s [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  apply values_subtyping_split2 in Hsub; remove_bools_options.
  exists ts0, (take (size ts') ts), ts1_s, (drop (size ts') ts); rewrite cat_take_drop.
  repeat split => //; by eapply values_subtyping_trans; eauto.
Qed.

Lemma instr_subtyping_strengthen1: forall tx1 ty1 tx2 ty2 ts,
    ((Tf tx1 ty1) <ti: (Tf tx2 ty2)) ->
    (ts <ts: ty1) ->
    ((Tf tx1 ts) <ti: (Tf tx2 ty2)).
Proof.
  intros.
  unfold instr_subtyping in *.
  destruct H as [ts0 [ts' [ts1_s [ts2_s [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  exists ts0, ts', ts1_s, ts2_s.
  repeat split => //; by eapply values_subtyping_trans; eauto.
Qed.

Lemma instr_subtyping_strengthen2: forall tx1 ty1 tx2 ty2 ts,
    ((Tf tx1 ty1) <ti: (Tf tx2 ty2)) ->
    (ts <ts: tx2) ->
    ((Tf tx1 ty1) <ti: (Tf ts ty2)).
Proof.
  intros ?????? Hsub.
  unfold instr_subtyping in *.
  destruct H as [ts0 [ts' [ts1_s [ts2_s [-> [-> [Hsub1 [Hsub2 Hsub3]]]]]]]].
  apply values_subtyping_split1 in Hsub; remove_bools_options.
  exists (take (size ts0) ts), ts', (drop (size ts0) ts), ts2_s; rewrite cat_take_drop.
  repeat split => //; by eapply values_subtyping_trans; eauto.
Qed.

  
(* Trying to resolve subtyping goals in a non-breaking way. A different tactic is provided below that performs more destructive unfolds on instr and func subtyping relations. *)
Ltac resolve_subtyping :=
  repeat match goal with
  (* Simple cleaning and rewriting *)
  | H: is_true ?b |-
      context [ ?b ] =>
      rewrite H => /=
  | H: is_true true |- _ => clear H
  | H: ?x = ?x |- _ => clear H
  | H: is_true (_ && true) |- _ => move/andP in H; destruct H as [H _]
  | |- context [_ && true] => rewrite Bool.andb_true_r

  (* Instruction subtyping with nils *)
  | |- (Tf nil nil <ti: Tf ?ts1 ?ts2) =>
    apply instr_subtyping_empty_impl
  | H: Tf nil nil <ti: Tf ?ts1 ?ts2 |- _ =>
     apply instr_subtyping_empty_impl' in H
  | |- Tf nil ?ts1 <ti: Tf nil ?ts2 =>
      apply instr_subtyping_empty1_impl; rewrite cat0s
  | |- Tf ?ins ?outs1 <ti: Tf ?ins ?outs2 =>
      apply instr_subtyping_weaken2 with (ty2 := outs1);
        first apply instr_subtyping_eq

  (* Resolving top-level types. Need to be changed when a supremum type is introduced in future proposals *)
  | H: is_true (reference_subtyping ?r1 ?r2) |-
      context [T_ref ?r1 <t: T_ref ?r2] =>
      rewrite value_subtyping_ref H => /=
  | H: is_true (T_num ?t <t: ?t') |- _ =>
    apply num_subtyping in H => //; subst
  | H: is_true (T_vec ?t <t: ?t') |- _ =>
    apply vec_subtyping in H => //; subst
  | H: is_true (T_ref ?t <t: ?t') |- _ =>
    let r := fresh "reference" in
    let Heq := fresh "Hreference" in
    let Hsub := fresh "Hreference_sub" in
    destruct (value_subtyping_ref_inv H) as [r [Heq Hsub]];
      clear H; try subst t'

  | H: T_num ?t1 = T_num ?t2 |- _ =>
    inversion H; subst; clear H
                                
  | H: T_vec ?t1 = T_vec ?t2 |- _ =>
    inversion H; subst; clear H
                                
  | H: T_ref ?t1 = T_ref ?t2 |- _ =>
    inversion H; subst; clear H

  (* subtyping of empty *)
  | H: is_true (?ts <ts: nil) |- _ =>
      destruct ts => //; clear H
  | H: is_true (nil <ts: ?ts) |- _ =>
      destruct ts => //; clear H

  (* subtyping of take/drop *)
  | H: is_true (?ts1 <ts: ?t2) |-
      context [ take ?n ?ts1 <ts: take ?n ?ts2 ] =>
      rewrite (values_subtyping_take n H) => //
                                              
  | H: is_true (?ts1 <ts: ?t2) |-
      context [ drop ?n ?ts1 <ts: drop ?n ?ts2 ] =>
      rewrite (values_subtyping_drop n H) => //
                        
  (* singleton list subtyping *)
  | |- context [ [::?t1] <ts: [::?t2] ] =>
      rewrite -value_values_subtyping
  | H: is_true ([::?t1] <ts: [::?t2]) |- _ =>
      rewrite - value_values_subtyping in H
      
  (* Reflexivity *)
  | |- context [ ?t <t: ?t ] =>
      rewrite value_subtyping_eq => //
                                     
  | |- context [ ?ts <ts: ?ts ] =>
    rewrite values_subtyping_eq => //
  | |- context [(?ts1 ++ ?ts2) <ts: (?ts1 ++ ?ts2')] =>
      erewrite values_subtyping_cat; (try reflexivity); eauto => //
  | _: is_true (?ts1 <ts: ?ts1') |-
      context [(?ts1 ++ ?ts2) <ts: (?ts1' ++ ?ts2')] =>
      erewrite values_subtyping_cat; eauto => //; last by apply values_subtyping_size
  | _: is_true (?ts1 <ts: ?ts2),
    _: is_true ((?ts2 ++ ?ts3) <ts: ?ts4) |-
       context [ (?ts1 ++ ?ts3) <ts: ?ts4 ] =>
      erewrite values_subtyping_cat_trans; try by eauto
                                                    
  | |- context [ ?tf <tf: ?tf ] =>
      rewrite func_subtyping_eq => //
                                    
  | |- context [ ?tf <ti: ?tf ] =>
    try by apply instr_subtyping_eq => //
                                     
  | |- (Tf nil nil) <ti: (Tf ?ts0 ?ts0) =>
    exists ts0, ts0, nil, nil; repeat split; repeat rewrite cats0 => //
  | |- (Tf nil ?ts) <ti: (Tf ?ts0 (?ts0 ++ ?ts)) =>
    exists ts0, ts0, nil, ts; repeat split; repeat rewrite cats0 => //
  | |- (Tf ?ts nil) <ti: (Tf (?ts0 ++ ?ts) ?ts0) =>
    exists ts0, ts0, ts, nil; repeat split; repeat rewrite cats0 => //
  | |- (Tf ?ts1 ?ts2) <ti: (Tf (?ts0 ++ ?ts1) (?ts0 ++ ?ts2)) =>
    exists ts0, ts0, ts1, ts2; repeat split; repeat rewrite cats0 => //

  (* transitivities, up to a chain of length 3 *)
  | H1: is_true (?a <t: ?b),
    H2: is_true (?b <t: ?c) |-
      context [ ?a <t: ?c ] =>
      rewrite (value_subtyping_trans H1 H2) => /=
  | H1: is_true (?a <t: ?b),
    H2: is_true (?b <t: ?c),
    H3: is_true (?c <t: ?d) |-
      context [ ?a <t: ?d ] =>
      rewrite (value_subtyping_trans (values_subtyping_trans H1 H2) H3) => /=
                                                                             
  | H1: is_true (?a <ts: ?b),
    H2: is_true (?b <ts: ?c) |-
      context [ ?a <ts: ?c ] =>
      rewrite (values_subtyping_trans H1 H2) => /=
  | H1: is_true (?a <ts: ?b),
    H2: is_true (?b <ts: ?c),
    H3: is_true (?c <ts: ?d) |-
      context [ ?a <ts: ?d ] =>
      rewrite (values_subtyping_trans (values_subtyping_trans H1 H2) H3) => /=
                                                                             
  | H1: (?a <ti: ?b),
    H2: (?b <ti: ?c) |-
      context [ ?a <ti: ?c ] =>
      apply (instr_subtyping_trans H1 H2) => /=
  | H1: (?a <ti: ?b),
    H2: (?b <ti: ?c),
    H3: (?c <ti: ?d) |-
      context [ ?a <ti: ?d ] =>
      apply (instr_subtyping_trans (instr_subtyping_trans H1 H2) H3) => /=

  (* Certain composite implications *)
  | H1: is_true (?ts1 <ts: take ?n ?ts2),
    H2: is_true (?ts2 <ts: ?ts3) |-
        context [?ts1 <ts: take ?n ?ts3] =>
    rewrite (values_subtyping_trans H1 (values_subtyping_take n H2))
  | H1: is_true (?ts1 <ts: drop ?n ?ts2),
    H2: is_true (?ts2 <ts: ?ts3) |-
        context [?ts1 <ts: drop ?n ?ts3] =>
    rewrite (values_subtyping_trans H1 (values_subtyping_drop n H2))
      
  (* proving singleton list subtyping *)
  | H: is_true (?t1 <t: ?t2) |-
      context [[::?t1] <ts: [::?t2]] =>
      rewrite - (value_values_subtyping t1 t2)
              
  | H: is_true (?t1 <t: ?t2) |-
      context [is_true ([::?t1] <ts: [::?t2])] =>
      rewrite - (value_values_subtyping t1 t2)

  (* Strengthening and weakening *)
  | H: is_true (?t1 <t: ?t2) |-
      (Tf [::?t2] _ <ti: Tf [::?t1] _) =>
      apply instr_subtyping_weaken1 with (tx1 := [::t1]) => //
  | H: is_true (?t1 <t: ?t2) |-
      (Tf _ [::?t1] <ti: Tf _ [::?t2]) =>
      apply instr_subtyping_strengthen1 with (ty1 := [::t2]) => //
                                                            
  | H: is_true (?ts1 <ts: ?ts2) |-
      (Tf ?ts2 _ <ti: Tf ?ts1 _) =>
      apply instr_subtyping_weaken1 with (tx1 := ts1) => // 
  | H: is_true (?ts1 <ts: ?ts2) |-
      (Tf _ ?ts1 <ti: Tf _ ?ts2) =>
      apply instr_subtyping_strengthen1 with (ty1 := ts2) => //

  (* cat *)
  | H1: is_true (?ts1 <ts: ?ts2),
    H2: is_true (?ts1' <ts: ?ts2') |-
      context [(?ts1 ++ ?ts1') <ts: (?ts2 ++ ?ts2')] =>
      rewrite (values_subtyping_cat' H1 H2)
              
  (* reverse *)
  | H: is_true (?ts1 <ts: ?ts2) |-
      context [(rev ?ts1) <ts: (rev ?ts2)] =>
      rewrite (values_subtyping_rev H)
              
  | _ => try by []
  end.

Ltac extract_premise :=
  repeat match goal with
  | H: ?x = ?x -> _ |- _ =>
    specialize (H erefl)
  | H: forall x, ?x0 = x -> _ |- _ =>
    try specialize (H _ erefl)
  | H: forall x, [::?x0] = [::x] -> _ |- _ =>
    try specialize (H _ erefl)
  | H: forall x, [:: ?c ?x0] = [:: ?c x] -> _ |- _ =>
    try specialize (H _ erefl)
  | H: forall x y, [:: ?c ?x0 ?y0] = [:: ?c y x] -> _ |- _ =>
    try specialize (H _ _ erefl)
  | H: forall x y, [:: ?c ?x0 ?y0] = [:: ?c x y] -> _ |- _ =>
    try specialize (H _ _ erefl)
  | H: forall t ts, ?ts0 ++ [::?t0] = ts ++ [::t] -> _ |- _ =>
    try specialize (H _ _ erefl)
  | H: forall x y z, [:: ?c ?x0 ?y0 ?z0] = [:: ?c z y x] -> _ |- _ =>
    try specialize (H _ _ _ erefl)
  | H: forall x y, (Tf ?x0 ?y0) = (Tf y x) -> _ |- _ =>
    try specialize (H _ _ erefl)
  | H: forall x y, (Tf ?x0 ?y0) = (Tf x y) -> _ |- _ =>
    try specialize (H _ _ erefl)
  | H: exists t, ?P |- _ =>
    let extr := fresh "extr" in
    let Hextr := fresh "Hextr" in  
    destruct H as [extr Hextr]
  | H: ?P /\ ?Q |- _ =>
    let Hconjl := fresh "Hconjl" in  
    let Hconjr := fresh "Hconjr" in  
    destruct H as [Hconjl Hconjr]
  | _ => (repeat rewrite -> cats0 in * ); (repeat rewrite -> cat0s in * ); resolve_subtyping; subst
    end.

(* Only use this tactic if desperate *)
Ltac simplify_subtyping :=
  repeat match goal with
  (* Structural splits of values_typing *)
  | H: is_true (?ts <ts: (?ts1 ++ ?ts2)) |- _ =>
    let Hsubs1 := fresh "Hsubs1" in
    let Hsubs2 := fresh "Hsubs2" in
    apply values_subtyping_split1 in H; move/andP in H; destruct H as [Hsubs1 Hsubs2] => //
  | H: is_true ((?ts1 ++ ?ts2) <ts: ?ts) |- _ =>
    let Hsubs1 := fresh "Hsubs1" in
    let Hsubs2 := fresh "Hsubs2" in
    apply values_subtyping_split2 in H; move/andP in H; destruct H as [Hsubs1 Hsubs2] => //
  | _ => (* real desperation mode *)
        unfold instr_subtyping, func_subtyping in *; resolve_subtyping => //; remove_bools_options => //; extract_premise; subst => //; extract_listn; subst => //; simpl in *; remove_bools_options; subst => //
  end.

(* Auxiliary lemmas for composing types only knowing a principal type. In 1.0 the subtypings are simple concatenations, which made things a lot easier. *)
Lemma instr_subtyping_compose_le: forall tx0 ty0 ty0' tz0 tx ty tz,
    ((Tf tx0 ty0) <ti: (Tf tx ty)) ->
    ((Tf ty0' tz0) <ti: (Tf ty tz)) ->
    size ty0 <= size ty0' ->
    ((Tf ((take (size ty0' - size ty0) ty0') ++ tx0) tz0) <ti: (Tf tx tz)) /\ (ty0 <ts: drop (size ty0' - size ty0) ty0').
Proof.
  intros ??????? Hsubi1 Hsubi2 Hsize.
  simplify_subtyping.
  specialize (values_subtyping_size Hconjl2) as Hsize'.
  apply values_subtyping_split with (n := size ty0' - size ty0) in Hconjl2 as [Hsubs1 Hsubs2]; last by lias.
  rewrite - (cat_take_drop (size ty0' - size ty0) extr1) catA in Hconjl.
  specialize (values_subtyping_size Hconjr1) as Hsize''.
  apply concat_cancel_last_n in Hconjl => //; remove_bools_options; subst; last by rewrite size_drop; lias.
  simplify_subtyping; split => //.
  exists (take (size extr) extr3), extr0, (drop (size extr) extr3 ++ extr5), extr2.
  repeat split; resolve_subtyping => //.
  - by rewrite catA cat_take_drop.
  - rewrite values_subtyping_cat; first by resolve_subtyping.
    apply values_subtyping_size in Hsubs3.
    rewrite Hsubs3.
    repeat rewrite size_takel; by lias.
Qed.

Lemma instr_subtyping_compose_ge: forall tx0 ty0 ty0' tz0 tx ty tz,
    ((Tf tx0 ty0) <ti: (Tf tx ty)) ->
    ((Tf ty0' tz0) <ti: (Tf ty tz)) ->
    size ty0' <= size ty0 ->
    ((Tf tx0 ((take (size ty0 - size ty0') ty0) ++ tz0)) <ti: (Tf tx tz)) /\ (drop (size ty0 - size ty0') ty0 <ts: ty0').
Proof.
  intros ??????? Hsubi1 Hsubi2 Hsize.
  simplify_subtyping.
  specialize (values_subtyping_size Hconjr1) as Hsize'.
  apply values_subtyping_split with (n := size ty0 - size ty0') in Hconjr1 as [Hsubs1 Hsubs2]; last by lias.
  rewrite - (cat_take_drop (size ty0 - size ty0') extr6) catA in Hconjl.
  specialize (values_subtyping_size Hconjl2) as Hsize''.
  apply concat_cancel_last_n in Hconjl => //; remove_bools_options; subst; last by rewrite size_drop; lias.
  simplify_subtyping; split => //.
  exists extr3, (take (size extr4) extr0), extr5, (drop (size extr4) extr0 ++ extr2).
  repeat split; resolve_subtyping => //.
  - by rewrite catA cat_take_drop.
  - rewrite values_subtyping_cat; first by resolve_subtyping.
    apply values_subtyping_size in Hsubs3.
    rewrite - Hsubs3.
    repeat rewrite size_takel; by lias.
Qed.

(* A few special cases *)
Lemma instr_subtyping_compose_eq: forall tx0 ty0 ty0' tz0 tx ty tz,
    ((Tf tx0 ty0) <ti: (Tf tx ty)) ->
    ((Tf ty0' tz0) <ti: (Tf ty tz)) ->
    size ty0 = size ty0' ->
    ((Tf tx0 tz0) <ti: (Tf tx tz)) /\ (ty0 <ts: ty0').
Proof.
  intros ??????? Hsubi1 Hsubi2 Hsize.
  specialize (instr_subtyping_compose_le Hsubi1 Hsubi2) as Hsub.
  rewrite Hsize subnn take0 drop0 in Hsub.
  apply Hsub; by lias.
Qed.

Lemma instr_subtyping_compose_nil1: forall tx0 ty0 tz0 tx ty tz,
    ((Tf tx0 nil) <ti: (Tf tx ty)) ->
    ((Tf ty0 tz0) <ti: (Tf ty tz)) ->
    (Tf (ty0 ++ tx0) tz0) <ti: (Tf tx tz).
Proof.
  intros ?????? Hsubi1 Hsubi2.
  specialize (instr_subtyping_compose_le Hsubi1 Hsubi2) as Hsub.
  destruct Hsub as [Hsub _] => //.
  uapply Hsub; do 2 f_equal => /=.
  by rewrite subn0 take_size.
Qed.

Lemma instr_subtyping_compose_nil2: forall tx0 ty0 tz0 tx ty tz,
    ((Tf tx0 ty0) <ti: (Tf tx ty)) ->
    ((Tf nil tz0) <ti: (Tf ty tz)) ->
    (Tf tx0 (ty0 ++ tz0)) <ti: (Tf tx tz).
Proof.
  intros ?????? Hsubi1 Hsubi2.
  specialize (instr_subtyping_compose_ge Hsubi1 Hsubi2) as Hsub.
  destruct Hsub as [Hsub _] => //.
  uapply Hsub; do 2 f_equal => /=.
  by rewrite subn0 take_size.
Qed.

Lemma instr_subtyping_size_bound: forall ts1 ts2 ts3 ts4,
    (Tf ts1 ts2 <ti: Tf ts3 ts4) ->
    size ts1 <= size ts3 /\ size ts2 <= size ts4.
Proof.
  intros.
  simplify_subtyping.
  apply values_subtyping_size in Hconjl2.
  apply values_subtyping_size in Hconjr0.
  repeat rewrite size_cat.
  by lias.
Qed.

Lemma instr_subtyping_size_exact: forall ts1 ts2 ts3 ts4,
    (Tf ts1 ts2 <ti: Tf ts3 ts4) ->
    size ts1 + size ts4 = size ts2 + size ts3.
Proof.
  intros.
  simplify_subtyping.
  apply values_subtyping_size in Hconjl1.
  apply values_subtyping_size in Hconjl2.
  apply values_subtyping_size in Hconjr0.
  repeat rewrite size_cat.
  by lias.
Qed.

Lemma instr_subtyping_consumed_rev_prefix: forall ts1 ts2 ts3 ts4,
    (Tf ts1 ts2 <ti: Tf ts3 ts4) ->
    exists ts_prefix, rev ts3 = (ts_prefix ++ (drop (size ts1) (rev ts3))) /\
              (ts_prefix <ts: rev ts1).
Proof.
  move => ts1 ts2 ts3 ts4 Htisub.
  exists (take (size ts1) (rev ts3)); split; first by rewrite cat_take_drop.
  simplify_subtyping.
  rewrite rev_cat.
  rewrite take_size_cat; last by rewrite size_rev; apply values_subtyping_size in Hconjl2.
  by apply all2_rev.
Qed.

Lemma instr_subtyping_produced_suffix: forall ts1 ts2 ts3 ts4,
    (Tf ts1 ts2 <ti: Tf ts3 ts4) ->
    exists ts_suffix, ts4 = ((take (size ts4 - size ts2) ts4) ++ ts_suffix) /\
              (ts2 <ts: ts_suffix).
Proof.
  move => ts1 ts2 ts3 ts4 Htisub.
  exists (drop (size ts4 - size ts2) ts4); split; first by rewrite cat_take_drop.
  simplify_subtyping.
  rewrite drop_size_cat => //.
  rewrite size_cat.
  rewrite (values_subtyping_size Hconjr0).
  by lias.
Qed.

Lemma instr_subtyping_suffix_prod_cons: forall ts1 ts2 ts3 ts4 ts5 ts6 ts ts',
    Tf ts1 ts <ti: Tf ts2 ts3 ->
    Tf (ts4 ++ ts') ts5 <ti: Tf ts3 ts6 ->
    size ts = size ts' ->
    ts <ts: ts'.                     
Proof.
  intros ???????? Hsub1 Hsub2 Hlen.
  simplify_subtyping.
  by eapply values_subtyping_cat_suffix; eauto.
Qed.

(*
Given a subtype of (tx -> ty) and a subtype of (ty -> tz),
try to figure out the relations that have to be satisfied by the subtypes and
simplify for premises.
*)
Ltac unify_principal :=
  repeat match goal with
  | H1: (Tf ?ts1 ?ts2) <ti: (Tf ?tx ?ty),
    H2: (Tf ?ts3 ?ts4) <ti: (Tf ?ty ?tz) |- _ =>
    let Hprincipal := fresh "Hprincipal" in  
    let Hsub := fresh "Hsub" in
    match ts2 with
    | nil => specialize (instr_subtyping_compose_nil1 H1 H2) as Hprincipal; clear H1 H2
    | _ =>
        match ts3 with
        | nil => specialize (instr_subtyping_compose_nil2 H1 H2) as Hprincipal
        | _ =>
            is_cons_chain ts2;
            let len2 := constr:(size ts2) in
            let len2 := eval simpl in len2 in
            match goal with
            | _ =>
                is_cons_chain ts3;
                let len3 := constr:(size ts3) in
                let len3 := eval simpl in len3 in
                let cmp := constr:(Nat.compare len2 len3) in
                let cmp := eval simpl in cmp in
                match cmp with
                | Lt => specialize (instr_subtyping_compose_le H1 H2) as [Hprincipal Hsub] => //  
                | Eq => specialize (instr_subtyping_compose_eq H1 H2) as [Hprincipal Hsub] => //
                | Gt => specialize (instr_subtyping_compose_ge H1 H2) as [Hprincipal Hsub] => //
                end
             | _ => specialize (instr_subtyping_compose_le H1 H2) as [Hprincipal Hsub] => //
            end
        end; clear H1 H2
    | _ => idtac
    end; try (move: Hprincipal; rewrite (lock instr_subtyping) /= -lock; move => Hprincipal)
  | |- is_true (size _ <= size _) =>
    try by repeat rewrite size_cat; lias
  end.

Section Host.

Context {hfc: host_function_class} `{memory: BlockUpdateMemory}.
  
Lemma value_typing_ref_impl: forall s names v t,
  value_typing s names (VAL_ref v) t ->
  exists tref, t = T_ref tref.
Proof.
  move => s names v t Hvt.
  destruct t as [n|w|r|]; try by exists r.
  all: destruct v as [heap|address|address|exception|payload]; try destruct heap;
    unfold value_typing, closed_value_typing,
      typeof_closed_value, typeof_closed_ref in Hvt;
    simpl in Hvt; remove_bools_options; done.
Qed.

Lemma value_num_principal_typing: forall s names v,
    value_typing s names (VAL_num v) (T_num (typeof_num v)).
Proof.
  move => s names v.
  by destruct v.
Qed.

Lemma value_num_expected s names number expected :
  value_typing s names (VAL_num number) expected ->
  expected = T_num (typeof_num number).
Proof.
  destruct expected as [n|w|ref|]; unfold value_typing, closed_value_typing;
    simpl.
  - destruct n, number; simpl; intro H; try discriminate; reflexivity.
  - destruct number; simpl; discriminate.
  - destruct (gc_type_context.close_heap_type names BinNums.N0 (ref_heap ref));
      simpl; intro H; rewrite ?andbF in H; discriminate.
  - discriminate.
Qed.

Lemma value_vec_expected s names vector expected :
  value_typing s names (VAL_vec vector) expected ->
  expected = T_vec (typeof_vec vector).
Proof.
  destruct expected as [n|w|ref|]; unfold value_typing, closed_value_typing;
    simpl.
  - destruct vector; simpl; discriminate.
  - destruct w, vector; intro H; reflexivity.
  - destruct (gc_type_context.close_heap_type names BinNums.N0 (ref_heap ref));
      simpl; intro H; rewrite ?andbF in H; discriminate.
  - discriminate.
Qed.

Lemma value_vec_principal_typing: forall s names v,
    value_typing s names (VAL_vec v) (T_vec (typeof_vec v)).
Proof.
  move => s names v.
  by destruct v.
Qed.

Lemma value_typing_trans: forall s names v t t',
    value_typing s names v t ->
    t <t: t' ->
    value_typing s names v t'.
Proof.
  move => s names v t t' Hvaltype Hsub.
  unfold value_subtyping in Hsub.
  move/orP in Hsub. destruct Hsub as [Identity|Exception].
  - move/orP in Identity; destruct Identity as [Same|Bottom].
    + by move/eqP in Same; subst.
    + move/eqP in Bottom; subst t.
      by unfold value_typing in Hvaltype.
  - destruct t as [| |[n1 h1]|], t' as [| |[n2 h2]|] => //.
    unfold exception_reference_subtyping, exception_heap_subtyping in Exception.
    destruct h1, h2; simpl in Exception; try discriminate;
      destruct n1, n2; simpl in Exception; try discriminate.
    all: unfold value_typing in *; simpl in *.
    all: unfold closed_value_typing in *.
    all: destruct (typeof_closed_value s v) as [actual|] eqn:Actual; simpl in *;
      try discriminate.
    all: move/andP in Hvaltype; destruct Hvaltype as [Valid Matching].
    all: apply/andP; split; [exact Valid |].
    all: destruct actual as [number|vector|nullable heap]; simpl in Matching;
      try discriminate.
    all: destruct heap as [abstract|use]; simpl in Matching.
    all: try (destruct abstract; destruct nullable; simpl in *; assumption).
    all: destruct use as [index|id]; simpl in Matching; try discriminate.
    all: cbn [closed_value_matchesb closed_heap_matchesb] in *.
    all: destruct (defined_heap_kind (s_types s) id) as [kind|] eqn:Kind;
      simpl in *; rewrite ?Kind; rewrite ?andbF in Matching; try discriminate.
    all: destruct kind; destruct nullable; simpl in *; assumption.
Qed.

Lemma value_ref_principal_typing s names ref source principal :
  canonical_registry_super_wf s.(s_types) ->
  gc_type_context.close_value_type names BinNums.N0 (T_ref source) = Some principal ->
  typeof_closed_value s (VAL_ref ref) = Some principal ->
  closed_value_validb s.(s_types) principal = true ->
  value_typing s names (VAL_ref ref) (T_ref source).
Proof.
  move => WF Closed Principal Valid.
  unfold value_typing, closed_value_typing.
  rewrite Closed Principal Valid /=.
  apply (proj2 (closed_value_matchesb_correct _ _ _ WF)).
  apply closed_value_matches_refl_valid.
  by apply (proj1 (closed_value_validb_correct _ _)).
Qed.

Lemma values_typing_trans: forall s names vs ts1 ts2,
    values_typing s names vs ts1 ->
    ts1 <ts: ts2 ->
    values_typing s names vs ts2.
Proof.
   intros s names vs ts1 ts2 Hvt Hsub.
  unfold values_typing in *.
  apply all2_spec; first by apply values_subtyping_size in Hsub; apply all2_size in Hvt; lias.
  move => n v vt Hnth1 Hnth2.
  eapply all2_nth_impl in Hvt; eauto.
  destruct Hvt as [vt' [Hnth3 Hvt']].
  eapply all2_projection in Hsub; eauto.
  by eapply value_typing_trans; eauto.
Qed.

Lemma values_typing_transport s actual_names expected_names vs actual_types expected_types :
  canonical_registry_valid (s_types s) ->
  source_results_matchb (s_types s) actual_names expected_names actual_types expected_types ->
  values_typing s actual_names vs actual_types ->
  values_typing s expected_names vs expected_types.
Proof.
  move => Valid.
  move: vs expected_types.
  induction actual_types as [|actual actual_types IH];
    move => vs expected_types Match Typed;
    destruct vs as [|value vs], expected_types as [|expected expected_types];
    simpl in *; try done.
  unfold source_results_matchb in Match; simpl in Match.
  move/andP in Match. destruct Match as [Head Tail].
  move/andP in Typed. destruct Typed as [Value Values].
  apply/andP; split; last exact (IH _ _ Tail Values).
  unfold source_value_matchesb in Head.
  unfold value_typing in Value |- *.
  destruct (gc_type_context.close_value_type actual_names BinNums.N0 actual)
    as [a|] eqn:A; last discriminate.
  destruct (gc_type_context.close_value_type expected_names BinNums.N0 expected)
    as [b|] eqn:B; last discriminate.
  remove_bools_options.
  by eapply closed_value_typing_subsumption; eauto.
Qed.

Lemma source_results_matchb_length registry actual_names expected_names actual expected :
  source_results_matchb registry actual_names expected_names actual expected ->
  length actual = length expected.
Proof.
  unfold source_results_matchb. move: expected.
  induction actual; destruct expected; simpl; try discriminate; first reflexivity.
  move/andP => [_ Tail]. f_equal. by apply IHactual.
Qed.

(* Lemma for eliminating subtypes *)
Lemma operand_subtyping: forall s names ops ops0 vts ts1 ts2 ts',
  values_typing s names (rev (ops ++ ops0)) vts ->
  (Tf ts1 ts2 <ti: Tf vts ts') ->
  size ops = size ts1 ->
  values_typing s names ops (rev ts1).
Proof.
  move => s names ops ops0 vts ts1 ts2 ts' Hvt Hsub Hsize.
  apply values_typing_rev in Hvt.
  apply instr_subtyping_consumed_rev_prefix in Hsub as [ts_prefix [Heqrev Hsub]].
  rewrite Heqrev in Hvt.
  unfold values_typing in Hvt.
  rewrite all2_cat in Hvt; remove_bools_options; first by eapply values_typing_trans; eauto.
  apply values_subtyping_size in Hsub.
  by rewrite size_rev in Hsub; lias.
Qed.

Lemma operand_subtyping_suffix1: forall s names v1 ops0 vts ts0 t1 ts2 ts',
  values_typing s names (rev (v1 :: ops0)) vts ->
  (Tf (ts0 ++ [::t1]) ts2 <ti: Tf vts ts') ->
  values_typing s names [::v1] [::t1].
Proof.
  intros ????????? Hvt Hsub.
  apply values_typing_rev in Hvt.
  apply instr_subtyping_consumed_rev_prefix in Hsub as [ts_prefix [Heqrev Hsub]].
  rewrite Heqrev in Hvt.
  unfold values_typing in Hvt.
  rewrite rev_cat in Hsub.
  destruct ts_prefix as [|t ?] => //.
  simpl in *; remove_bools_options.
  by erewrite value_typing_trans; eauto.
Qed.

End Host.

Ltac resolve_value_principal_typing :=
  repeat match goal with
  | |- is_true (value_typing ?s ?names (VAL_num ?v) ?t) =>
      solve [apply value_num_principal_typing]
  | |- is_true (value_typing ?s ?names (VAL_vec ?v) ?t) =>
      solve [apply value_vec_principal_typing]
  | |- is_true (value_typing ?s ?names (VAL_ref ?v) ?t) =>
      solve [eapply value_ref_principal_typing; eauto]
  | H: is_true (value_typing ?s ?names ?v ?t),
      Hsub: is_true (?t <t: ?t') |-
       context [value_typing ?s ?names ?v ?t'] =>
      erewrite (value_typing_trans H Hsub); eauto => //=
  end.

(* Given a value type, destruct it and the subcases as well. *)
Ltac destruct_value_type t :=
  destruct t as [ [ | | | ] | [] | [nullable h] | ].

(* DESTRUCT ALL VALUE TYPES TO THE OBLIVION *)
Ltac total_destruction :=
  repeat match goal with
    | v: value_type |- _ =>
        destruct_value_type v => //=
    end.

Section Lattice_properties.

  Lemma t_inf_self t : t_inf t t = t.
  Proof. by rewrite /t_inf eq_refl. Qed.

  Lemma t_sup_self t : t_sup t t = Some t.
  Proof. by rewrite /t_sup eq_refl; case: (t == T_bot). Qed.

  Lemma t_inf_ref_strict r1 r2 r3 :
    reference_subtyping r3 r1 ->
    reference_subtyping r3 r2 ->
    T_ref r3 <t: t_inf (T_ref r1) (T_ref r2).
  Proof.
    move => H31 H32.
    case Hkind: (exception_heap (ref_heap r3)).
    - have Hd1 := reference_subtyping_from_exception Hkind H31.
      have Hd2 := reference_subtyping_from_exception Hkind H32.
      destruct r1 as [b1 h1], r2 as [b2 h2], r3 as [b3 h3].
      simpl in Hkind, Hd1, Hd2.
      destruct h1; simpl in Hd1 => //;
        destruct h2; simpl in Hd2 => //;
        destruct h3; simpl in Hkind => //;
        destruct b1, b2, b3; vm_compute in *; congruence.
    - have Hr1 := reference_subtyping_from_nonexception Hkind H31.
      have Hr2 := reference_subtyping_from_nonexception Hkind H32.
      rewrite -Hr1 -Hr2.
      rewrite t_inf_self; apply value_subtyping_eq.
  Qed.

  Lemma t_sup_ref_strict r1 r2 r3 :
    reference_subtyping r1 r3 ->
    reference_subtyping r2 r3 ->
    exists sup, t_sup (T_ref r1) (T_ref r2) = Some sup /\
      sup <t: T_ref r3.
  Proof.
    move => H13 H23.
    case Hkind: (exception_heap (ref_heap r3)).
    - have Hd1 := reference_subtyping_to_exception Hkind H13.
      have Hd2 := reference_subtyping_to_exception Hkind H23.
      destruct r1 as [b1 h1], r2 as [b2 h2], r3 as [b3 h3].
      simpl in Hkind, Hd1, Hd2.
      destruct h1; simpl in Hd1 => //;
        destruct h2; simpl in Hd2 => //;
        destruct h3; simpl in Hkind => //;
        destruct b1, b2, b3; vm_compute in *; try discriminate;
        by eexists; split.
    - have -> := reference_subtyping_to_nonexception Hkind H13.
      have -> := reference_subtyping_to_nonexception Hkind H23.
      exists (T_ref r3); split; [apply t_sup_self | apply value_subtyping_eq].
  Qed.
  
  (* Properties of inf and sup *)
  Lemma t_inf_comm t1 t2:
    t_inf t1 t2 = t_inf t2 t1.
  Proof.
    unfold t_inf.
    destruct (t1 == t2) eqn:E.
    - move/eqP in E; subst. by rewrite eq_refl.
    - rewrite eq_sym E.
      destruct t1 as [n1|v1|[b1 h1]|], t2 as [n2|v2|[b2 h2]|] => //.
      by destruct h1, h2, b1, b2.
  Qed.
  
  Lemma t_inf_sub t1 t2 tinf:
    tinf = t_inf t1 t2 ->
    tinf <t: t1.
  Proof.
    move => ->. unfold t_inf.
    destruct (t1 == t2).
    - apply value_subtyping_eq.
    - destruct t1 as [n1|v1|[b1 h1]|], t2 as [n2|v2|[b2 h2]|];
        try apply value_subtyping_bot.
      by destruct h1, h2, b1, b2.
  Qed.

  Lemma t_inf_strict t1 t2 t3:
    t3 <t: t1 ->
    t3 <t: t2 ->
    t3 <t: t_inf t1 t2.
  Proof.
    move => H1 H2.
    destruct t3 as [n|v|r|]; last apply value_subtyping_bot.
    - apply num_subtyping in H1, H2; subst.
      rewrite t_inf_self; apply value_subtyping_eq.
    - apply vec_subtyping in H1, H2; subst.
      rewrite t_inf_self; apply value_subtyping_eq.
    - destruct (value_subtyping_ref_inv H1) as [r1 [-> Hr1]].
      destruct (value_subtyping_ref_inv H2) as [r2 [-> Hr2]].
      by apply t_inf_ref_strict.
  Qed.
  
  Lemma t_sup_comm t1 t2:
    t_sup t1 t2 = t_sup t2 t1.
  Proof.
    unfold t_sup.
    destruct (t1 == T_bot) eqn:E1; destruct (t2 == T_bot) eqn:E2.
    - move/eqP in E1; move/eqP in E2; subst. reflexivity.
    - move/eqP in E1; subst. reflexivity.
    - move/eqP in E2; subst. reflexivity.
    - destruct (t1 == t2) eqn:E.
      + move/eqP in E; subst. by rewrite eq_refl.
      + rewrite eq_sym E.
        destruct t1 as [n1|v1|[b1 h1]|], t2 as [n2|v2|[b2 h2]|] => //.
        by destruct h1, h2, b1, b2.
  Qed.
  
  Lemma t_sup_sub t1 t2 tsup:
    t_sup t1 t2 = Some tsup ->
    t1 <t: tsup.
  Proof.
    unfold t_sup; move => H.
    case E1: (t1 == T_bot) in H; first by move/eqP: E1 => ->; injection H as <-; apply value_subtyping_bot.
    case E2: (t2 == T_bot) in H; first by injection H as <-; apply value_subtyping_eq.
    case E: (t1 == t2) in H; first by injection H as <-; apply value_subtyping_eq.
    destruct t1 as [n1|v1|[b1 h1]|], t2 as [n2|v2|[b2 h2]|] => //.
    destruct h1, h2; simpl in H => //;
      destruct b1, b2; injection H as <-; reflexivity.
  Qed.

  Lemma t_sup_strict t1 t2 t3:
    t1 <t: t3 ->
    t2 <t: t3 ->
    exists tsup, t_sup t1 t2 = Some tsup /\
    tsup <t: t3.
  Proof.
    move => H1 H2.
    case E1: (t1 == T_bot).
    - move/eqP: E1 => ->; exists t2; split; last exact H2.
      reflexivity.
    - case E2: (t2 == T_bot).
      + move/eqP: E2 => ->; exists t1; split; last exact H1.
        by rewrite /t_sup E1 eq_refl.
      + destruct (value_subtyping_cases H1) as [->|[Hbot|[r1 [r3 [-> [-> Hr1]]]]]].
        * destruct (value_subtyping_cases H2) as [->|[Hbot|[r2 [r3 [-> [Heq Hr2]]]]]].
          -- exists t3; split; [apply t_sup_self | apply value_subtyping_eq].
          -- by subst t2; rewrite eq_refl in E2.
          -- subst t3; apply t_sup_ref_strict; last by rewrite /reference_subtyping Hr2 orbT.
             by rewrite /reference_subtyping eq_refl.
        * by subst t1; rewrite eq_refl in E1.
        * destruct (value_subtyping_cases H2) as [->|[Hbot|[r2 [r3' [-> [Heq Hr2]]]]]].
          -- apply t_sup_ref_strict; first by rewrite /reference_subtyping Hr1 orbT.
             by rewrite /reference_subtyping eq_refl.
          -- by subst t2; rewrite eq_refl in E2.
          -- injection Heq as <-; apply t_sup_ref_strict;
               by rewrite /reference_subtyping ?Hr1 ?Hr2 orbT.
  Qed.

  Lemma ts_inf_length ts1 ts2 tsinf:
    ts_inf ts1 ts2 = Some tsinf ->
    length ts1 = length ts2.
  Proof.
    move: ts2; induction ts1; destruct ts2 => //=.
    move => Hlen.
    unfold ts_inf in *.
    remove_bools_options.
    by lias.
  Qed.
  
  Lemma ts_inf_comm ts1 ts2:
    ts_inf ts1 ts2 = ts_inf ts2 ts1.
  Proof.
    move: ts2; induction ts1; destruct ts2 => //=.
    unfold ts_inf.
    unfold ts_inf in IHts1.
    specialize (IHts1 ts2).
    rewrite eq_sym.
    rewrite eq_sym in IHts1.
    destruct (length _ == length _) eqn:Hlen => //=.
    rewrite t_inf_comm.
    do 2 f_equal.
    by injection IHts1.
  Qed.
  
  Lemma ts_inf_sub ts1 ts2 tsinf:
    ts_inf ts1 ts2 = Some tsinf ->
    tsinf <ts: ts1.
  Proof.
    unfold ts_inf.
    destruct (length _ == length _) eqn:Hlen => //=.
    move => [Hmap]; subst.
    move: ts2 Hlen.
    induction ts1; destruct ts2 => //=.
    move => Hlen.
    move/eqP in Hlen; injection Hlen as Hlen.
    specialize (IHts1 ts2).
    rewrite Hlen eq_refl in IHts1.
    specialize (IHts1 Logic.eq_refl).
    apply/andP; split => //.
    by eapply t_inf_sub; eauto.
  Qed.

  Lemma ts_inf_exists ts1 ts2 ts3:
    ts3 <ts: ts1 ->
    ts3 <ts: ts2 ->
    exists tsinf, ts_inf ts1 ts2 = Some tsinf.
  Proof.
    move : ts2 ts3.
    induction ts1; destruct ts2, ts3 => //=; intros; remove_bools_options.
    - by exists nil => //.
    - specialize (IHts1 ts2 ts3 H2 H1) as [tsinf Hinfeq].
      exists ((t_inf a v) :: tsinf) => /=.
      unfold ts_inf in * => /=.
      remove_bools_options.
      move/eqP in Hif.
      by rewrite Hif eq_refl.
  Qed.

  Lemma ts_inf_strict ts1 ts2 ts3 tsinf:
    ts3 <ts: ts1 ->
    ts3 <ts: ts2 ->
    ts_inf ts1 ts2 = Some tsinf ->
    ts3 <ts: tsinf.
  Proof.
    move : ts2 ts3 tsinf.
    induction ts1; destruct ts2, ts3, tsinf => //=; intros; unfold ts_inf in *; remove_bools_options.
    move/eqP in Hif; simpl in Hif; injection Hif as Hif.
    apply/andP; split; first by apply t_inf_strict.
    eapply (IHts1 ts2 ts3); eauto.
    by rewrite Hif eq_refl.
  Qed.
    
End Lattice_properties.
