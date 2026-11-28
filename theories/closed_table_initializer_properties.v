(** Table initializers are checked in their producer's canonical type world. *)
From mathcomp Require Import ssreflect ssrbool eqtype seq.
From Wasm Require Import instantiation_func.
From Stdlib Require Import List.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Definition table_initializer_accepted s f table initial : Prop :=
  exists expected,
    gc_declaration_typing.close_table_type
      f.(f_inst).(inst_defined_types) table.(modtab_type) = Some expected /\
    interp_get_vref s f (module_table_init table) = Some initial /\
    closed_value_typing s (VAL_ref initial)
      (closed_reference_value expected.(tt_elem_type)) = true.

Lemma get_table_init_accepted s f table initial :
  get_table_init s f table = Some initial ->
  table_initializer_accepted s f table initial.
Proof.
  unfold get_table_init.
  destruct (gc_declaration_typing.close_table_type
    (inst_defined_types (f_inst f)) (modtab_type table))
    as [expected|] eqn:Closed => //.
  destruct (interp_get_vref s f (module_table_init table))
    as [value|] eqn:Evaluated => //.
  destruct (closed_value_typing s (VAL_ref value)
    (closed_reference_value (tt_elem_type expected))) eqn:Accepted => //.
  move => [<-]; exists expected; by repeat split.
Qed.

Lemma get_table_init_complete s f table initial :
  table_initializer_accepted s f table initial ->
  get_table_init s f table = Some initial.
Proof.
  move => [expected [Closed [Evaluated Accepted]]].
  by rewrite /get_table_init Closed Evaluated Accepted.
Qed.

Theorem get_table_init_correct s f table initial :
  get_table_init s f table = Some initial <->
  table_initializer_accepted s f table initial.
Proof. split; [apply get_table_init_accepted |apply get_table_init_complete]. Qed.

Theorem get_table_inits_accepted s f tables initials :
  get_table_inits s f tables = Some initials ->
  List.Forall2 (table_initializer_accepted s f) tables initials.
Proof.
  unfold get_table_inits.
  setoid_rewrite <- those_those0.
  move: initials; induction tables as [|table tables IH]; move => initials.
  - cbn [seq.map List.map those0]. move => [<-]; constructor.
  - cbn [seq.map List.map those0].
    destruct (get_table_init s f table) as [initial|] eqn:Head => //.
    destruct (those0 _) as [rest|] eqn:Tail => //.
    move => [<-]; constructor.
    + by apply get_table_init_accepted.
    + apply IH. reflexivity.
Qed.

Theorem get_table_inits_closed_values s f tables initials descriptors :
  get_table_inits s f tables = Some initials ->
  those (map (gc_declaration_typing.close_table_type
    f.(f_inst).(inst_defined_types)) (map modtab_type tables)) = Some descriptors ->
  all2 (fun descriptor initial => closed_value_typing s (VAL_ref initial)
    (closed_reference_value descriptor.(tt_elem_type))) descriptors initials.
Proof.
  move/get_table_inits_accepted => Accepted.
  move: descriptors; induction Accepted; move => descriptors Closed.
  - injection Closed as <-. reflexivity.
  - destruct H as [descriptor [TypeClosed [_ Value]]].
    rewrite -those_those0 in Closed.
    cbn [seq.map List.map those0] in Closed.
    rewrite TypeClosed in Closed.
    destruct (those0 _) as [rest|] eqn:Rest => //.
    injection Closed as <-.
    apply/andP; split; first exact Value.
    apply IHAccepted. by rewrite -those_those0.
Qed.

End Host.
