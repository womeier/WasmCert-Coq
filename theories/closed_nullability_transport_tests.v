(** Proper source nullability subtypes transport to closed operands, not
    equality of source signatures or local-index/runtime-identity casts. *)
From Stdlib Require Import List.
From Wasm Require Import typing typing_inversion.
Import ListNotations.

Example source_funcref_nullability_is_proper :
  values_subtyping [T_ref (Ref_type false HT_func)]
    [T_ref (Ref_type true HT_func)] = true /\
  [T_ref (Ref_type false HT_func)] <> [T_ref (Ref_type true HT_func)].
Proof. split; [reflexivity |discriminate]. Qed.

Example source_funcref_nullability_transports :
  closed_stack_results_subtyping nil
    [CO_value (CV_ref false (CH_abstract HT_func))]
    [CO_value (CV_ref true (CH_abstract HT_func))].
Proof.
  apply (closable_source_subtyping_transport nil
    (names := nil)
    (closed := [CV_ref false (CH_abstract HT_func)])
    (actual := [T_ref (Ref_type false HT_func)])
    (expected := [T_ref (Ref_type true HT_func)])).
  - reflexivity.
  - reflexivity.
Qed.
