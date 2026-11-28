(* Properties of the MAIN binary/checker/semantics/interpreter cast path.
   Reference: Core 3.0 d7aada502455b3d9176ca4cbe48be4724d511d2a,
   valid/instructions.rst and exec/instructions.rst, ref.test/ref.cast.
   Null annotations are normalized to their own hierarchy's bottom; no
   canonical identity is inferred from expanded source signatures. *)
From Wasm Require Import typing gc_declaration_typing gc_declaration_typing_properties
  gc_type_context binary_format_parser binary_format_printer gc_types.
From Stdlib Require Import List Bool NArith.
Import ListNotations.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Lemma cast_reference_idempotent ref :
  cast_reference (cast_reference ref) = cast_reference ref.
Proof. destruct ref; try reflexivity. destruct h; reflexivity. Qed.

Lemma cast_reference_preserves_nonnull ref :
  (forall heap, ref <> VAL_ref_null heap) -> cast_reference ref = ref.
Proof. destruct ref; try reflexivity. intro Nonnull. exfalso. apply (Nonnull h). reflexivity. Qed.

Lemma cast_reference_preserves_null_hierarchy heap :
  source_heap_top nil heap =
    source_heap_top nil
      (match cast_reference (VAL_ref_null heap) with
       | VAL_ref_null lowered => lowered
       | _ => heap
       end).
Proof. destruct heap; reflexivity. Qed.

(* Declarative canonical matching, not an assumed execution result. *)
Definition reference_cast_matches s inst ref target : Prop :=
  exists actual expected,
    typeof_closed_value s (VAL_ref (cast_reference ref)) = Some actual /\
    close_value_type (inst_defined_types inst) 0 (T_ref target) = Some expected /\
    closed_value_validb (s_types s) actual = true /\
    closed_value_validb (s_types s) expected = true /\
    closed_value_matches (s_types s) actual expected.

Theorem reference_cast_checker_correct s inst ref target :
  canonical_registry_valid (s_types s) ->
  (source_value_typing s inst (VAL_ref (cast_reference ref)) (T_ref target) = true
    <-> reference_cast_matches s inst ref target).
Proof.
  intro Registry.
  unfold source_value_typing, value_typing, closed_value_typing,
    reference_cast_matches.
  destruct (close_value_type (inst_defined_types inst) 0 (T_ref target))
    as [expected|] eqn:Expected.
  - destruct (typeof_closed_value s (VAL_ref (cast_reference ref)))
      as [actual|] eqn:Actual.
    + rewrite !andb_true_iff.
      rewrite (closed_value_matchesb_correct _ _ _ (proj1 (proj2 Registry))).
      split.
      * intros [[ValidActual ValidExpected] Matching].
        exists actual, expected. auto.
      * intros [actual' [expected' [A [E Rest]]]].
        inversion A; inversion E; subst. tauto.
    + split; [discriminate|].
      intros [actual [expected' [Impossible Rest]]]. discriminate.
  - split; [discriminate|].
    intros [actual [expected [A [Impossible Rest]]]]. discriminate.
Qed.

End Host.

Lemma ref_test_abstract_binary_roundtrip nullable heap :
  run_parse_be (binary_of_be
    (BI_ref_test (Ref_type nullable (shared_heap_of_abstract heap)))) =
  Some (BI_ref_test (Ref_type nullable (shared_heap_of_abstract heap))).
Proof. destruct nullable, heap; vm_compute; reflexivity. Qed.

Lemma ref_cast_abstract_binary_roundtrip nullable heap :
  run_parse_be (binary_of_be
    (BI_ref_cast (Ref_type nullable (shared_heap_of_abstract heap)))) =
  Some (BI_ref_cast (Ref_type nullable (shared_heap_of_abstract heap))).
Proof. destruct nullable, heap; vm_compute; reflexivity. Qed.

Example cast_index_boundary_binary_roundtrips :
  List.Forall
    (fun instruction => run_parse_be (binary_of_be instruction) = Some instruction)
    (List.concat (List.map
      (fun index =>
        [BI_ref_test (Ref_type false (HT_type index));
         BI_ref_test (Ref_type true (HT_type index));
         BI_ref_cast (Ref_type false (HT_type index));
         BI_ref_cast (Ref_type true (HT_type index))])
      [0%N; 63%N; 64%N; 127%N; 128%N; 4294967295%N])).
Proof.
  cbn [List.map List.concat List.app].
  repeat (apply Forall_cons; [vm_compute; reflexivity|]).
  constructor.
Qed.

Example ref_test_reject_trailing_opcode :
  run_parse_be [Byte.xfb; Byte.x14; Byte.x6c; Byte.x01] = None.
Proof. vm_compute. reflexivity. Qed.

Example ref_cast_reject_signed_index_overflow :
  run_parse_be [Byte.xfb; Byte.x16; Byte.x80; Byte.x80; Byte.x80; Byte.x80; Byte.x10] = None.
Proof. vm_compute. reflexivity. Qed.
