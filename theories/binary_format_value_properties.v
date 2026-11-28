(** Byte grammars for full production source value/reference syntax.
    Source indices are not canonical runtime identities. *)
From Stdlib Require Import List Strings.Byte NArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import datatypes binary_format_parser binary_format_printer
  binary_parser_combinator_properties binary_format_parser_properties binary_locals_properties
  binary_locals_printer_properties gc_types gc_binary gc_binary_parser_properties.
From Wasm Require Import binary_format_source_value_properties.
Close Scope N_scope.

Definition reference_type_encoding := declaration_reference_encoding.

Definition value_type_encoding bs t := concrete_valtype_prefix bs t nil.

Lemma reference_value_type_encoding bs rt :
  reference_type_encoding bs rt -> value_type_encoding bs (T_ref rt).
Proof.
  intro Encoding. unfold value_type_encoding.
  rewrite <-(app_nil_r bs) at 1. apply valtype_source.
  right; right; exists rt; auto.
Qed.

Definition heap_type_encoding := declaration_heap_encoding.

Lemma parse_heap_type_sound n :
  parser_sound (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    heap_type_encoding.
Proof.
  apply parse_declaration_heap_sound.
Qed.

Lemma parse_heap_type_complete n :
  parser_complete (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    heap_type_encoding.
Proof.
  apply parse_declaration_heap_complete.
Qed.

Lemma concrete_valtype_suffix bs t rest :
  concrete_valtype_prefix bs t nil ->
  concrete_valtype_prefix (bs ++ rest) t rest.
Proof.
  intro E.
  destruct (concrete_valtype_source _ _ _ E) as [bytes [Bytes Encoding]].
  rewrite app_nil_r in Bytes. subst bs.
  now apply valtype_source.
Qed.

Lemma concrete_valtype_consumed input t rest :
  concrete_valtype_prefix input t rest ->
  exists bs, input = bs ++ rest /\ value_type_encoding bs t.
Proof.
  intro E.
  destruct (concrete_valtype_source _ _ _ E) as [bytes [Bytes Encoding]].
  exists bytes; split; [exact Bytes|].
  unfold value_type_encoding. rewrite <- (app_nil_r bytes) at 1.
  now apply valtype_source.
Qed.

Lemma parse_value_type_sound n :
  parser_sound (parse_value_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    value_type_encoding.
Proof.
  intros m bound input s Run.
  apply concrete_valtype_consumed.
  apply (parse_concrete_valtype_sound n m input
    (Success.value s) (output_bytes s) bound).
  rewrite Run. reflexivity.
Qed.

Lemma parse_value_type_complete n :
  parser_complete (parse_value_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    value_type_encoding.
Proof.
  intros m bound input prefix suffix t Bytes Encoding.
  assert (E : option_map binary_uleb128.observe_reader
    (runParser (parse_value_type :
      Parser (SizedList Byte.byte) Byte.byte option value_type n) bound input) =
    Some (t, suffix)).
  { apply parse_concrete_valtype_prefix.
    change (concrete_valtype_prefix (input_bytes input) t suffix).
    rewrite Bytes. now apply concrete_valtype_suffix. }
  destruct (runParser (parse_value_type :
    Parser (SizedList Byte.byte) Byte.byte option value_type n) bound input)
    as [s|] eqn:Run; [|discriminate].
  exists s. split; [reflexivity |].
  change (Some (Success.value s, output_bytes s) = Some (t, suffix)) in E.
  now inversion E.
Qed.

Lemma binary_of_value_type_encoding t :
  printable_local_type t -> value_type_encoding (binary_of_value_type t) t.
Proof.
  intro E.
  pose proof (printable_local_type_suffix t nil E) as H.
  now rewrite app_nil_r in H.
Qed.

Lemma binary_of_reference_type_encoding rt :
  printable_local_type (T_ref rt) ->
  reference_type_encoding (binary_of_reference_type rt) rt.
Proof.
  apply source_reference_printer.
Qed.

Lemma value_type_encoding_head bs t :
  value_type_encoding bs t ->
  exists b tail, bs = b :: tail /\ (64 <= Byte.to_N b < 128)%N /\ b <> x40.
Proof.
  intro E.
  destruct (concrete_valtype_source _ _ _ E) as [bytes [Bytes Encoding]].
  rewrite app_nil_r in Bytes. subst bs.
  exact (source_value_encoding_head bytes t Encoding).
Qed.

Lemma parse_reference_type_sound n :
  parser_sound (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    reference_type_encoding.
Proof.
  apply parse_declaration_reference_sound.
Qed.

Lemma parse_reference_type_complete n :
  parser_complete (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    reference_type_encoding.
Proof.
  apply parse_declaration_reference_complete.
Qed.
