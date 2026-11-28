(** Source value codecs, below locals, instructions and declarations.
    An HT_type is a bounded module-local index, never a runtime identity. *)
From Stdlib Require Import List Strings.Byte NArith ZArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import datatypes binary_format_parser binary_format_printer
  binary_format_parser_properties binary_parser_combinator_properties
  binary_format_language_properties binary_format_grammar_common
  leb128_properties leb128_printer_properties gc_types gc_binary gc_binary_parser_properties.
Local Notation byte := Byte.byte.

Definition source_legacy_heap_encoding bytes h :=
  exists b abstract, bytes = b :: nil /\ abstract_heap_encoding b abstract /\
    h = shared_heap_of_abstract abstract.

Lemma source_legacy_heap_sound n :
  parser_sound (parse_gc_heap_type (Toks := SizedList byte) (M := option) (n := n))
    source_legacy_heap_encoding.
Proof.
  unfold parse_gc_heap_type.
  eapply parser_sound_map; [apply parse_gc_abstract_heap_sound|].
  intros bs abstract [b [Bytes Encoding]]. exists b, abstract; auto.
Qed.

Lemma source_legacy_heap_complete n :
  parser_complete (parse_gc_heap_type (Toks := SizedList byte) (M := option) (n := n))
    source_legacy_heap_encoding.
Proof.
  intros m bound [input L] prefix suffix ht Bytes [b [abstract [Prefix [Encoding Value]]]].
  change (input = prefix ++ suffix) in Bytes.
  subst prefix input ht. cbn in L. subst m.
  destruct Encoding.
  all: eexists; split; [reflexivity|split; reflexivity].
Qed.

Lemma source_fixed_complete {A} n opcode (expected : A) :
  parser_complete
    (Combinators.cmap expected
      (exact_byte (Toks := SizedList byte) (M := option) (n := n) opcode))
    (fun bytes value => bytes = opcode :: nil /\ value = expected).
Proof.
  unfold Combinators.cmap.
  eapply parser_complete_map; [apply parser_complete_exact_byte|].
  intros bytes value [Bytes Value]. exists opcode; auto.
Qed.

Lemma source_number_sound n :
  parser_sound (parse_number_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs t => bs = binary_of_number_type t :: nil).
Proof.
  unfold parse_number_type.
  do 3 (apply parser_sound_alt; [shelve|]). Unshelve.
  all: eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
  all: intros bs b [Bytes _]; subst; reflexivity.
Qed.

Lemma source_number_complete n :
  parser_complete (parse_number_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs t => bs = binary_of_number_type t :: nil).
Proof.
  intros m bound [input L] prefix suffix t Bytes Encoding.
  change (input = prefix ++ suffix) in Bytes.
  subst prefix input. cbn in L. subst m.
  destruct t.
  all: eexists; split; [reflexivity|split; reflexivity].
Qed.

Definition declaration_abstract_heap_encoding bytes h :=
  source_legacy_heap_encoding bytes h \/
  (bytes = x69 :: nil /\ h = HT_exn) \/
  (bytes = x74 :: nil /\ h = HT_noexn).

Lemma parse_declaration_abstract_heap_sound n :
  parser_sound (parse_source_abstract_heap_type
    (Toks := SizedList byte) (M := option) (n := n))
    declaration_abstract_heap_encoding.
Proof.
  unfold parse_source_abstract_heap_type. apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply source_legacy_heap_sound|].
    intros bs h E; now left.
  - apply parser_sound_alt.
    + eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
      intros bs b [Bytes _]; right; left; auto.
    + eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
      intros bs b [Bytes _]; right; right; auto.
Qed.

Lemma parse_declaration_abstract_heap_complete n :
  parser_complete (parse_source_abstract_heap_type
    (Toks := SizedList byte) (M := option) (n := n))
    declaration_abstract_heap_encoding.
Proof.
  unfold parse_source_abstract_heap_type, declaration_abstract_heap_encoding.
  apply grammar_complete_choice.
  - apply source_legacy_heap_sound.
  - apply source_legacy_heap_complete.
  - apply grammar_complete_choice.
    + eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
      intros bs b [Bytes _]; auto.
    + apply source_fixed_complete.
    + apply source_fixed_complete.
    + intros xs ys t1 t2 a b [-> _] [-> _] E; discriminate.
  - intros xs ys t1 t2 a b [code [abstract [-> [Heap _]]]]
      [[-> _]|[-> _]] E; destruct Heap; discriminate.
Qed.

Lemma declaration_abstract_heap_head bytes h :
  declaration_abstract_heap_encoding bytes h ->
  exists b, bytes = b :: nil /\ (64 <= Byte.to_N b < 128)%N /\
    b <> x63 /\ b <> x64 /\
    b <> x7f /\ b <> x7e /\ b <> x7d /\ b <> x7c /\ b <> x7b.
Proof.
  intros [[b [abstract [-> [Heap _]]]]|[[-> _]|[-> _]]].
  - destruct Heap; eexists; repeat split; try reflexivity; try discriminate; cbn; lia.
  - exists x69; repeat split; try reflexivity; try discriminate; cbn; lia.
  - exists x74; repeat split; try reflexivity; try discriminate; cbn; lia.
Qed.

Definition source_type_index_encoding bs x :=
  signed_leb bs (Z.of_N x) /\
  (x <= 4294967295)%N /\ length bs <= 5.

Lemma parse_declaration_index_sound n :
  parser_sound (parse_heap_typeidx
    (Toks := SizedList byte) (M := option) (n := n)) source_type_index_encoding.
Proof.
  intros m bound input s Run.
  destruct (parse_heap_typeidx_prefix_sound n m bound input s Run)
    as [bs [Bytes Encoding]].
  destruct (parse_heap_typeidx_guards bound input s Run) as [Range Width].
  exists bs; split; [exact Bytes|].
  split; [exact Encoding|]. split; [exact Range|].
  pose proof (@Sized.sized _ _ _ input) as Lin.
  pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as Lout.
  change (length (input_bytes input) = m) in Lin.
  change (length (output_bytes s) = Success.size s) in Lout.
  rewrite Bytes, length_app in Lin. lia.
Qed.

Definition declaration_heap_encoding bytes h :=
  declaration_abstract_heap_encoding bytes h \/
  mapped_encoding HT_type source_type_index_encoding bytes h.

Lemma parse_declaration_heap_sound n :
  parser_sound (parse_source_heap_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_heap_encoding.
Proof.
  unfold parse_source_heap_type. apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply parse_declaration_abstract_heap_sound|].
    intros bs h E; now left.
  - eapply parser_sound_weaken; [apply grammar_sound_map; apply parse_declaration_index_sound|].
    intros bs h E; now right.
Qed.

Lemma source_signed_nonnegative_disjoint bs z b tail rest :
  signed_leb bs z -> (0 <= z)%Z ->
  (64 <= Byte.to_N b < 128)%N ->
  bs ++ rest = b :: tail -> False.
Proof.
  intros E Nonnegative Negative Bytes.
  inversion E; subst; simpl in Bytes; inversion Bytes; subst;
    pose proof (N2Z.is_nonneg (Byte.to_N b)); lia.
Qed.

Lemma parse_declaration_heap_complete n :
  parser_complete (parse_source_heap_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_heap_encoding.
Proof.
  unfold parse_source_heap_type, declaration_heap_encoding.
  apply grammar_complete_choice.
  - apply parse_declaration_abstract_heap_sound.
  - apply parse_declaration_abstract_heap_complete.
  - apply grammar_complete_map. apply parse_heap_typeidx_prefix_complete.
  - intros xs ys t1 t2 a b A [index [[E _] Value]] Same.
    destruct (declaration_abstract_heap_head xs a A) as [head [Bytes [Negative _]]].
    subst xs.
    eapply source_signed_nonnegative_disjoint;
      [exact E|apply N2Z.is_nonneg|exact Negative|].
    cbn in Same. symmetry; exact Same.
Qed.

Definition declaration_reference_encoding bytes rt :=
  tagged_encoding x63 (mapped_encoding (Ref_type true) declaration_heap_encoding) bytes rt \/
  tagged_encoding x64 (mapped_encoding (Ref_type false) declaration_heap_encoding) bytes rt \/
  mapped_encoding (Ref_type true) declaration_abstract_heap_encoding bytes rt.

Lemma declaration_reference_tag_sound n nullable tag :
  parser_sound
    ((Ref_type nullable <$> (exact_byte tag &> parse_source_heap_type)) :
      Parser (SizedList byte) byte option reference_type n)
    (tagged_encoding tag (mapped_encoding (Ref_type nullable) declaration_heap_encoding)).
Proof.
  eapply parser_sound_weaken; [apply grammar_sound_map; apply grammar_sound_tag;
    apply parse_declaration_heap_sound|].
  intros bs rt [heap [[body [Bytes E]] Value]].
  exists body; split; [exact Bytes|exists heap; auto].
Qed.

Lemma declaration_reference_tag_complete n nullable tag :
  parser_complete
    ((Ref_type nullable <$> (exact_byte tag &> parse_source_heap_type)) :
      Parser (SizedList byte) byte option reference_type n)
    (tagged_encoding tag (mapped_encoding (Ref_type nullable) declaration_heap_encoding)).
Proof.
  eapply parser_complete_map; [apply grammar_complete_tag; apply parse_declaration_heap_complete|].
  intros bs rt [body [Bytes [heap [Encoding Value]]]].
  exists heap; split; [exists body; auto|exact Value].
Qed.

Lemma parse_declaration_reference_sound n :
  parser_sound (parse_source_reference_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_reference_encoding.
Proof.
  unfold parse_source_reference_type. apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply declaration_reference_tag_sound|].
    intros bs rt E; now left.
  - apply parser_sound_alt.
    + eapply parser_sound_weaken; [apply declaration_reference_tag_sound|].
      intros bs rt E; right; now left.
    + eapply parser_sound_weaken; [apply grammar_sound_map;
        apply parse_declaration_abstract_heap_sound|].
      intros bs rt E; right; now right.
Qed.

Lemma parse_declaration_reference_complete n :
  parser_complete (parse_source_reference_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_reference_encoding.
Proof.
  unfold parse_source_reference_type, declaration_reference_encoding.
  apply grammar_complete_choice.
  - apply declaration_reference_tag_sound.
  - apply declaration_reference_tag_complete.
  - apply grammar_complete_choice.
    + apply declaration_reference_tag_sound.
    + apply declaration_reference_tag_complete.
    + apply grammar_complete_map. apply parse_declaration_abstract_heap_complete.
    + intros xs ys t1 t2 a b [body [-> _]] [heap [Encoding Value]] Same.
      destruct (declaration_abstract_heap_head ys heap Encoding)
        as [head [Bytes [_ [_ [Different _]]]]].
      subst ys. cbn in Same; inversion Same; congruence.
  - intros xs ys t1 t2 a b [body [-> _]] [[body' [-> _]]|[heap [Encoding Value]]] Same.
    + discriminate.
    + destruct (declaration_abstract_heap_head ys heap Encoding)
        as [head [Bytes [_ [Different _]]]].
      subst ys. cbn in Same; inversion Same; congruence.
Qed.

Lemma declaration_reference_head bytes rt :
  declaration_reference_encoding bytes rt ->
  exists head tail, bytes = head :: tail /\
    head <> x7f /\ head <> x7e /\ head <> x7d /\ head <> x7c /\ head <> x7b.
Proof.
  intros [[body [-> E]]|[[body [-> E]]|[heap [E Value]]]].
  - exists x63, body; repeat split; discriminate.
  - exists x64, body; repeat split; discriminate.
  - destruct (declaration_abstract_heap_head bytes heap E)
      as [head [Bytes [_ [_ [_ Different]]]]].
    exists head, nil; auto.
Qed.

Definition declaration_value_encoding bytes t :=
  mapped_encoding T_num (fun bs nt => bs = binary_of_number_type nt :: nil) bytes t \/
  mapped_encoding T_vec (fun bs vt => bs = binary_of_vector_type vt :: nil) bytes t \/
  mapped_encoding T_ref declaration_reference_encoding bytes t.

Lemma declaration_vector_sound n :
  parser_sound (parse_vector_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs vt => bs = binary_of_vector_type vt :: nil).
Proof.
  unfold parse_vector_type. eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
  intros bs b [Bytes _]. exact Bytes.
Qed.

Lemma declaration_vector_complete n :
  parser_complete (parse_vector_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs vt => bs = binary_of_vector_type vt :: nil).
Proof.
  intros m bound input prefix suffix [] Bytes Encoding.
  eapply source_fixed_complete; [exact Bytes|auto].
Qed.

Lemma parse_declaration_value_sound n :
  parser_sound (parse_value_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_value_encoding.
Proof.
  unfold parse_value_type. apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply grammar_sound_map; apply source_number_sound|].
    intros bs t E; now left.
  - apply parser_sound_alt.
    + eapply parser_sound_weaken; [apply grammar_sound_map; apply declaration_vector_sound|].
      intros bs t E; right; now left.
    + eapply parser_sound_weaken; [apply grammar_sound_map; apply parse_declaration_reference_sound|].
      intros bs t E; right; now right.
Qed.

Lemma parse_declaration_value_complete n :
  parser_complete (parse_value_type
    (Toks := SizedList byte) (M := option) (n := n)) declaration_value_encoding.
Proof.
  unfold parse_value_type, declaration_value_encoding.
  apply grammar_complete_choice.
  - apply grammar_sound_map; apply source_number_sound.
  - apply grammar_complete_map; apply source_number_complete.
  - apply grammar_complete_choice.
    + apply grammar_sound_map; apply declaration_vector_sound.
    + apply grammar_complete_map; apply declaration_vector_complete.
    + apply grammar_complete_map; apply parse_declaration_reference_complete.
    + intros xs ys t1 t2 a b [vt [-> Value]] [rt [E Value']] Same.
      destruct vt.
      destruct (declaration_reference_head ys rt E)
        as [head [tail [Bytes [_ [_ [_ [_ Different]]]]]]].
      subst ys. cbn in Same; inversion Same; congruence.
  - intros xs ys t1 t2 a b [nt [-> Value]] [[vt [-> Value']]|[rt [E Value']]] Same.
    + destruct nt, vt; discriminate.
    + destruct (declaration_reference_head ys rt E) as [head [tail [Bytes Different]]].
      subst ys. destruct nt; cbn in Same; inversion Same; intuition congruence.
Qed.

Lemma abstract_reference_source input reference suffix :
  abstract_reference_encoding input reference suffix ->
  exists bs, input = bs ++ suffix /\
    declaration_reference_encoding bs (shared_reference_of_abstract reference).
Proof.
  intro Encoding. destruct Encoding as [b h suffix Heap|b h suffix Heap|b h suffix Heap].
  - exists (b :: nil); split; [reflexivity|].
    right; right. exists (shared_heap_of_abstract h). split; [|reflexivity].
    left. exists b, h; auto.
  - exists (x63 :: b :: nil); split; [reflexivity|].
    left. exists (b :: nil); split; [reflexivity|].
    exists (shared_heap_of_abstract h). split; [|reflexivity].
    left; left. exists b, h; auto.
  - exists (x64 :: b :: nil); split; [reflexivity|].
    right; left. exists (b :: nil); split; [reflexivity|].
    exists (shared_heap_of_abstract h). split; [|reflexivity].
    left; left. exists b, h; auto.
Qed.

Lemma source_value_encoding_head bs t :
  declaration_value_encoding bs t ->
  exists b tail, bs = b :: tail /\ (64 <= Byte.to_N b < 128)%N /\ b <> x40.
Proof.
  intros [[number [-> _]]|[[vector [-> _]]|[reference [Encoding _]]]].
  - destruct number; eexists; eexists; repeat split;
      try reflexivity; try discriminate; cbn; lia.
  - destruct vector; exists x7b, nil; repeat split;
      try reflexivity; try discriminate; cbn; lia.
  - destruct Encoding as [[body [-> _]]|[[body [-> _]]|[heap [Encoding _]]]].
    + exists x63, body; repeat split; try reflexivity; try discriminate; cbn; lia.
    + exists x64, body; repeat split; try reflexivity; try discriminate; cbn; lia.
    + destruct Encoding as [[b [abstract [-> [Heap _]]]]|[[-> _]|[-> _]]].
      * destruct Heap; eexists; eexists; repeat split;
          try reflexivity; try discriminate; cbn; lia.
      * exists x69, nil; repeat split; try reflexivity; try discriminate; cbn; lia.
      * exists x74, nil; repeat split; try reflexivity; try discriminate; cbn; lia.
Qed.

Lemma source_abstract_reference_printer reference :
  declaration_reference_encoding
    (binary_of_reference_type (shared_reference_of_abstract reference))
    (shared_reference_of_abstract reference).
Proof.
  rewrite shared_reference_printer_correspondence.
  assert (Encoding : abstract_reference_encoding
    (encode_abstract_reference reference) reference nil).
  { destruct reference as [nullable heap]; destruct nullable, heap;
      constructor; constructor. }
  destruct (abstract_reference_source _ _ _ Encoding) as [bs [Bytes Grammar]].
  rewrite app_nil_r in Bytes. now rewrite Bytes.
Qed.

Definition source_heap_binary_wf heap :=
  match heap with
  | HT_type index => (index <= 4294967295)%N
  | _ => True
  end.

Lemma source_heap_printer heap :
  source_heap_binary_wf heap ->
  declaration_heap_encoding (binary_of_heap_type heap) heap.
Proof.
  destruct heap; cbn [source_heap_binary_wf]; intro Bound.
  all: try solve [left; left; eexists; eexists;
    split; [reflexivity|split; [constructor|reflexivity]]].
  - left; right; left; auto.
  - left; right; right; auto.
  - right; exists t. split; [|reflexivity].
    split; [apply encode_signed_sound|]. split; [exact Bound|].
    apply (encode_signed_length_bound 4).
    change (-17179869184 <= Z.of_N t < 17179869184)%Z.
    pose proof (N2Z.is_nonneg t). lia.
Qed.

Lemma source_reference_printer reference :
  source_heap_binary_wf (ref_heap reference) ->
  declaration_reference_encoding (binary_of_reference_type reference) reference.
Proof.
  destruct reference as [nullable heap]; intro Bound.
  destruct nullable.
  - destruct heap.
    all: try solve [right; right; eexists; split; [|reflexivity];
      left; eexists; eexists; split; [reflexivity|split; [constructor|reflexivity]]].
    + right; right; exists HT_exn; split; [right; left; auto|reflexivity].
    + right; right; exists HT_noexn; split; [right; right; auto|reflexivity].
    + left; eexists; split; [reflexivity|].
      exists (HT_type t); split; [now apply source_heap_printer|reflexivity].
  - right; left; eexists; split; [reflexivity|].
    exists heap; split; [now apply source_heap_printer|reflexivity].
Qed.
