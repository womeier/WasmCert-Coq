(** Independent byte grammar for the production source-reference syntax.
    Heap indices use bounded s33, including padded encodings. *)
From Stdlib Require Import List NArith ZArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import datatypes binary_format_parser binary_format_printer
  binary_parser_combinator_properties gc_binary_parser_properties
  binary_format_parser_properties binary_format_language_properties
  binary_parser_lookahead_properties leb128_properties leb128_printer_properties gc_types gc_binary.

Definition heap_typeidx_encoding bytes index :=
  signed_leb bytes (Z.of_N index) /\
  (index <= 4294967295)%N /\ length bytes <= 5.

Lemma parse_heap_typeidx_encoding_sound n :
  parser_sound
    (parse_heap_typeidx (Toks := SizedList Byte.byte) (M := option) (n := n))
    heap_typeidx_encoding.
Proof.
  intros m bound input result Parsed.
  destruct (parse_heap_typeidx_prefix_sound n m bound input result Parsed)
    as [bytes [Bytes Encoding]].
  exists bytes; split; [exact Bytes|].
  unfold heap_typeidx_encoding. split; [exact Encoding|].
  destruct (parse_heap_typeidx_guards bound input result Parsed) as [Range Width].
  split; [exact Range|].
  pose proof (@Sized.sized _ _ _ input) as Lin.
  pose proof (@Sized.sized _ _ _ (Success.leftovers result)) as Lout.
  change (length (input_bytes input) = m) in Lin.
  change (length (output_bytes result) = Success.size result) in Lout.
  rewrite Bytes, length_app in Lin.
  change (N.of_nat (m - Success.size result) <= N.of_nat 5)%N in Width.
  lia.
Qed.

Definition source_abstract_heap_encoding bytes heap :=
  (exists abstract, abstract_heap_prefix bytes abstract /\
     heap = shared_heap_of_abstract abstract) \/
  (bytes = Byte.x69 :: nil /\ heap = HT_exn) \/
  (bytes = Byte.x74 :: nil /\ heap = HT_noexn).

Definition source_heap_encoding bytes heap :=
  source_abstract_heap_encoding bytes heap \/
  exists index, heap = HT_type index /\ heap_typeidx_encoding bytes index.

Inductive source_reference_encoding : list Byte.byte -> reference_type -> Prop :=
| sre_short : forall bytes heap,
    source_abstract_heap_encoding bytes heap ->
    source_reference_encoding bytes (Ref_type true heap)
| sre_explicit : forall (nullable : bool) bytes heap,
    source_heap_encoding bytes heap ->
    source_reference_encoding
      ((if nullable then Byte.x63 else Byte.x64) :: bytes)
      (Ref_type nullable heap).

Definition source_value_encoding bytes value :=
  match value with
  | T_num number => bytes = binary_of_number_type number :: nil
  | T_vec vector => bytes = binary_of_vector_type vector :: nil
  | T_ref reference => source_reference_encoding bytes reference
  | T_bot => False
  end.

Lemma parse_source_abstract_heap_sound n :
  parser_sound
    (parse_source_abstract_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_abstract_heap_encoding.
Proof.
  unfold parse_source_abstract_heap_type, parse_gc_heap_type.
  apply parser_sound_alt; [|apply parser_sound_alt].
  - eapply parser_sound_map; [apply parse_gc_abstract_heap_sound|].
    intros bytes abstract Enc. left. exists abstract. auto.
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
    intros bytes b [Bytes _]. right; left. auto.
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
    intros bytes b [Bytes _]. right; right. auto.
Qed.

Lemma parse_source_heap_sound n :
  parser_sound
    (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_heap_encoding.
Proof.
  unfold parse_source_heap_type. apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply parse_source_abstract_heap_sound|].
    intros bytes heap Enc. now left.
  - eapply parser_sound_map; [apply parse_heap_typeidx_encoding_sound|].
    intros bytes index Enc. right. exists index. auto.
Qed.

Lemma parse_explicit_source_reference_sound n (nullable : bool) :
  parser_sound
    ((fun h => Ref_type nullable h) <$>
      ((exact_byte (Toks := SizedList Byte.byte) (M := option) (n := n)
        (if nullable then Byte.x63 else Byte.x64)) &> parse_source_heap_type))
    source_reference_encoding.
Proof.
  eapply parser_sound_map with
    (P := fun bytes heap => exists payload,
      bytes = (if nullable then Byte.x63 else Byte.x64) :: payload /\
      source_heap_encoding payload heap).
  - change (parser_sound
      (Combinators.bind
        (exact_byte (Toks := SizedList Byte.byte) (M := option) (n := n)
          (if nullable then Byte.x63 else Byte.x64))
        (fun _ => box parse_source_heap_type))
      (fun bytes heap => exists payload,
        bytes = (if nullable then Byte.x63 else Byte.x64) :: payload /\
        source_heap_encoding payload heap)).
    eapply parser_sound_bind with
      (P := fun bytes b => bytes =
        (if nullable then Byte.x63 else Byte.x64) :: nil /\
        b = (if nullable then Byte.x63 else Byte.x64))
      (Q := fun _ => source_heap_encoding).
    + apply parser_sound_exact_byte.
    + intros b k Bound. simpl.
      apply parser_sound_le_lower. apply parse_source_heap_sound.
    + intros xs ys b heap [Bytes _] Enc.
      subst xs. exists ys. auto.
  - intros bytes heap [payload [-> Enc]]. now constructor.
Qed.

Theorem parse_source_reference_sound n :
  parser_sound
    (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_reference_encoding.
Proof.
  unfold parse_source_reference_type.
  apply parser_sound_alt; [apply parse_explicit_source_reference_sound|].
  apply parser_sound_alt; [apply parse_explicit_source_reference_sound|].
  eapply parser_sound_map; [apply parse_source_abstract_heap_sound|].
  intros bytes heap Enc. now constructor.
Qed.

Lemma source_abstract_heap_byte bytes heap :
  source_abstract_heap_encoding bytes heap ->
  exists b, bytes = b :: nil /\
    (64 <= Byte.to_N b < 128)%N /\
    b <> Byte.x63 /\ b <> Byte.x64.
Proof.
  intros [[abstract [[b [Bytes Heap]] Equal]]|[[Bytes Equal]|[Bytes Equal]]].
  - exists b. split; [exact Bytes|].
    inversion Heap; vm_compute; intuition discriminate.
  - exists Byte.x69. subst bytes. split; [reflexivity|].
    vm_compute; intuition discriminate.
  - exists Byte.x74. subst bytes. split; [reflexivity|].
    vm_compute; intuition discriminate.
Qed.

Lemma source_reference_first_byte bytes reference :
  source_reference_encoding bytes reference ->
  exists b rest, bytes = b :: rest /\ (99 <= Byte.to_N b <= 116)%N.
Proof.
  intros Enc; inversion Enc; subst.
  - destruct H as [[a [[b [E Heap]] _]]|[[E _]|[E _]]].
    + exists b, nil. split; [exact E|].
      inversion Heap; subst; vm_compute; intuition discriminate.
    + exists Byte.x69, nil. split; [exact E|vm_compute; intuition discriminate].
    + exists Byte.x74, nil. split; [exact E|vm_compute; intuition discriminate].
  - exists (if nullable then Byte.x63 else Byte.x64), bytes0.
    split; [reflexivity|]. destruct nullable; vm_compute; intuition discriminate.
Qed.

Lemma parser_complete_exact_byte_constant {A} n opcode (value : A) :
  parser_complete
    (Combinators.cmap value
      (exact_byte (Toks := SizedList Byte.byte) (M := option) (n := n) opcode))
    (fun bytes result => bytes = opcode :: nil /\ result = value).
Proof.
  unfold Combinators.cmap.
  eapply parser_complete_map; [apply parser_complete_exact_byte|].
  intros bytes result [Bytes Equal]. exists opcode. auto.
Qed.

Lemma parse_source_abstract_heap_complete n :
  parser_complete
    (parse_source_abstract_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_abstract_heap_encoding.
Proof.
  intros m bound input prefix suffix heap Bytes Encoding.
  destruct Encoding as [[abstract [Encoding Equal]]|[[Encoding Equal]|[Encoding Equal]]].
  - subst heap.
    assert (Complete : parser_complete
      (parse_source_abstract_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      (fun bytes heap => exists a, abstract_heap_prefix bytes a /\
        heap = shared_heap_of_abstract a)).
    { unfold parse_source_abstract_heap_type, parse_gc_heap_type.
      apply parser_complete_alt_left.
      eapply parser_complete_map; [apply parse_gc_abstract_heap_complete|].
      intros bytes value [a [Enc Equal]]. exists a. auto. }
    eapply Complete; [exact Bytes|]. exists abstract. auto.
  - subst heap.
    assert (Complete : parser_complete
      (parse_source_abstract_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      (fun bytes heap => bytes = Byte.x69 :: nil /\ heap = HT_exn)).
    { unfold parse_source_abstract_heap_type, parse_gc_heap_type.
      eapply parser_complete_alt_right with
        (P := fun bytes heap => exists a, abstract_heap_prefix bytes a /\
          heap = shared_heap_of_abstract a).
      - eapply parser_sound_map; [apply parse_gc_abstract_heap_sound|].
        intros bytes a Enc. exists a. auto.
      - apply parser_complete_alt_left. apply parser_complete_exact_byte_constant.
      - intros xs ys tail1 tail2 a b [abstract [[opcode [X Heap]] _]] [Y _] Same.
        subst xs ys. simpl in Same. inversion Heap; subst; discriminate Same. }
    eapply Complete; [exact Bytes|]. auto.
  - subst heap.
    assert (Complete : parser_complete
      (parse_source_abstract_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      (fun bytes heap => bytes = Byte.x74 :: nil /\ heap = HT_noexn)).
    { unfold parse_source_abstract_heap_type, parse_gc_heap_type.
      eapply parser_complete_alt_right with
        (P := fun bytes heap => exists a, abstract_heap_prefix bytes a /\
          heap = shared_heap_of_abstract a).
      - eapply parser_sound_map; [apply parse_gc_abstract_heap_sound|].
        intros bytes a Enc. exists a. auto.
      - eapply parser_complete_alt_right with (P := fun bytes _ => bytes = Byte.x69 :: nil).
        + eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
          intros bs b [E _]. exact E.
        + apply parser_complete_exact_byte_constant.
        + intros xs ys tail1 tail2 a b X [Y _] Same.
          subst xs ys. discriminate Same.
      - intros xs ys tail1 tail2 a b [abstract [[opcode [X Heap]] _]] [Y _] Same.
        subst xs ys. simpl in Same. inversion Heap; subst; discriminate Same. }
    eapply Complete; [exact Bytes|]. auto.
Qed.

Lemma parse_source_heap_complete n :
  parser_complete
    (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_heap_encoding.
Proof.
  intros m bound input prefix suffix heap Bytes Encoding.
  destruct Encoding as [Abstract|[index [Equal Index]]].
  - assert (Complete : parser_complete
      (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      source_abstract_heap_encoding).
    { unfold parse_source_heap_type.
      apply parser_complete_alt_left. apply parse_source_abstract_heap_complete. }
    eapply Complete; eauto.
  - subst heap.
    assert (Complete : parser_complete
      (parse_source_heap_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      (fun bytes heap => exists x, heap = HT_type x /\ heap_typeidx_encoding bytes x)).
    { unfold parse_source_heap_type.
      eapply parser_complete_alt_right with (P := source_abstract_heap_encoding).
      - apply parse_source_abstract_heap_sound.
      - eapply parser_complete_map; [apply parse_heap_typeidx_prefix_complete|].
        intros bytes value [x [Equal Enc]]. exists x. auto.
      - intros xs ys tail1 tail2 a b Abstract [x [_ [Encoding _]]] Same.
        destruct (source_abstract_heap_byte _ _ Abstract) as [opcode [X [Negative _]]].
        subst xs. simpl in Same.
        pose proof (N2Z.is_nonneg x).
        pose proof (N2Z.is_nonneg (Byte.to_N opcode)).
        inversion Encoding; subst; simpl in Same; inversion Same; subst;
          lia. }
    eapply Complete; [exact Bytes|]. exists index. auto.
Qed.

Definition explicit_source_reference_encoding (nullable : bool) bytes reference :=
  exists payload heap,
    bytes = (if nullable then Byte.x63 else Byte.x64) :: payload /\
    source_heap_encoding payload heap /\ reference = Ref_type nullable heap.

Lemma parse_explicit_source_reference_complete n (nullable : bool) :
  parser_complete
    ((fun h => Ref_type nullable h) <$>
      ((exact_byte (Toks := SizedList Byte.byte) (M := option) (n := n)
        (if nullable then Byte.x63 else Byte.x64)) &> parse_source_heap_type))
    (explicit_source_reference_encoding nullable).
Proof.
  eapply parser_complete_map with
    (P := fun bytes heap => exists payload,
      bytes = (if nullable then Byte.x63 else Byte.x64) :: payload /\
      source_heap_encoding payload heap).
  - apply parser_complete_prefix_byte with (Q := source_heap_encoding).
    + intros k Bound. simpl.
      apply parser_complete_le_lower. apply parse_source_heap_complete.
    + intros bytes heap [payload Facts]. exists payload. exact Facts.
  - intros bytes reference [payload [heap [Bytes [Encoding Equal]]]].
    exists heap. split; [exists payload; auto|exact Equal].
Qed.

Lemma parser_complete_skip_initial {A n}
    (p q : Parser (SizedList Byte.byte) Byte.byte option A n) opcode Q :
  parser_initial_byte p opcode ->
  (forall bytes a, Q bytes a ->
    exists first tail, bytes = first :: tail /\ opcode <> first) ->
  parser_complete q Q ->
  parser_complete (Combinators.alt p q) Q.
Proof.
  intros Initial Head Complete m bound input prefix suffix a Bytes Encoding.
  destruct (Head _ _ Encoding) as [first [tail [Prefix Different]]].
  assert (Absent : runParser p bound input = None).
  { apply (parser_initial_mismatch p opcode first Initial Different
      m bound input (tail ++ suffix)).
    rewrite Bytes, Prefix. reflexivity. }
  destruct (Complete m bound input prefix suffix a Bytes Encoding) as [s [Run Facts]].
  exists s. split; [rewrite run_alt_option, Absent; exact Run|exact Facts].
Qed.

Theorem parse_source_reference_complete n :
  parser_complete
    (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
    source_reference_encoding.
Proof.
  intros m bound input prefix suffix reference Bytes Encoding.
  inversion Encoding; subst.
  - assert (Complete : parser_complete
      (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
      (fun bytes value => exists heap, source_abstract_heap_encoding bytes heap /\
        value = Ref_type true heap)).
    { unfold parse_source_reference_type.
      eapply parser_complete_skip_initial with (opcode := Byte.x63).
      - apply parser_initial_map, parser_initial_rand, exact_byte_initial.
      - intros encoded value [abstract_heap [Enc _]].
        destruct (source_abstract_heap_byte _ _ Enc) as [b [E [_ [Different _]]]].
        exists b, nil. auto.
      - eapply parser_complete_skip_initial with (opcode := Byte.x64).
        + apply parser_initial_map, parser_initial_rand, exact_byte_initial.
        + intros encoded value [abstract_heap [Enc _]].
          destruct (source_abstract_heap_byte _ _ Enc) as [b [E [_ [_ Different]]]].
          exists b, nil. auto.
        + eapply parser_complete_map; [apply parse_source_abstract_heap_complete|].
          intros encoded value [abstract_heap [Enc Equal]]. exists abstract_heap. auto. }
    eapply Complete; [exact Bytes|]. exists heap. auto.
  - destruct nullable.
    + assert (Complete : parser_complete
        (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
        (explicit_source_reference_encoding true)).
      { unfold parse_source_reference_type.
        apply parser_complete_alt_left. apply parse_explicit_source_reference_complete. }
      eapply Complete; [exact Bytes|]. exists bytes, heap. auto.
    + assert (Complete : parser_complete
        (parse_source_reference_type (Toks := SizedList Byte.byte) (M := option) (n := n))
        (explicit_source_reference_encoding false)).
      { unfold parse_source_reference_type.
        eapply parser_complete_skip_initial with (opcode := Byte.x63).
        - apply parser_initial_map, parser_initial_rand, exact_byte_initial.
        - intros encoded value [payload [abstract_heap [E _]]].
          exists Byte.x64, payload. split; [exact E|discriminate].
        - apply parser_complete_alt_left. apply parse_explicit_source_reference_complete. }
      eapply Complete; [exact Bytes|]. exists bytes, heap. auto.
Qed.

Definition source_heap_binary_wf heap :=
  match heap with HT_type index => (index <= 4294967295)%N | _ => True end.

Definition source_value_binary_wf value :=
  match value with
  | T_ref reference => source_heap_binary_wf reference.(ref_heap)
  | T_bot => False
  | _ => True
  end.

Lemma binary_of_source_abstract_heap heap :
  (forall index, heap <> HT_type index) ->
  source_abstract_heap_encoding (binary_of_heap_type heap) heap.
Proof.
  destruct heap; intros NotIndex; try (exfalso; eapply NotIndex; reflexivity);
    unfold source_abstract_heap_encoding, abstract_heap_prefix, binary_of_heap_type.
  all: try solve [left; eexists; split; [eexists; split; [reflexivity|constructor]|reflexivity]].
  - right; left; auto.
  - right; right; auto.
Qed.

Theorem binary_of_source_heap_encoding heap :
  source_heap_binary_wf heap ->
  source_heap_encoding (binary_of_heap_type heap) heap.
Proof.
  intros Wf.
  destruct heap; try solve [left; apply binary_of_source_abstract_heap; intros; discriminate].
  right. eexists. split; [reflexivity|].
  unfold heap_typeidx_encoding, binary_of_heap_type.
  split; [apply encode_signed_sound|]. split; [exact Wf|].
  apply (encode_signed_length_bound 4).
  unfold source_heap_binary_wf in Wf.
  pose proof (N2Z.is_nonneg t). lia.
Qed.

Theorem binary_of_source_reference_encoding reference :
  source_heap_binary_wf reference.(ref_heap) ->
  source_reference_encoding (binary_of_reference_type reference) reference.
Proof.
  destruct reference as [nullable heap]; simpl.
  intros Wf. unfold binary_of_reference_type; simpl.
  destruct nullable.
  - destruct heap;
      try (apply sre_short; apply binary_of_source_abstract_heap; intros; discriminate).
    apply (sre_explicit true). now apply binary_of_source_heap_encoding.
  - apply (sre_explicit false). now apply binary_of_source_heap_encoding.
Qed.

Theorem binary_of_source_value_encoding value :
  source_value_binary_wf value ->
  source_value_encoding (binary_of_value_type value) value.
Proof.
  destruct value; simpl; intro Wf; try reflexivity; try contradiction.
  now apply binary_of_source_reference_encoding.
Qed.
