(** Selectively ported declaration codec contracts from 42f0b2c, using this
    tree's source-reference grammar. No runtime/address-width changes. *)
From Stdlib Require Import List Strings.Byte NArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import datatypes gc_types binary_format_parser binary_format_printer
  binary_parser_combinator_properties binary_parser_lookahead_properties
  binary_format_language_properties binary_format_reference_properties
  binary_format_block_properties binary_format_type_properties
  binary_format_vector_properties binary_format_atomic_properties
  binary_format_global_properties binary_format_section_properties
  leb128_properties.
Local Notation byte := Byte.byte.

Definition source_unary {A B} (make : A -> B) (P : list byte -> A -> Prop)
    bs value := exists a, P bs a /\ value = make a.
Definition source_binary {A B C} (make : A -> B -> C)
    (P : list byte -> A -> Prop) (Q : list byte -> B -> Prop) bs value :=
  exists xs ys a b, bs = xs ++ ys /\ P xs a /\ Q ys b /\ value = make a b.
Definition source_prefixed {A} opcode (P : list byte -> A -> Prop) bs value :=
  exists payload, bs = opcode :: payload /\ P payload value.

Lemma source_unary_sound {A B n} (make : A -> B) (p : byte_parser A n) P :
  parser_sound p P -> parser_sound (make <$> p) (source_unary make P).
Proof.
  intro Sound; eapply parser_sound_map; [exact Sound|].
  intros bs value Encoding; exists value; auto.
Qed.
Lemma source_unary_complete {A B n} (make : A -> B) (p : byte_parser A n) P :
  parser_complete p P -> parser_complete (make <$> p) (source_unary make P).
Proof.
  intro Complete; eapply parser_complete_map; [exact Complete|].
  intros bs value [a Facts]; exists a; exact Facts.
Qed.
Lemma source_binary_sound {A B C n} (make : A -> B -> C)
    (p : byte_parser A n) (q : byte_parser B n) P Q :
  parser_sound p P -> parser_sound q Q ->
  parser_sound ((make <$> p) <*> q) (source_binary make P Q).
Proof.
  intros Hp Hq.
  eapply parser_sound_app with (P := source_unary make P) (Q := Q).
  - now apply source_unary_sound.
  - intros k lt; simpl; now apply parser_sound_le_lower.
  - intros xs ys f b [a [Pa Value]] Qb; subst f.
    exists xs, ys, a, b; auto.
Qed.
Lemma source_binary_complete {A B C n} (make : A -> B -> C)
    (p : byte_parser A n) (q : byte_parser B n) P Q :
  parser_complete p P -> parser_complete q Q ->
  parser_complete ((make <$> p) <*> q) (source_binary make P Q).
Proof.
  intros Hp Hq.
  eapply parser_complete_app with (P := source_unary make P) (Q := Q).
  - now apply source_unary_complete.
  - intros k lt; simpl; now apply parser_complete_le_lower.
  - intros bs value [xs [ys [a [b [Bytes [Pa [Qb Value]]]]]]].
    exists xs, ys, (make a), b; split; [exact Bytes|].
    split; [exists a; auto|auto].
Qed.
Lemma source_prefixed_sound {A n} opcode (p : byte_parser A n) P :
  parser_sound p P ->
  parser_sound (exact_byte opcode &> p) (source_prefixed opcode P).
Proof.
  intro Sound; apply parser_sound_prefix_byte with (Q := P).
  - intros k lt; simpl; now apply parser_sound_le_lower.
  - intros bs value Encoding; exists bs; auto.
Qed.
Lemma source_prefixed_complete {A n} opcode (p : byte_parser A n) P :
  parser_complete p P ->
  parser_complete (exact_byte opcode &> p) (source_prefixed opcode P).
Proof.
  intro Complete; apply parser_complete_prefix_byte with (Q := P).
  - intros k lt; simpl; now apply parser_complete_le_lower.
  - intros bs value Facts; exact Facts.
Qed.
Lemma source_alt_complete {A n} (p q : byte_parser A n) P Q :
  parser_sound p P -> parser_complete p P -> parser_complete q Q ->
  (forall xs ys tail1 tail2 a b,
    P xs a -> Q ys b -> xs ++ tail1 = ys ++ tail2 -> False) ->
  parser_complete (p <|> q) (fun bs value => P bs value \/ Q bs value).
Proof.
  intros Sound Left Right Disjoint m bound input prefix suffix value Bytes [Encoding|Encoding].
  - exact (parser_complete_alt_left p q P Left m bound input prefix suffix value Bytes Encoding).
  - exact (parser_complete_alt_right p q P Q Sound Right Disjoint
      m bound input prefix suffix value Bytes Encoding).
Qed.

Definition declaration_function_encoding :=
  source_prefixed x60 (source_unary (uncurry Tf)
    (source_binary pair (vector_encoding source_value_encoding)
      (vector_encoding source_value_encoding))).
Definition declaration_storage_encoding bs storage :=
  (bs = x78 :: nil /\ storage = ST_packed PT_i8) \/
  (bs = x77 :: nil /\ storage = ST_packed PT_i16) \/
  source_unary ST_value source_value_encoding bs storage.
Definition declaration_field_encoding :=
  source_binary
    (fun storage mut => {| field_mutability := mut; field_storage := storage |})
    declaration_storage_encoding (fun bs mut => bs = binary_of_mutability mut).
Definition declaration_composite_encoding bs composite :=
  source_unary Comp_func declaration_function_encoding bs composite \/
  source_prefixed x5f
    (source_unary Comp_struct (vector_encoding declaration_field_encoding)) bs composite \/
  source_prefixed x5e (source_unary Comp_array declaration_field_encoding) bs composite.
Definition declaration_subtype_encoding bs subtype :=
  source_binary (Sub_type false)
    (source_prefixed x50 (vector_encoding index_encoding))
    declaration_composite_encoding bs subtype \/
  source_binary (Sub_type true)
    (source_prefixed x4f (vector_encoding index_encoding))
    declaration_composite_encoding bs subtype \/
  source_unary (Sub_type true nil) declaration_composite_encoding bs subtype.
Definition declaration_recursive_encoding bs group :=
  source_prefixed x4e (vector_encoding declaration_subtype_encoding) bs group \/
  source_unary (fun subtype => subtype :: nil) declaration_subtype_encoding bs group.

Lemma parse_declaration_function_sound n :
  parser_sound (parse_function_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_function_encoding.
Proof.
  unfold parse_function_type, declaration_function_encoding.
  apply source_prefixed_sound; apply source_unary_sound.
  unfold Combinators.and.
  eapply parser_sound_andbind with
    (P := vector_encoding source_value_encoding) (Q := fun _ => vector_encoding source_value_encoding).
  - apply parse_vec_sound; apply parse_value_type_sound.
  - intros a k lt; simpl; apply parser_sound_le_lower.
    apply parse_vec_sound; apply parse_value_type_sound.
  - intros xs ys a b Pa Qb; exists xs, ys, a, b; auto.
Qed.
Lemma parse_declaration_function_complete n :
  parser_complete (parse_function_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_function_encoding.
Proof.
  unfold parse_function_type, declaration_function_encoding.
  apply source_prefixed_complete; apply source_unary_complete.
  unfold Combinators.and.
  eapply parser_complete_andbind with
    (P := vector_encoding source_value_encoding) (Q := fun _ => vector_encoding source_value_encoding).
  - apply parse_vec_complete; apply parse_value_type_complete.
  - intros a k lt; simpl; apply parser_complete_le_lower.
    apply parse_vec_complete; apply parse_value_type_complete.
  - intros bs a b [xs [ys [a' [b' [Bytes [Pa [Qb Value]]]]]]].
    inversion Value; subst a' b'; exists xs, ys; auto.
Qed.
Lemma parse_declaration_storage_sound n :
  parser_sound (parse_storage_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_storage_encoding.
Proof.
  unfold parse_storage_type; apply parser_sound_alt; [|apply parser_sound_alt].
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
    intros bs b [Bytes _]; left; auto.
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte|].
    intros bs b [Bytes _]; right; left; auto.
  - eapply parser_sound_weaken; [apply source_unary_sound; apply parse_value_type_sound|].
    intros bs value Encoding; right; right; exact Encoding.
Qed.
Lemma parse_declaration_field_sound n :
  parser_sound (parse_field_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_field_encoding.
Proof.
  unfold parse_field_type, declaration_field_encoding; apply source_binary_sound.
  - apply parse_declaration_storage_sound.
  - apply parse_mut_sound.
Qed.
Lemma parse_declaration_composite_sound n :
  parser_sound (parse_composite_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_composite_encoding.
Proof.
  unfold parse_composite_type; apply parser_sound_alt; [|apply parser_sound_alt].
  - eapply parser_sound_weaken; [apply source_unary_sound; apply parse_declaration_function_sound|].
    intros bs value Encoding; left; exact Encoding.
  - eapply parser_sound_weaken; [apply source_prefixed_sound; apply source_unary_sound;
      apply parse_vec_sound; apply parse_declaration_field_sound|].
    intros bs value Encoding; right; left; exact Encoding.
  - eapply parser_sound_weaken; [apply source_prefixed_sound; apply source_unary_sound;
      apply parse_declaration_field_sound|].
    intros bs value Encoding; right; right; exact Encoding.
Qed.
Lemma parse_declaration_subtype_sound n :
  parser_sound (parse_subtype (Toks := SizedList byte) (M := option) (n := n))
    declaration_subtype_encoding.
Proof.
  unfold parse_subtype; apply parser_sound_alt; [|apply parser_sound_alt].
  - eapply parser_sound_weaken.
    + apply source_binary_sound.
      * apply source_prefixed_sound; apply parse_vec_sound; apply parse_index_sound.
      * apply parse_declaration_composite_sound.
    + intros bs value Encoding; left; exact Encoding.
  - eapply parser_sound_weaken.
    + apply source_binary_sound.
      * apply source_prefixed_sound; apply parse_vec_sound; apply parse_index_sound.
      * apply parse_declaration_composite_sound.
    + intros bs value Encoding; right; left; exact Encoding.
  - eapply parser_sound_weaken; [apply source_unary_sound; apply parse_declaration_composite_sound|].
    intros bs value Encoding; right; right; exact Encoding.
Qed.
Theorem parse_recursive_type_source_sound n :
  parser_sound (parse_recursive_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_recursive_encoding.
Proof.
  unfold parse_recursive_type; apply parser_sound_alt.
  - eapply parser_sound_weaken; [apply source_prefixed_sound; apply parse_vec_sound;
      apply parse_declaration_subtype_sound|].
    intros bs value Encoding; left; exact Encoding.
  - eapply parser_sound_weaken; [apply source_unary_sound; apply parse_declaration_subtype_sound|].
    intros bs value Encoding; right; exact Encoding.
Qed.

Lemma declaration_value_head bs value :
  source_value_encoding bs value ->
  exists first rest, bs = first :: rest /\
    ((99 <= Byte.to_N first <= 116)%N \/ (123 <= Byte.to_N first <= 127)%N).
Proof.
  destruct value as [nt|vt|reference|]; simpl; intro Encoding; try contradiction.
  - exists (binary_of_number_type nt), nil; split; [exact Encoding|].
    right; destruct nt; vm_compute; intuition discriminate.
  - destruct vt; exists x7b, nil; split; [exact Encoding|].
    right; change (123 <= 123 <= 127)%N; lia.
  - destruct (source_reference_first_byte _ _ Encoding) as [first [rest [Head Range]]].
    exists first, rest. auto.
Qed.
Lemma parse_declaration_storage_complete n :
  parser_complete (parse_storage_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_storage_encoding.
Proof.
  unfold parse_storage_type; apply source_alt_complete.
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte|]. intros bs b [Bytes _]; auto.
  - apply parser_complete_exact_byte_constant.
  - apply source_alt_complete.
    + eapply parser_sound_cmap; [apply parser_sound_exact_byte|]. intros bs b [Bytes _]; auto.
    + apply parser_complete_exact_byte_constant.
    + apply source_unary_complete; apply parse_value_type_complete.
    + intros xs ys tail1 tail2 a b [X _] [value [E V]] Same.
      destruct (declaration_value_head ys value E) as [first [rest [Y Bounds]]].
      subst xs ys; inversion Same; subst first.
      change ((99 <= 119 <= 116)%N \/ (123 <= 119 <= 127)%N) in Bounds; lia.
  - intros xs ys tail1 tail2 a b [X _] [[Y _]|[value [E V]]] Same.
    + subst xs ys; discriminate.
    + destruct (declaration_value_head ys value E) as [first [rest [Y Bounds]]].
      subst xs ys; inversion Same; subst first.
      change ((99 <= 120 <= 116)%N \/ (123 <= 120 <= 127)%N) in Bounds; lia.
Qed.
Lemma parse_declaration_field_complete n :
  parser_complete (parse_field_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_field_encoding.
Proof.
  unfold parse_field_type, declaration_field_encoding; apply source_binary_complete.
  - apply parse_declaration_storage_complete.
  - apply parse_mut_complete.
Qed.
Lemma parse_declaration_composite_complete n :
  parser_complete (parse_composite_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_composite_encoding.
Proof.
  unfold parse_composite_type; apply source_alt_complete.
  - apply source_unary_sound; apply parse_declaration_function_sound.
  - apply source_unary_complete; apply parse_declaration_function_complete.
  - apply source_alt_complete.
    + apply source_prefixed_sound; apply source_unary_sound.
      apply parse_vec_sound; apply parse_declaration_field_sound.
    + apply source_prefixed_complete; apply source_unary_complete.
      apply parse_vec_complete; apply parse_declaration_field_complete.
    + apply source_prefixed_complete; apply source_unary_complete; apply parse_declaration_field_complete.
    + intros xs ys tail1 tail2 a b [payload [X _]] [payload' [Y _]] Same.
      subst xs ys; discriminate.
  - intros xs ys tail1 tail2 a b [ft [[payload [X _]] _]]
      [[payload' [Y _]]|[payload' [Y _]]] Same; subst xs ys; discriminate.
Qed.
Lemma declaration_composite_head bs composite :
  declaration_composite_encoding bs composite ->
  exists first rest, bs = first :: rest /\ (first = x60 \/ first = x5f \/ first = x5e).
Proof.
  intros [[ft [[payload [Head _]] _]]|[[payload [Head _]]|[payload [Head _]]]].
  - exists x60, payload; auto.
  - exists x5f, payload; auto.
  - exists x5e, payload; auto.
Qed.
Lemma parse_declaration_subtype_complete n :
  parser_complete (parse_subtype (Toks := SizedList byte) (M := option) (n := n))
    declaration_subtype_encoding.
Proof.
  unfold parse_subtype; apply source_alt_complete.
  - apply source_binary_sound.
    + apply source_prefixed_sound; apply parse_vec_sound; apply parse_index_sound.
    + apply parse_declaration_composite_sound.
  - apply source_binary_complete.
    + apply source_prefixed_complete; apply parse_vec_complete; apply parse_u32_prefix_complete.
    + apply parse_declaration_composite_complete.
  - apply source_alt_complete.
    + apply source_binary_sound.
      * apply source_prefixed_sound; apply parse_vec_sound; apply parse_index_sound.
      * apply parse_declaration_composite_sound.
    + apply source_binary_complete.
      * apply source_prefixed_complete; apply parse_vec_complete; apply parse_u32_prefix_complete.
      * apply parse_declaration_composite_complete.
    + apply source_unary_complete; apply parse_declaration_composite_complete.
    + intros xs ys tail1 tail2 a b
        [prefix [suffix [supers [comp [X [[payload [Head _]] _]]]]]] [comp' [E V]] Same.
      destruct (declaration_composite_head ys comp' E) as [first [rest [Y Choices]]].
      subst xs prefix ys; simpl in Same; inversion Same; subst first.
      destruct Choices as [C|[C|C]]; discriminate.
  - intros xs ys tail1 tail2 a b
      [prefix [suffix [supers [comp [X [[payload [Head _]] _]]]]]]
      [[prefix' [suffix' [supers' [comp' [Y [[payload' [Head' _]] _]]]]]]|[comp' [E V]]] Same.
    + subst xs prefix ys prefix'; discriminate.
    + destruct (declaration_composite_head ys comp' E) as [first [rest [Y Choices]]].
      subst xs prefix ys; simpl in Same; inversion Same; subst first.
      destruct Choices as [C|[C|C]]; discriminate.
Qed.
Lemma declaration_subtype_head bs subtype :
  declaration_subtype_encoding bs subtype ->
  exists first rest, bs = first :: rest /\
    (first = x50 \/ first = x4f \/ first = x60 \/ first = x5f \/ first = x5e).
Proof.
  intros [[prefix [suffix [supers [comp [Bytes [[payload [Head _]] _]]]]]]|
    [[prefix [suffix [supers [comp [Bytes [[payload [Head _]] _]]]]]]|[comp [E V]]]].
  - exists x50, (payload ++ suffix); subst bs prefix; auto.
  - exists x4f, (payload ++ suffix); subst bs prefix; auto.
  - destruct (declaration_composite_head bs comp E) as [first [rest [Head Choices]]].
    exists first, rest; split; [exact Head|tauto].
Qed.
Theorem parse_recursive_type_source_complete n :
  parser_complete (parse_recursive_type (Toks := SizedList byte) (M := option) (n := n))
    declaration_recursive_encoding.
Proof.
  unfold parse_recursive_type; apply source_alt_complete.
  - apply source_prefixed_sound; apply parse_vec_sound; apply parse_declaration_subtype_sound.
  - apply source_prefixed_complete; apply parse_vec_complete; apply parse_declaration_subtype_complete.
  - apply source_unary_complete; apply parse_declaration_subtype_complete.
  - intros xs ys tail1 tail2 a b [payload [X _]] [subtype [E V]] Same.
    destruct (declaration_subtype_head ys subtype E) as [first [rest [Y Choices]]].
    subst xs ys; inversion Same; subst first.
    destruct Choices as [C|[C|[C|[C|C]]]]; discriminate.
Qed.
