(** Parser-image closure and nonexpansion for all standard module sections.
    No validation precondition is imposed on successfully parsed syntax. *)
From Wasm Require Import binary_format_parser_core_properties binary_format_parser
  binary_format_printer datatypes datatypes_properties leb128_properties list_extra.
From Stdlib Require Import ZArith Lia Strings.Byte NArith.Nnat Arith.Peano_dec.
From parseque Require Import Parseque.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** Together, image closure and nonexpansion compose through vectors and
    length-prefixed sections without imposing validation on parsed syntax. *)
Definition parser_image_codec {A : Type}
    (parser : forall n, Parser (SizedList byte) byte option A n)
    (encode : A -> list byte) : Prop :=
  forall n bs (bound : List.length bs <= n) a rest,
    observe_leb (runParser (parser n) bound (mkSizedList bs)) =
      Some (a, rest) ->
    printed_section_codec parser (encode a) a /\
    List.length (encode a) <= List.length bs - List.length rest.

Lemma image_codec_map {A B} (f : A -> B)
    (p : forall n, Parser (SizedList byte) byte option A n)
    (ea : A -> list byte) (eb : B -> list byte) :
  parser_image_codec p ea ->
  (forall a, eb (f a) = ea a) ->
  parser_image_codec (fun n => Combinators.map f (p n)) eb.
Proof.
  intros Image Bytes n bs bound b rest Parsed.
  apply observe_map_inv in Parsed. destruct Parsed as [a [Parsed <-]].
  destruct (Image _ _ _ _ _ Parsed) as [Codec Size].
  rewrite Bytes. split; [|exact Size].
  intros suffix k sb. rewrite observe_map_option, Codec. reflexivity.
Qed.

Lemma image_codec_app2 {A B C} (f : A -> B -> C)
    (p : forall n, Parser (SizedList byte) byte option A n)
    (q : forall n, Parser (SizedList byte) byte option B n)
    (ea : A -> list byte) (eb : B -> list byte) (ec : C -> list byte) :
  parser_image_codec p ea ->
  parser_image_codec q eb ->
  (forall a b, ec (f a b) = ea a ++ eb b) ->
  parser_image_codec
    (fun n => Combinators.app (Combinators.map f (p n)) (q n)) ec.
Proof.
  intros P Q Bytes n bs bound c rest Parsed.
  apply observe_app_inv in Parsed.
  destruct Parsed as [g [b [tail [tb [Parsed [ParsedB E]]]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [a [Parsed <-]].
  subst c.
  destruct (P _ _ _ _ _ Parsed) as [CA SA].
  destruct (Q _ _ _ _ _ ParsedB) as [CB SB].
  pose proof (observe_consumes _ _ _ _ _ Parsed) as Consumes.
  pose proof (observe_consumes _ _ _ _ _ ParsedB) as ConsumesB.
  rewrite Bytes. split.
  - intros suffix k kb.
    revert kb. rewrite <- List.app_assoc. intro kb.
    eapply observe_app_success with
      (f := f a) (a := b) (tail := eb b ++ suffix).
    + rewrite observe_map_option, CA. reflexivity.
    + intro bb. apply CB.
  - rewrite List.length_app. lia.
Qed.

Lemma image_codec_vec {A}
    (p : forall n, Parser (SizedList byte) byte option A n)
    (encode : A -> list byte) :
  parser_image_codec p encode ->
  parser_image_codec (fun n => @parse_vec
    (SizedList byte) _ option _ _ _ _ _ _ A n (p n))
    (binary_of_vec encode).
Proof.
  intros Image n bs bound values rest Parsed.
  assert (Elements :
    List.Forall (fun a => printed_section_codec p (encode a) a) values /\
    (N.of_nat (List.length values) <= 4294967295)%N).
  { eapply parse_vec_image; [|exact Parsed].
    intros input ib a suffix R. exact (proj1 (Image _ _ _ _ _ R)). }
  split.
  - intros suffix k kb. destruct Elements as [Codecs Count].
    unfold binary_of_vec, binary_of_u32_nat in kb |- *.
    revert kb. rewrite <- List.app_assoc. intro kb.
    eapply parse_vec_encode with
      (valid := fun a => printed_section_codec p (encode a) a).
    + intros a Codec tail tb. apply Codec.
    + exact Codecs.
    + exact Count.
  - eapply parse_vec_print_size; [|exact Parsed].
    intros input ib a suffix R. exact (proj2 (Image _ _ _ _ _ R)).
Qed.

Lemma image_codec_section {A} id
    (p : forall n, Parser (SizedList byte) byte option A n)
    (encode : A -> list byte) :
  parser_image_codec p encode ->
  parser_image_codec (fun n => parse_section id (p n))
    (fun a => id :: with_length (encode a)).
Proof.
  intros Image n bs bound a rest Parsed.
  assert (Valid :
    printed_section_codec p (encode a) a /\
    (N.of_nat (List.length (encode a)) <= 4294967295)%N).
  { eapply parse_section_image with
      (valid := fun v => printed_section_codec p (encode v) v).
    - intros input ib v suffix R. exact (proj1 (Image _ _ _ _ _ R)).
    - intros input ib v suffix R. exact (proj2 (Image _ _ _ _ _ R)).
    - exact Parsed. }
  split.
  - intros suffix k kb. destruct Valid as [Codec Width].
    eapply parse_section_encode with
      (valid := fun v => printed_section_codec p (encode v) v).
    + intros v V tail tb. apply V.
    + exact Codec.
    + exact Width.
  - eapply parse_section_print_size; [|exact Parsed].
    intros input ib v suffix R. exact (proj2 (Image _ _ _ _ _ R)).
Qed.

Lemma image_codec_u32 :
  parser_image_codec
    (fun n => @parse_u32_as_N (SizedList byte) _ option _ _ _ _ _ _ n)
    leb128.encode_unsigned.
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_u32_encode.
    eapply parse_u32_image; eauto.
  - eapply parse_u32_print_size; eauto.
Qed.

Lemma image_codec_limits :
  parser_image_codec
    (fun n => @parse_limits (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_limits.
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_limits_encode.
    eapply parse_limits_image; eauto.
  - eapply parse_limits_print_size; eauto.
Qed.

Lemma image_codec_name :
  parser_image_codec
    (fun n => @parse_name (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_name.
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_name_encode.
    eapply parse_name_image; eauto.
  - eapply parse_name_print_size; eauto.
Qed.

Lemma image_codec_expression :
  parser_image_codec
    (fun n => @parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_expr.
Proof.
  intros n bs bound x rest Parsed.
  destruct (parse_expr_image _ _ _ _ _ Parsed) as [Codecs Size].
  split; [|exact Size].
  intros suffix k kb. now apply parse_expr_encode.
Qed.

Lemma image_codec_reference_type :
  parser_image_codec
    (fun n => @parse_reference_type (SizedList byte) _ option _ _ _ _ _ _ n)
    (fun t => binary_of_reference_type t :: nil).
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_reference_type_encode.
  - pose proof (observe_consumes _ _ _ _ _ Parsed).
    cbn [List.length]. lia.
Qed.

Lemma image_codec_mutability :
  parser_image_codec
    (fun n => @parse_mut (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_mutability.
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_mut_encode.
  - pose proof (observe_consumes _ _ _ _ _ Parsed).
    destruct x; cbn [binary_of_mutability List.length]; lia.
Qed.

Lemma image_codec_value_type :
  parser_image_codec
    (fun n => @parse_value_type (SizedList byte) _ option _ _ _ _ _ _ n)
    (fun t => binary_of_value_type t :: nil).
Proof.
  intros n bs bound x rest Parsed. split.
  - intros suffix k kb. apply parse_value_type_encode.
    eapply parse_value_type_image; eauto.
  - eapply parse_value_type_print_size; eauto.
Qed.

Lemma image_codec_table_type :
  parser_image_codec
    (fun n => @parse_table_type (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_table_type.
Proof.
  unfold parse_table_type.
  eapply image_codec_app2.
  - apply image_codec_reference_type.
  - apply image_codec_limits.
  - intros. reflexivity.
Qed.

Lemma image_codec_memory_type :
  parser_image_codec
    (fun n => @parse_memory_type (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_memory_type.
Proof.
  unfold parse_memory_type.
  eapply image_codec_map; [apply image_codec_limits |].
  reflexivity.
Qed.

Lemma image_codec_global_type :
  parser_image_codec
    (fun n => @parse_global_type (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_global_type.
Proof.
  unfold parse_global_type.
  eapply image_codec_app2.
  - apply image_codec_value_type.
  - apply image_codec_mutability.
  - intros. reflexivity.
Qed.

Lemma image_codec_module_table :
  parser_image_codec
    (fun n => @parse_module_table (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_table.
Proof.
  unfold parse_module_table.
  eapply image_codec_map; [apply image_codec_table_type |].
  reflexivity.
Qed.

Lemma image_codec_module_memory :
  parser_image_codec
    (fun n => @parse_module_mem (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_mem.
Proof.
  unfold parse_module_mem.
  eapply image_codec_map; [apply image_codec_memory_type |].
  reflexivity.
Qed.

Lemma image_codec_module_global :
  parser_image_codec
    (fun n => @parse_module_global (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_global.
Proof.
  unfold parse_module_global.
  eapply image_codec_app2.
  - apply image_codec_global_type.
  - apply image_codec_expression.
  - intros. reflexivity.
Qed.

Lemma image_codec_module_start :
  parser_image_codec
    (fun n => @parse_module_start (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_start.
Proof.
  unfold parse_module_start, parse_funcidx.
  eapply image_codec_map; [apply image_codec_u32 |].
  reflexivity.
Qed.

Lemma image_codec_typesec :
  parser_image_codec
    (fun n => @parse_typesec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_typesec.
Proof.
  intros n bs bound x rest Parsed.
  destruct (parse_typesec_image _ _ _ _ _ Parsed) as [Valid Width].
  split.
  - intros suffix k kb. now apply parse_typesec_encode.
  - unfold parse_typesec in Parsed.
    eapply parse_section_print_size; [|exact Parsed].
    intros input ib values suffix R.
    eapply parse_function_types_print_size; eauto.
Qed.

Lemma image_codec_code :
  parser_image_codec
    (fun n => @parse_code (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_parsed_code.
Proof.
  intros n bs bound x rest Parsed.
  destruct (parse_code_image _ _ _ _ _ Parsed) as [Valid Size].
  split; [|exact Size].
  intros suffix k kb. now apply parse_parsed_code_encode.
Qed.

Lemma image_codec_codesec :
  parser_image_codec
    (fun n => @parse_codesec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_parsed_codesec.
Proof.
  unfold parse_codesec, binary_of_parsed_codesec.
  apply image_codec_section, image_codec_vec, image_codec_code.
Qed.

Lemma image_codec_tablesec :
  parser_image_codec
    (fun n => @parse_tablesec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_tablesec.
Proof.
  unfold parse_tablesec, binary_of_tablesec.
  apply image_codec_section, image_codec_vec, image_codec_module_table.
Qed.

Lemma image_codec_memsec :
  parser_image_codec
    (fun n => @parse_memsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_memsec.
Proof.
  unfold parse_memsec, binary_of_memsec.
  apply image_codec_section, image_codec_vec, image_codec_module_memory.
Qed.

Lemma image_codec_globalsec :
  parser_image_codec
    (fun n => @parse_globalsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_globalsec.
Proof.
  unfold parse_globalsec, binary_of_globalsec.
  apply image_codec_section, image_codec_vec, image_codec_module_global.
Qed.

Lemma image_codec_startsec :
  parser_image_codec
    (fun n => @parse_startsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_startsec.
Proof.
  unfold parse_startsec, binary_of_startsec.
  apply image_codec_section, image_codec_module_start.
Qed.

Definition binary_of_function_type_indices indices :=
  x03 :: with_length (binary_of_vec binary_of_typeidx indices).

Lemma image_codec_funcsec :
  parser_image_codec
    (fun n => @parse_funcsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_function_type_indices.
Proof.
  unfold parse_funcsec, binary_of_function_type_indices.
  apply image_codec_section, image_codec_vec, image_codec_u32.
Qed.

Definition binary_of_datacount count :=
  x0c :: with_length (leb128.encode_unsigned count).

Lemma image_codec_datacountsec :
  parser_image_codec
    (fun n => @parse_datacountsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_datacount.
Proof.
  unfold parse_datacountsec, binary_of_datacount.
  apply image_codec_section, image_codec_u32.
Qed.

Lemma image_codec_tagged_map {A B} tag (f : A -> B)
    (p : forall n, Parser (SizedList byte) byte option A n)
    (ea : A -> list byte) (eb : B -> list byte) :
  parser_image_codec p ea ->
  (forall a, eb (f a) = tag :: ea a) ->
  parser_image_codec
    (fun n => exact_byte tag &> (f <$> p n)) eb.
Proof.
  intros Image Bytes n bs bound b rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [actual [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [a [Parsed <-]].
  destruct (Image _ _ _ _ _ Parsed) as [Codec Size].
  pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
  pose proof (observe_consumes _ _ _ _ _ Parsed) as Consumes.
  rewrite Bytes. split.
  - intros suffix k kb.
    unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := tag) (b := f a) (tail := ea a ++ suffix).
    + apply parse_exact_byte_encode.
    + intro sb. rewrite observe_map_option, Codec. reflexivity.
  - cbn [List.length]. lia.
Qed.

Lemma image_codec_import_desc :
  parser_image_codec
    (fun n => @parse_import_desc (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_import_desc.
Proof.
  assert (Func : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x00 n &>
      (extract_typeidx MID_func <$> parse_typeidx)) binary_of_import_desc).
  { eapply image_codec_tagged_map; [apply image_codec_u32 |].
    reflexivity. }
  assert (Table : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x01 n &>
      (MID_table <$> parse_table_type)) binary_of_import_desc).
  { eapply image_codec_tagged_map; [apply image_codec_table_type |].
    reflexivity. }
  assert (Memory : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x02 n &>
      (MID_mem <$> parse_memory_type)) binary_of_import_desc).
  { eapply image_codec_tagged_map; [apply image_codec_memory_type |].
    reflexivity. }
  assert (Global : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x03 n &>
      (MID_global <$> parse_global_type)) binary_of_import_desc).
  { eapply image_codec_tagged_map; [apply image_codec_global_type |].
    reflexivity. }
  intros n bs bound d rest Parsed.
  unfold parse_import_desc in Parsed.
  repeat (apply observe_alt_inv in Parsed;
    destruct Parsed as [Parsed|Parsed]).
  all: first
    [ destruct (Func _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Table _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Memory _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Global _ _ _ _ _ Parsed) as [Codec Size] ].
  all: apply observe_rand_inv in Parsed;
    destruct Parsed as [actual [tail [tb [_ Parsed]]]];
    apply observe_map_inv in Parsed; destruct Parsed as [a [_ <-]].
  all: split; [|exact Size].
  all: intros suffix k kb; unfold parse_import_desc;
    rewrite !observe_alt_option, (Codec suffix k kb); reflexivity.
Qed.

Lemma image_codec_and {A B}
    (p : forall n, Parser (SizedList byte) byte option A n)
    (q : forall n, Parser (SizedList byte) byte option B n)
    (ea : A -> list byte) (eb : B -> list byte) :
  parser_image_codec p ea ->
  parser_image_codec q eb ->
  parser_image_codec (fun n => Combinators.and (p n) (q n))
    (fun ab => ea (fst ab) ++ eb (snd ab)).
Proof.
  intros P Q n bs bound [a b] rest Parsed.
  unfold Combinators.and in Parsed. apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [PA PB]]].
  destruct (P _ _ _ _ _ PA) as [CA SA].
  destruct (Q _ _ _ _ _ PB) as [CB SB].
  pose proof (observe_consumes _ _ _ _ _ PA).
  pose proof (observe_consumes _ _ _ _ _ PB).
  cbn [fst snd]. split.
  - intros suffix k kb. revert kb. rewrite <- List.app_assoc. intro kb.
    unfold Combinators.and.
    eapply observe_andbind_success with (tail := eb b ++ suffix).
    + apply CA.
    + intro bb. apply CB.
  - rewrite List.length_app. lia.
Qed.

Lemma image_codec_module_import :
  parser_image_codec
    (fun n => @parse_module_import (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_import.
Proof.
  unfold parse_module_import.
  eapply image_codec_map with (ea := fun abc =>
    (binary_of_name (fst (fst abc)) ++ binary_of_name (snd (fst abc))) ++
      binary_of_import_desc (snd abc)).
  - eapply image_codec_and with
      (ea := fun ab => binary_of_name (fst ab) ++ binary_of_name (snd ab))
      (eb := binary_of_import_desc); [|apply image_codec_import_desc].
    apply image_codec_and; apply image_codec_name.
  - intros [[a b] c]. unfold binary_of_module_import.
    cbn [imp_module imp_name imp_desc fst snd]. apply List.app_assoc.
Qed.

Lemma image_codec_importsec :
  parser_image_codec
    (fun n => @parse_importsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_importsec.
Proof.
  unfold parse_importsec, binary_of_importsec.
  apply image_codec_section, image_codec_vec, image_codec_module_import.
Qed.

Lemma image_codec_export_desc :
  parser_image_codec
    (fun n => @parse_module_export_desc (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_export_desc.
Proof.
  assert (Func : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x00 n &>
      (MED_func <$> parse_funcidx)) binary_of_export_desc).
  { eapply image_codec_tagged_map; [apply image_codec_u32 |]. reflexivity. }
  assert (Table : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x01 n &>
      (MED_table <$> parse_tableidx)) binary_of_export_desc).
  { eapply image_codec_tagged_map; [apply image_codec_u32 |]. reflexivity. }
  assert (Memory : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x02 n &>
      (MED_mem <$> parse_memidx)) binary_of_export_desc).
  { eapply image_codec_tagged_map; [apply image_codec_u32 |]. reflexivity. }
  assert (Global : parser_image_codec
    (fun n => @exact_byte (SizedList byte) _ option _ _ _ _ _ _ x03 n &>
      (MED_global <$> parse_globalidx)) binary_of_export_desc).
  { eapply image_codec_tagged_map; [apply image_codec_u32 |]. reflexivity. }
  intros n bs bound d rest Parsed.
  unfold parse_module_export_desc in Parsed.
  repeat (apply observe_alt_inv in Parsed;
    destruct Parsed as [Parsed|Parsed]).
  all: first
    [ destruct (Func _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Table _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Memory _ _ _ _ _ Parsed) as [Codec Size]
    | destruct (Global _ _ _ _ _ Parsed) as [Codec Size] ].
  all: apply observe_rand_inv in Parsed;
    destruct Parsed as [actual [tail [tb [_ Parsed]]]];
    apply observe_map_inv in Parsed; destruct Parsed as [a [_ <-]].
  all: split; [|exact Size].
  all: intros suffix k kb; unfold parse_module_export_desc;
    rewrite !observe_alt_option, (Codec suffix k kb); reflexivity.
Qed.

Lemma image_codec_module_export :
  parser_image_codec
    (fun n => @parse_module_export (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_export.
Proof.
  unfold parse_module_export.
  eapply image_codec_app2.
  - apply image_codec_name.
  - apply image_codec_export_desc.
  - intros. reflexivity.
Qed.

Lemma image_codec_exportsec :
  parser_image_codec
    (fun n => @parse_exportsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_exportssec.
Proof.
  unfold parse_exportsec, binary_of_exportssec.
  apply image_codec_section, image_codec_vec, image_codec_module_export.
Qed.

Lemma ref_func_codec_index x :
  instruction_prefix_codec (BI_ref_func x) -> (x <= 4294967295)%N.
Proof.
  intro Codec.
  pose proof (Codec
    (S (List.length (binary_of_be (BI_ref_func x) ++ nil)))
    (List.length (binary_of_be (BI_ref_func x) ++ nil))
    (Nat.lt_succ_diag_r _) nil (Nat.le_refl _)) as Parsed.
  rewrite language_fuel_step in Parsed.
  cbn [language_step _be] in Parsed.
  repeat (apply observe_alt_inv in Parsed;
    destruct Parsed as [Parsed|Parsed]); try discriminate.
  unfold parse_reference_instruction in Parsed.
  repeat (apply observe_alt_inv in Parsed;
    destruct Parsed as [Parsed|Parsed]); try discriminate.
  unfold parse_ref_func in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [_ Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [index [Parsed Equal]].
  inversion Equal; subst index. eapply parse_u32_image; eauto.
Qed.

Lemma binary_vec_map {A B} (f : B -> list byte) (g : A -> B) xs :
  binary_of_vec f (List.map g xs) = binary_of_vec (fun x => f (g x)) xs.
Proof.
  unfold binary_of_vec, encoded_list.
  now rewrite List.length_map, List.map_map.
Qed.

Definition binary_of_data_init init :=
  binary_of_vec (fun b => byte_of_compcert_byte b :: nil) init.

Lemma binary_of_data_init_bytes raw :
  binary_of_data_init (List.map compcert_byte_of_byte raw) = binary_of_name raw.
Proof.
  unfold binary_of_data_init, binary_of_name. rewrite binary_vec_map.
  unfold binary_of_vec, encoded_list. f_equal. f_equal. apply List.map_ext.
  intro b. now rewrite coq_byte_roundtrip.
Qed.

Definition data_representable d : Prop :=
  (N.of_nat (List.length (moddata_init d)) <= 4294967295)%N /\
  match moddata_mode d with
  | MD_passive => True
  | MD_active x offset =>
      (x <= 4294967295)%N /\ List.Forall instruction_prefix_codec offset
  end.

Lemma data_active_payload_encode init x offset rest n
    (bound : List.length
      ((binary_of_expr offset ++ binary_of_data_init init) ++ rest) <= n) :
  List.Forall instruction_prefix_codec offset ->
  (N.of_nat (List.length init) <= 4294967295)%N ->
  observe_leb
    (runParser
      (((fun es raw =>
        {| moddata_init := List.map compcert_byte_of_byte raw;
           moddata_mode := MD_active x es |}) <$>
        @parse_expr (SizedList byte) _ option _ _ _ _ _ _ n) <*>
        parse_vec anyTok)
      bound
      (mkSizedList ((binary_of_expr offset ++ binary_of_data_init init) ++ rest))) =
    Some ({| moddata_init := init; moddata_mode := MD_active x offset |}, rest).
Proof.
  intros Offset Width. revert bound.
  replace (binary_of_data_init init) with
    (binary_of_name (List.map byte_of_compcert_byte init)).
  2: { unfold binary_of_name. rewrite binary_vec_map. reflexivity. }
  rewrite <- List.app_assoc. intro bound.
  replace ({| moddata_init := init; moddata_mode := MD_active x offset |}) with
    ({| moddata_init := List.map compcert_byte_of_byte
          (List.map byte_of_compcert_byte init);
        moddata_mode := MD_active x offset |})
    by now rewrite compcert_bytes_roundtrip.
  eapply observe_app_success with
    (f := fun raw =>
      {| moddata_init := List.map compcert_byte_of_byte raw;
         moddata_mode := MD_active x offset |})
    (a := List.map byte_of_compcert_byte init)
    (tail := binary_of_name (List.map byte_of_compcert_byte init) ++ rest).
  - rewrite observe_map_option, parse_expr_encode by exact Offset. reflexivity.
  - intro tb. apply parse_byte_vec_encode. now rewrite List.length_map.
Qed.

Lemma assert_u32_payload_encode {A} tag
    (p : forall n, Parser (SizedList byte) byte option A n)
    encoded value rest n
    (bound : List.length ((leb128.encode_unsigned tag ++ encoded) ++ rest) <= n) :
  (tag <= 4294967295)%N ->
  printed_section_codec p encoded value ->
  observe_leb
    (runParser (assert_u32 tag &> p n) bound
      (mkSizedList ((leb128.encode_unsigned tag ++ encoded) ++ rest))) =
    Some (value, rest).
Proof.
  intros Range Codec. revert bound. rewrite <- List.app_assoc. intro bound.
  unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with
    (a := tag) (b := value) (tail := encoded ++ rest).
  - now apply parse_assert_u32_encode.
  - intro tb. apply Codec.
Qed.

Lemma data_payload2_encode init x offset rest n
    (bound : List.length
      ((leb128.encode_unsigned x ++ binary_of_expr offset ++
        binary_of_data_init init) ++ rest) <= n) :
  (x <= 4294967295)%N ->
  List.Forall instruction_prefix_codec offset ->
  (N.of_nat (List.length init) <= 4294967295)%N ->
  observe_leb
    (runParser (@parse_module_data_2 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList
        ((leb128.encode_unsigned x ++ binary_of_expr offset ++
          binary_of_data_init init) ++ rest))) =
    Some ({| moddata_init := init; moddata_mode := MD_active x offset |}, rest).
Proof.
  intros Index Offset Width. revert bound.
  replace (binary_of_data_init init) with
    (binary_of_name (List.map byte_of_compcert_byte init)).
  2: { unfold binary_of_name. rewrite binary_vec_map. reflexivity. }
  rewrite <- !List.app_assoc. intro bound.
  replace ({| moddata_init := init; moddata_mode := MD_active x offset |}) with
    ({| moddata_init := List.map compcert_byte_of_byte
          (List.map byte_of_compcert_byte init);
        moddata_mode := MD_active x offset |})
    by now rewrite compcert_bytes_roundtrip.
  unfold parse_module_data_2.
  eapply observe_app_success with
    (f := fun raw =>
      {| moddata_init := List.map compcert_byte_of_byte raw;
         moddata_mode := MD_active x offset |})
    (a := List.map byte_of_compcert_byte init)
    (tail := binary_of_name (List.map byte_of_compcert_byte init) ++ rest).
  - eapply observe_app_success with
      (f := fun es raw =>
        {| moddata_init := List.map compcert_byte_of_byte raw;
           moddata_mode := MD_active x es |})
      (a := offset)
      (tail := binary_of_expr offset ++
        binary_of_name (List.map byte_of_compcert_byte init) ++ rest).
    + rewrite observe_map_option, parse_u32_encode by exact Index. reflexivity.
    + intro tb. now apply parse_expr_encode.
  - intro tb. apply parse_byte_vec_encode. now rewrite List.length_map.
Qed.

Lemma assert_u32_payload_wrong {A n} expected actual
    (p : Parser (SizedList byte) byte option A n) rest
    (bound : List.length (leb128.encode_unsigned actual ++ rest) <= n) :
  expected <> actual ->
  (actual <= 4294967295)%N ->
  observe_leb
    (runParser (assert_u32 expected &> p) bound
      (mkSizedList (leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Different Range. apply observe_rand_none_left.
  unfold assert_u32. rewrite observe_guardM_option, parse_u32_encode by exact Range.
  cbn [option_map].
  assert (Wrong : N.eqb actual expected = false) by
    (apply N.eqb_neq; congruence).
  now rewrite Wrong.
Qed.

Lemma assert_u32_payload_wrong_byte {A n} expected actual b
    (p : Parser (SizedList byte) byte option A n) rest
    (bound : List.length (b :: rest) <= n) :
  leb128.encode_unsigned actual = b :: nil ->
  expected <> actual ->
  (actual <= 4294967295)%N ->
  observe_leb
    (runParser (assert_u32 expected &> p) bound
      (mkSizedList (b :: rest))) = None.
Proof.
  intros Encoding Different Range. revert bound.
  change (forall bound : List.length ((b :: nil) ++ rest) <= n,
    observe_leb (runParser (assert_u32 expected &> p) bound
      (mkSizedList ((b :: nil) ++ rest))) = None).
  rewrite <- Encoding. intro bound. now apply assert_u32_payload_wrong.
Qed.

Lemma data_encode d :
  data_representable d ->
  printed_section_codec
    (fun n => @parse_module_data (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_data d) d.
Proof.
  destruct d as [init [|x offset]]; intros [Width Valid] suffix n bound.
  2: { destruct Valid as [Index Offset]. destruct x as [|x].
    + assert (Selected : observe_leb
        (runParser (assert_u32 0%N &> parse_module_data_0)
          bound (mkSizedList
            (binary_of_data
              {| moddata_init := init; moddata_mode := MD_active 0%N offset |}
              ++ suffix))) =
        Some ({| moddata_init := init; moddata_mode := MD_active 0%N offset |},
          suffix)).
      { change (observe_leb (runParser (assert_u32 0%N &> parse_module_data_0)
          bound (mkSizedList
            ((leb128.encode_unsigned 0 ++
              (binary_of_expr offset ++ binary_of_data_init init)) ++ suffix))) =
          Some ({| moddata_init := init; moddata_mode := MD_active 0%N offset |},
            suffix)).
        apply assert_u32_payload_encode with
          (tag := 0%N) (encoded := binary_of_expr offset ++ binary_of_data_init init)
          (p := fun k => @parse_module_data_0
            (SizedList byte) _ option _ _ _ _ _ _ k); [lia |].
        intros tail k kb. now apply data_active_payload_encode. }
      unfold parse_module_data. rewrite !observe_alt_option, Selected.
      reflexivity.
    + assert (Selected : observe_leb
        (runParser (assert_u32 2%N &> parse_module_data_2)
          bound (mkSizedList
            (binary_of_data
              {| moddata_init := init; moddata_mode := MD_active (N.pos x) offset |}
              ++ suffix))) =
        Some ({| moddata_init := init; moddata_mode := MD_active (N.pos x) offset |},
          suffix)).
      { change (observe_leb (runParser (assert_u32 2%N &> parse_module_data_2)
          bound (mkSizedList
            ((leb128.encode_unsigned 2 ++
              (leb128.encode_unsigned (N.pos x) ++ binary_of_expr offset ++
                binary_of_data_init init)) ++ suffix))) =
          Some ({| moddata_init := init; moddata_mode := MD_active (N.pos x) offset |},
            suffix)).
        apply assert_u32_payload_encode with
          (tag := 2%N)
          (encoded := leb128.encode_unsigned (N.pos x) ++
            binary_of_expr offset ++ binary_of_data_init init)
          (p := fun k => @parse_module_data_2
            (SizedList byte) _ option _ _ _ _ _ _ k); [lia |].
        intros tail k kb. now apply data_payload2_encode. }
      unfold parse_module_data. rewrite !observe_alt_option, Selected.
      cbn [binary_of_data moddata_mode moddata_init List.app].
      erewrite assert_u32_payload_wrong_byte with (actual := 2%N) (expected := 0%N);
        [|reflexivity|discriminate|lia].
      erewrite assert_u32_payload_wrong_byte with (actual := 2%N) (expected := 1%N);
        [reflexivity|reflexivity|discriminate|lia].
  }
  assert (Selected : observe_leb
      (runParser (assert_u32 1%N &> parse_module_data_1)
        bound (mkSizedList
          (binary_of_data
            {| moddata_init := init; moddata_mode := MD_passive |} ++ suffix))) =
      Some ({| moddata_init := init; moddata_mode := MD_passive |}, suffix)).
    { change (observe_leb (runParser (assert_u32 1%N &> parse_module_data_1)
        bound (mkSizedList
          ((leb128.encode_unsigned 1 ++ binary_of_data_init init) ++ suffix))) =
        Some ({| moddata_init := init; moddata_mode := MD_passive |}, suffix)).
      apply assert_u32_payload_encode with
        (tag := 1%N) (encoded := binary_of_data_init init)
        (p := fun k => @parse_module_data_1
          (SizedList byte) _ option _ _ _ _ _ _ k); [lia |].
      intros tail k kb. revert kb.
      replace (binary_of_data_init init) with
        (binary_of_name (List.map byte_of_compcert_byte init)).
      2: { unfold binary_of_name. rewrite binary_vec_map. reflexivity. }
      intro kb. unfold parse_module_data_1.
      rewrite observe_map_option, parse_byte_vec_encode.
      - cbn [option_map]. rewrite compcert_bytes_roundtrip. reflexivity.
      - now rewrite List.length_map. }
    unfold parse_module_data. rewrite !observe_alt_option, Selected.
    cbn [binary_of_data moddata_mode moddata_init List.app].
    erewrite assert_u32_payload_wrong_byte with (actual := 1%N) (expected := 0%N);
      [reflexivity|reflexivity|discriminate|lia].
Qed.

Lemma bytevec_image_size n bs (bound : List.length bs <= n) raw rest :
  observe_leb
    (runParser (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ byte n anyTok)
      bound (mkSizedList bs)) = Some (raw, rest) ->
  (N.of_nat (List.length raw) <= 4294967295)%N /\
  List.length (binary_of_name raw) <= List.length bs - List.length rest.
Proof.
  intro Parsed. split.
  - eapply parse_vec_image in Parsed; [exact (proj2 Parsed) |].
    intros. exact I.
  - unfold binary_of_name. eapply parse_vec_print_size; [|exact Parsed].
    intros input ib b tail R. pose proof (observe_consumes _ _ _ _ _ R).
    cbn [List.length]. lia.
Qed.

Lemma data_image_size n bs (bound : List.length bs <= n) d rest :
  observe_leb
    (runParser (@parse_module_data (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (d, rest) ->
  data_representable d /\
  List.length (binary_of_data d) <= List.length bs - List.length rest.
Proof.
  unfold parse_module_data. intro Parsed.
  repeat (apply observe_alt_inv in Parsed;
    destruct Parsed as [Parsed|Parsed]).
  all: apply observe_rand_inv in Parsed;
    destruct Parsed as [tag [tail [tb [Tag Parsed]]]];
    pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
  - unfold parse_module_data_0 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [raw [middle [mb [Parsed [Raw Equal]]]]]].
    apply observe_map_inv in Parsed.
    destruct Parsed as [offset [Offset <-]]. subst d.
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    destruct (bytevec_image_size _ _ _ _ _ Raw) as [Count RS].
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ Raw).
    split.
    + split; [cbn [moddata_init]; now rewrite List.length_map |].
      split; [lia |exact OC].
    + change (List.length
        (x00 :: binary_of_expr offset ++
          binary_of_data_init (List.map compcert_byte_of_byte raw)) <=
        List.length bs - List.length rest).
      rewrite binary_of_data_init_bytes. cbn [List.length].
      rewrite List.length_app. lia.
  - unfold parse_module_data_1 in Parsed.
    apply observe_map_inv in Parsed.
    destruct Parsed as [raw [Raw <-]].
    destruct (bytevec_image_size _ _ _ _ _ Raw) as [Count RS].
    pose proof (observe_consumes _ _ _ _ _ Raw).
    split.
    + split; [cbn [moddata_init]; now rewrite List.length_map |exact I].
    + change (List.length
        (x01 :: binary_of_data_init (List.map compcert_byte_of_byte raw)) <=
        List.length bs - List.length rest).
      rewrite binary_of_data_init_bytes. cbn [List.length]. lia.
  - unfold parse_module_data_2 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [raw [last [lb [Parsed [Raw Equal]]]]]].
    apply observe_app_inv in Parsed.
    destruct Parsed as [g [offset [middle [mb [Parsed [Offset F]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [x [Index <-]].
    subst f d.
    pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
    pose proof (parse_u32_print_size _ _ _ _ _ Index) as IS.
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    destruct (bytevec_image_size _ _ _ _ _ Raw) as [Count RS].
    pose proof (observe_consumes _ _ _ _ _ Index).
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ Raw).
    split.
    + split; [cbn [moddata_init]; now rewrite List.length_map |].
      split; assumption.
    + destruct x as [|x]; unfold binary_of_data;
        cbn [moddata_init moddata_mode].
      all: fold binary_of_data_init.
      all: rewrite binary_of_data_init_bytes.
      all: unfold binary_of_memidx, binary_of_idx, binary_of_u32, binary_of_N.
      all: cbn [List.length]; rewrite !List.length_app; lia.
Qed.

Lemma image_codec_data :
  parser_image_codec
    (fun n => @parse_module_data (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_data.
Proof.
  intros n bs bound d rest Parsed.
  destruct (data_image_size _ _ _ _ _ Parsed) as [Valid Size].
  split; [now apply data_encode |exact Size].
Qed.

Lemma image_codec_datasec :
  parser_image_codec
    (fun n => @parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_datasec.
Proof.
  unfold parse_datasec, binary_of_datasec.
  apply image_codec_section, image_codec_vec, image_codec_data.
Qed.

Lemma printed_codec_map {A B}
    (p : forall n, Parser (SizedList byte) byte option A n)
    bytes a (f : A -> B) :
  printed_section_codec p bytes a ->
  printed_section_codec (fun n => Combinators.map f (p n)) bytes (f a).
Proof.
  intros Codec rest n bound.
  rewrite observe_map_option, Codec. reflexivity.
Qed.

Lemma printed_codec_app {A B}
    (p : forall n, Parser (SizedList byte) byte option (A -> B) n)
    (q : forall n, Parser (SizedList byte) byte option A n)
    ep eq f a :
  printed_section_codec p ep f ->
  printed_section_codec q eq a ->
  printed_section_codec (fun n => Combinators.app (p n) (q n))
    (ep ++ eq) (f a).
Proof.
  intros P Q rest n bound. revert bound. rewrite <- List.app_assoc. intro bound.
  eapply observe_app_success with (f := f) (a := a) (tail := eq ++ rest).
  - apply P.
  - intro tb. apply Q.
Qed.

Definition element_representable e : Prop :=
  List.Forall (List.Forall instruction_prefix_codec) (modelem_init e) /\
  (N.of_nat (List.length (modelem_init e)) <= 4294967295)%N /\
  match modelem_mode e with
  | ME_active x offset =>
      (x <= 4294967295)%N /\ List.Forall instruction_prefix_codec offset
  | _ => True
  end.

Lemma to_ref_func_some es x :
  to_ref_func es = Some x -> es = BI_ref_func x :: nil.
Proof.
  destruct es as [|be [|be' rest]]; try discriminate.
  all: destruct be; try discriminate; intro Equal; inversion Equal; reflexivity.
Qed.

Lemma ref_indices_shape exprs indices :
  those (List.map to_ref_func exprs) = Some indices ->
  exprs = List.map (fun x => BI_ref_func x :: nil) indices.
Proof.
  rewrite <- those_those0. revert indices.
  induction exprs as [|es exprs IH]; intro indices.
  - cbn [List.map those0]. intro Equal. inversion Equal. reflexivity.
  - cbn [List.map those0].
    destruct (to_ref_func es) as [x|] eqn:Head; [|discriminate].
    destruct (those0 (List.map to_ref_func exprs)) as [tail|] eqn:Tail;
      [|discriminate].
    intro Equal. inversion Equal; subst indices.
    apply to_ref_func_some in Head. subst es.
    cbn [List.map]. f_equal. apply IH. reflexivity.
Qed.

Lemma element_indices_shape e indices :
  elem_function_indices e = Some indices ->
  modelem_type e = T_funcref /\
  modelem_init e = List.map (fun x => BI_ref_func x :: nil) indices.
Proof.
  unfold elem_function_indices.
  destruct (eqtype.eq_op (modelem_type e) T_funcref) eqn:RefType;
    [|discriminate].
  intro Indices. split.
  - exact (ssrbool.elimT (eqtype.eqP) RefType).
  - apply ref_indices_shape. exact Indices.
Qed.

Lemma element_indices_valid e indices :
  element_representable e ->
  elem_function_indices e = Some indices ->
  List.Forall (fun x => (x <= 4294967295)%N) indices /\
  (N.of_nat (List.length indices) <= 4294967295)%N.
Proof.
  intros [Exprs [Count Mode]] Indices.
  destruct (element_indices_shape _ _ Indices) as [RefType Shape].
  rewrite Shape, List.length_map in Count.
  rewrite Shape in Exprs. split; [|exact Count].
  apply List.Forall_forall. intros x Member.
  rewrite List.Forall_forall in Exprs.
  specialize (Exprs _ (List.in_map (fun x => BI_ref_func x :: nil) _ _ Member)).
  inversion Exprs; subst. now apply ref_func_codec_index.
Qed.

Lemma element_ref_indices indices mode :
  elem_function_indices
    {| modelem_type := T_funcref;
       modelem_init := List.map (fun x => BI_ref_func x :: nil) indices;
       modelem_mode := mode |} = Some indices.
Proof.
  unfold elem_function_indices. cbn [modelem_type modelem_init].
  change (those (List.map to_ref_func
    (List.map (fun x => BI_ref_func x :: nil) indices)) = Some indices).
  rewrite <- those_those0.
  induction indices as [|x indices IH]; [reflexivity |].
  cbn [List.map to_ref_func those0]. now rewrite IH.
Qed.

Lemma expression_vector_encode exprs :
  List.Forall (List.Forall instruction_prefix_codec) exprs ->
  (N.of_nat (List.length exprs) <= 4294967295)%N ->
  printed_section_codec
    (fun n => @parse_vec (SizedList byte) _ option _ _ _ _ _ _ expr n parse_expr)
    (binary_of_vec binary_of_expr exprs) exprs.
Proof.
  intros Exprs Count rest n bound.
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := List.Forall instruction_prefix_codec).
  - intros body Valid suffix tb. now apply parse_expr_encode.
  - exact Exprs.
  - exact Count.
Qed.

Lemma printed_codec_app2 {A B C}
    {p : forall n, Parser (SizedList byte) byte option A n}
    {q : forall n, Parser (SizedList byte) byte option B n}
    {ep eq a b} (f : A -> B -> C) :
  printed_section_codec p ep a ->
  printed_section_codec q eq b ->
  printed_section_codec (fun n => (f <$> p n) <*> q n) (ep ++ eq) (f a b).
Proof.
  intros P Q. exact (printed_codec_app _ _ _ _ _ _
    (printed_codec_map _ _ _ f P) Q).
Qed.

Lemma printed_codec_app3 {A B C D}
    {p : forall n, Parser (SizedList byte) byte option A n}
    {q : forall n, Parser (SizedList byte) byte option B n}
    {r : forall n, Parser (SizedList byte) byte option C n}
    {ep eq er a b c} (f : A -> B -> C -> D) :
  printed_section_codec p ep a ->
  printed_section_codec q eq b ->
  printed_section_codec r er c ->
  printed_section_codec (fun n => ((f <$> p n) <*> q n) <*> r n)
    ((ep ++ eq) ++ er) (f a b c).
Proof.
  intros P Q R. exact (printed_codec_app _ _ _ _ _ _
    (printed_codec_app2 f P Q) R).
Qed.

Lemma printed_codec_app4 {A B C D E}
    {p : forall n, Parser (SizedList byte) byte option A n}
    {q : forall n, Parser (SizedList byte) byte option B n}
    {r : forall n, Parser (SizedList byte) byte option C n}
    {s : forall n, Parser (SizedList byte) byte option D n}
    {ep eq er es a b c d} (f : A -> B -> C -> D -> E) :
  printed_section_codec p ep a ->
  printed_section_codec q eq b ->
  printed_section_codec r er c ->
  printed_section_codec s es d ->
  printed_section_codec (fun n => (((f <$> p n) <*> q n) <*> r n) <*> s n)
    (((ep ++ eq) ++ er) ++ es) (f a b c d).
Proof.
  intros P Q R S. exact (printed_codec_app _ _ _ _ _ _
    (printed_codec_app3 f P Q R) S).
Qed.

Inductive element_format := EF0 | EF1 | EF2 | EF3 | EF4 | EF5 | EF6 | EF7.

Definition element_tag format :=
  match format with
  | EF0 => x00 | EF1 => x01 | EF2 => x02 | EF3 => x03
  | EF4 => x04 | EF5 => x05 | EF6 => x06 | EF7 => x07
  end.

Definition element_payload format n :
    Parser (SizedList byte) byte option module_element n :=
  match format with
  | EF0 => parse_module_element_0 | EF1 => parse_module_element_1
  | EF2 => parse_module_element_2 | EF3 => parse_module_element_3
  | EF4 => parse_module_element_4 | EF5 => parse_module_element_5
  | EF6 => parse_module_element_6 | EF7 => parse_module_element_7
  end.

Lemma element_branch_codec format bytes e :
  printed_section_codec (element_payload format) bytes e ->
  printed_section_codec
    (fun n => @parse_module_element (SizedList byte) _ option _ _ _ _ _ _ n)
    (element_tag format :: bytes) e.
Proof.
  intros Codec rest n bound.
  assert (Selected : observe_leb
    (runParser
      (assert_u32 (Byte.to_N (element_tag format)) &> element_payload format n)
      bound (mkSizedList ((element_tag format :: bytes) ++ rest))) =
    Some (e, rest)).
  { pose proof (encode_unsigned_small_byte (element_tag format)) as Enc.
    assert (Small : (Byte.to_N (element_tag format) < 128)%N)
      by (destruct format; vm_compute; reflexivity).
    specialize (Enc Small).
    revert bound. change
      (forall bound : List.length
        (((element_tag format :: nil) ++ bytes) ++ rest) <= n,
       observe_leb
        (runParser
          (assert_u32 (Byte.to_N (element_tag format)) &>
           element_payload format n)
          bound (mkSizedList (((element_tag format :: nil) ++ bytes) ++ rest))) =
       Some (e, rest)).
    rewrite <- Enc. intro bound.
    apply assert_u32_payload_encode with (tag := Byte.to_N (element_tag format))
      (encoded := bytes) (p := element_payload format); [lia|exact Codec]. }
  destruct format; cbn [element_tag element_payload Byte.to_N List.app]
      in Selected |- *;
    unfold parse_module_element; rewrite !observe_alt_option, Selected.
  all: repeat first
    [ erewrite assert_u32_payload_wrong_byte with
        (actual := 1%N) (b := x01) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 2%N) (b := x02) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 3%N) (b := x03) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 4%N) (b := x04) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 5%N) (b := x05) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 6%N) (b := x06) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia]
    | erewrite assert_u32_payload_wrong_byte with
        (actual := 7%N) (b := x07) (rest := bytes ++ rest);
        [idtac|reflexivity|discriminate|lia] ]; reflexivity.
Qed.

Lemma expression_codec body :
  List.Forall instruction_prefix_codec body ->
  printed_section_codec
    (fun n => @parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_expr body) body.
Proof. intros Valid rest n bound. now apply parse_expr_encode. Qed.

Lemma index_codec x :
  (x <= 4294967295)%N ->
  printed_section_codec
    (fun n => @parse_u32_as_N (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_idx x) x.
Proof. intros Valid rest n bound. now apply parse_u32_encode. Qed.

Lemma index_vector_codec indices :
  List.Forall (fun x => (x <= 4294967295)%N) indices ->
  (N.of_nat (List.length indices) <= 4294967295)%N ->
  printed_section_codec
    (fun n => @parse_vec (SizedList byte) _ option _ _ _ _ _ _ N n parse_u32_as_N)
    (binary_of_vec binary_of_funcidx indices) indices.
Proof. intros Valid Count rest n bound. now apply parse_index_vector_encode. Qed.

Lemma elemkind_codec :
  printed_section_codec
    (fun n => @parse_elemkind (SizedList byte) _ option _ _ _ _ _ _ n)
    (x00 :: nil) T_funcref.
Proof. intros rest n bound. reflexivity. Qed.

Lemma reference_codec ref :
  printed_section_codec
    (fun n => @parse_reference_type (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_reference_type ref :: nil) ref.
Proof. intros rest n bound. apply parse_reference_type_encode. Qed.

Lemma element_payload6_codec ref init x offset :
  (x <= 4294967295)%N ->
  List.Forall instruction_prefix_codec offset ->
  List.Forall (List.Forall instruction_prefix_codec) init ->
  (N.of_nat (List.length init) <= 4294967295)%N ->
  printed_section_codec (element_payload EF6)
    (binary_of_tableidx x ++ binary_of_expr offset ++
      binary_of_reference_type ref :: binary_of_vec binary_of_expr init)
    {| modelem_type := ref; modelem_init := init;
       modelem_mode := ME_active x offset |}.
Proof.
  intros Index Offset Init Count.
  pose proof (printed_codec_app4
    (fun x es t els =>
      {| modelem_type := t; modelem_init := els;
         modelem_mode := ME_active x es |})
    (index_codec x Index) (expression_codec offset Offset)
    (reference_codec ref) (expression_vector_encode init Init Count)) as Codec.
  rewrite <- !List.app_assoc in Codec. exact Codec.
Qed.

Lemma element_encode e :
  element_representable e ->
  printed_section_codec
    (fun n => @parse_module_element (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_module_elem e) e.
Proof.
  intro Valid.
  destruct (elem_function_indices e) as [indices|] eqn:Indices.
  - destruct (element_indices_shape _ _ Indices) as [RefType Shape].
    destruct (element_indices_valid _ _ Valid Indices) as [Ranges CountIds].
    pose proof (index_vector_codec indices Ranges CountIds) as IC.
    destruct e as [ref init mode]. cbn [modelem_type modelem_init] in RefType, Shape.
    subst ref init.
    unfold binary_of_module_elem. rewrite element_ref_indices.
    destruct Valid as [Init [Count Mode]].
    destruct mode as [|x offset|].
    + apply (element_branch_codec EF1).
      exact (printed_codec_app2
        (fun t ids =>
          {| modelem_type := t;
             modelem_init := List.map (fun x => BI_ref_func x :: nil) ids;
             modelem_mode := ME_passive |}) elemkind_codec IC).
    + destruct Mode as [Index Offset].
      destruct x as [|x].
      * apply (element_branch_codec EF0).
        exact (printed_codec_app2
          (fun es ids =>
            {| modelem_type := T_funcref;
               modelem_init := List.map (fun x => BI_ref_func x :: nil) ids;
               modelem_mode := ME_active 0%N es |})
          (expression_codec offset Offset) IC).
      * apply (element_branch_codec EF2).
        pose proof (printed_codec_app4
          (fun x es t ids =>
            {| modelem_type := t;
               modelem_init := List.map (fun x => BI_ref_func x :: nil) ids;
               modelem_mode := ME_active x es |})
          (index_codec (N.pos x) Index) (expression_codec offset Offset)
          elemkind_codec IC) as Codec.
        rewrite <- !List.app_assoc in Codec. exact Codec.
    + apply (element_branch_codec EF3).
      exact (printed_codec_app2
        (fun t ids =>
          {| modelem_type := t;
             modelem_init := List.map (fun x => BI_ref_func x :: nil) ids;
             modelem_mode := ME_declarative |}) elemkind_codec IC).
  - destruct e as [ref init mode].
    destruct Valid as [Init [Count Mode]].
    cbn [modelem_init modelem_mode] in Init, Count, Mode.
    pose proof (expression_vector_encode init Init Count) as EC.
    unfold binary_of_module_elem. rewrite Indices.
    destruct mode as [|x offset|].
    + apply (element_branch_codec EF5).
      exact (printed_codec_app2
        (fun t els =>
          {| modelem_type := t; modelem_init := els;
             modelem_mode := ME_passive |}) (reference_codec ref) EC).
    + destruct Mode as [Index Offset].
      destruct x as [|x]; [destruct ref|].
      * apply (element_branch_codec EF4).
        exact (printed_codec_app2
          (fun es els =>
            {| modelem_type := T_funcref; modelem_init := els;
               modelem_mode := ME_active 0%N es |})
          (expression_codec offset Offset) EC).
      * apply (element_branch_codec EF6).
        now apply element_payload6_codec.
      * apply (element_branch_codec EF6).
        now apply element_payload6_codec.
    + apply (element_branch_codec EF7).
      exact (printed_codec_app2
          (fun t els =>
          {| modelem_type := t; modelem_init := els;
             modelem_mode := ME_declarative |}) (reference_codec ref) EC).
Qed.

Lemma binary_vector_size_mono {A} (f g : A -> list byte) xs :
  (forall x, List.In x xs -> List.length (f x) <= List.length (g x)) ->
  List.length (binary_of_vec f xs) <= List.length (binary_of_vec g xs).
Proof.
  intro Elements. unfold binary_of_vec. rewrite !List.length_app.
  assert (Payload :
    List.length (List.concat (List.map f xs)) <=
    List.length (List.concat (List.map g xs))).
  { induction xs as [|x xs IH]; [reflexivity |].
    cbn [List.map List.concat]. rewrite !List.length_app.
    pose proof (Elements x (or_introl eq_refl)).
    assert (Tail : forall y, List.In y xs ->
      List.length (f y) <= List.length (g y)) by
      (intros; apply Elements; now right).
    specialize (IH Tail). lia. }
  lia.
Qed.

Lemma element_indices_size e indices :
  elem_function_indices e = Some indices ->
  List.length (binary_of_vec binary_of_funcidx indices) <=
  List.length (binary_of_vec binary_of_expr (modelem_init e)).
Proof.
  intro Indices. destruct (element_indices_shape _ _ Indices) as [_ Shape].
  rewrite Shape, binary_vec_map. apply binary_vector_size_mono.
  intros x Member.
  unfold binary_of_expr, binary_of_be, binary_of_funcidx, binary_of_idx,
    binary_of_u32, binary_of_N, encoded_list.
  cbn [List.map List.concat].
  rewrite List.app_nil_r. unfold seq.cat.
  change (List.length (leb128.encode_unsigned x) <=
    List.length ((xd2 :: leb128.encode_unsigned x) ++ (x0b :: nil))).
  cbn [List.length]. rewrite List.length_app. cbn [List.length]. lia.
Qed.

Lemma element_expression_size ref init mode :
  List.length (binary_of_module_elem
    {| modelem_type := ref; modelem_init := init; modelem_mode := mode |}) <=
  match mode with
  | ME_active x offset =>
      2 + List.length (binary_of_tableidx x) +
        List.length (binary_of_expr offset) +
        List.length (binary_of_vec binary_of_expr init)
  | _ => 2 + List.length (binary_of_vec binary_of_expr init)
  end.
Proof.
  destruct (elem_function_indices
    {| modelem_type := ref; modelem_init := init; modelem_mode := mode |})
    as [indices|] eqn:Indices.
  - pose proof (element_indices_size _ _ Indices) as Smaller.
    cbn [modelem_init] in Smaller.
    unfold binary_of_module_elem. rewrite Indices.
    destruct mode as [|[|x] offset|]; cbn [modelem_mode List.length];
      repeat rewrite List.length_app; cbn [List.length]; lia.
  - unfold binary_of_module_elem. rewrite Indices.
    destruct mode as [|[|x] offset|]; try destruct ref;
      cbn [modelem_mode modelem_type modelem_init List.length];
      repeat rewrite List.length_app; cbn [List.length]; lia.
Qed.

Lemma element_zero_expression_size init offset :
  List.length (binary_of_module_elem
    {| modelem_type := T_funcref; modelem_init := init;
       modelem_mode := ME_active 0%N offset |}) <=
  1 + List.length (binary_of_expr offset) +
    List.length (binary_of_vec binary_of_expr init).
Proof.
  destruct (elem_function_indices
    {| modelem_type := T_funcref; modelem_init := init;
       modelem_mode := ME_active 0%N offset |}) as [indices|] eqn:Indices.
  - pose proof (element_indices_size _ _ Indices) as Smaller.
    cbn [modelem_init] in Smaller.
    unfold binary_of_module_elem. rewrite Indices.
    cbn [modelem_mode List.length]. rewrite List.length_app. lia.
  - unfold binary_of_module_elem. rewrite Indices.
    cbn [modelem_mode modelem_type modelem_init List.length].
    rewrite List.length_app. lia.
Qed.

Lemma element_ref_form_size indices mode :
  List.length (binary_of_module_elem
    {| modelem_type := T_funcref;
       modelem_init := List.map (fun x => BI_ref_func x :: nil) indices;
       modelem_mode := mode |}) <=
  match mode with
  | ME_active x offset =>
      2 + List.length (binary_of_tableidx x) +
        List.length (binary_of_expr offset) +
        List.length (binary_of_vec binary_of_funcidx indices)
  | _ => 2 + List.length (binary_of_vec binary_of_funcidx indices)
  end.
Proof.
  unfold binary_of_module_elem. rewrite element_ref_indices.
  destruct mode as [|[|x] offset|]; cbn [modelem_mode List.length];
    repeat rewrite List.length_app; cbn [List.length]; lia.
Qed.

Lemma ref_initializers_valid indices :
  List.Forall (fun x => (x <= 4294967295)%N) indices ->
  List.Forall (List.Forall instruction_prefix_codec)
    (List.map (fun x => BI_ref_func x :: nil) indices).
Proof.
  intro Ranges. induction Ranges as [|x indices Range Ranges IH]; constructor.
  - constructor; [exact (instruction_prefix_codec_direct_index DRefFunc x Range)|].
    constructor.
  - exact IH.
Qed.

Lemma expression_vector_image_size n bs (bound : List.length bs <= n) es rest :
  observe_leb
    (runParser (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ expr n parse_expr)
      bound (mkSizedList bs)) = Some (es, rest) ->
  List.Forall (List.Forall instruction_prefix_codec) es /\
  (N.of_nat (List.length es) <= 4294967295)%N /\
  List.length (binary_of_vec binary_of_expr es) <=
    List.length bs - List.length rest.
Proof.
  intro Parsed. split.
  - eapply parse_vec_image in Parsed; [exact (proj1 Parsed)|].
    intros input ib body tail R. exact (proj1 (parse_expr_image _ _ _ _ _ R)).
  - split.
    + eapply parse_vec_image in Parsed; [exact (proj2 Parsed)|].
      intros. exact I.
    + exact (proj2 (image_codec_vec _ _ image_codec_expression _ _ _ _ _ Parsed)).
Qed.

Lemma element_image_size n bs (bound : List.length bs <= n) e rest :
  observe_leb
    (runParser (@parse_module_element (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (e, rest) ->
  element_representable e /\
  List.length (binary_of_module_elem e) <= List.length bs - List.length rest.
Proof.
  unfold parse_module_element. intro Parsed.
  repeat (apply observe_alt_inv in Parsed; destruct Parsed as [Parsed|Parsed]).
  all: apply observe_rand_inv in Parsed;
    destruct Parsed as [tag [tail [tb [Tag Parsed]]]];
    pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
  - unfold parse_module_element_0 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [ids [middle [mb [Parsed [IDs Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [offset [Offset <-]].
    subst e.
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    destruct (parse_index_vector_image _ _ _ _ _ IDs) as [Ranges Count].
    pose proof (parse_index_vector_print_size _ _ _ _ _ IDs) as VS.
    change (List.length (binary_of_vec binary_of_funcidx ids) <=
      List.length middle - List.length rest) in VS.
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ IDs).
    split.
    + split; [now apply ref_initializers_valid|].
      split; [cbn [modelem_init]; now rewrite List.length_map|].
      split; [lia|exact OC].
    + unfold binary_of_module_elem. rewrite element_ref_indices.
      cbn [modelem_mode List.length]. rewrite List.length_app. lia.
  - unfold parse_module_element_1 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [ids [middle [mb [Parsed [IDs Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [ref [Ref <-]].
    subst e. unfold parse_elemkind in Ref.
    apply observe_map_inv in Ref. destruct Ref as [b [Ref Equal]].
    cbn in Equal. subst ref.
    destruct (parse_index_vector_image _ _ _ _ _ IDs) as [Ranges Count].
    pose proof (parse_index_vector_print_size _ _ _ _ _ IDs) as VS.
    change (List.length (binary_of_vec binary_of_funcidx ids) <=
      List.length middle - List.length rest) in VS.
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ IDs).
    split.
    + split; [now apply ref_initializers_valid|].
      split; [cbn [modelem_init]; now rewrite List.length_map|exact I].
    + pose proof (element_ref_form_size ids ME_passive) as Printed.
      cbn -[binary_of_module_elem binary_of_vec binary_of_funcidx binary_of_expr]
        in Printed. lia.
  - unfold parse_module_element_2 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [ids [last [lb [Parsed [IDs Equal]]]]]].
    apply observe_app_inv in Parsed.
    destruct Parsed as [g [ref [third [rb [Parsed [Ref F]]]]]].
    apply observe_app_inv in Parsed.
    destruct Parsed as [h [offset [middle [mb [Parsed [Offset G]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [x [Index <-]].
    subst g f e. unfold parse_elemkind in Ref.
    apply observe_map_inv in Ref. destruct Ref as [b [Ref Equal]].
    cbn in Equal. subst ref.
    destruct (parse_index_vector_image _ _ _ _ _ IDs) as [Ranges Count].
    pose proof (parse_index_vector_print_size _ _ _ _ _ IDs) as VS.
    change (List.length (binary_of_vec binary_of_funcidx ids) <=
      List.length last - List.length rest) in VS.
    pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
    pose proof (parse_u32_print_size _ _ _ _ _ Index) as IS.
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    pose proof (observe_consumes _ _ _ _ _ Index).
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ IDs).
    split.
    + split; [now apply ref_initializers_valid|].
      split; [cbn [modelem_init]; now rewrite List.length_map|].
      split; assumption.
    + pose proof (element_ref_form_size ids (ME_active x offset)) as Printed.
      change (List.length (binary_of_module_elem
        {| modelem_type := T_funcref;
           modelem_init := List.map (fun x => BI_ref_func x :: nil) ids;
           modelem_mode := ME_active x offset |}) <=
        2 + List.length (leb128.encode_unsigned x) +
          List.length (binary_of_expr offset) +
          List.length (binary_of_vec binary_of_funcidx ids)) in Printed.
      lia.
  - unfold parse_module_element_3 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [ids [middle [mb [Parsed [IDs Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [ref [Ref <-]].
    subst e. unfold parse_elemkind in Ref.
    apply observe_map_inv in Ref. destruct Ref as [b [Ref Equal]].
    cbn in Equal. subst ref.
    destruct (parse_index_vector_image _ _ _ _ _ IDs) as [Ranges Count].
    pose proof (parse_index_vector_print_size _ _ _ _ _ IDs) as VS.
    change (List.length (binary_of_vec binary_of_funcidx ids) <=
      List.length middle - List.length rest) in VS.
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ IDs).
    split.
    + split; [now apply ref_initializers_valid|].
      split; [cbn [modelem_init]; now rewrite List.length_map|exact I].
    + pose proof (element_ref_form_size ids ME_declarative) as Printed.
      cbn -[binary_of_module_elem binary_of_vec binary_of_funcidx binary_of_expr]
        in Printed. lia.
  - unfold parse_module_element_4 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [init [middle [mb [Parsed [Init Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [offset [Offset <-]].
    subst e.
    destruct (expression_vector_image_size _ _ _ _ _ Init) as [IC [Count VS]].
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ Init).
    split.
    + split; [exact IC|]. split; [exact Count|].
      split; [lia|exact OC].
    + pose proof (element_zero_expression_size init offset) as Printed. lia.
  - unfold parse_module_element_5 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [init [middle [mb [Parsed [Init Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [ref [Ref <-]].
    subst e.
    destruct (expression_vector_image_size _ _ _ _ _ Init) as [IC [Count VS]].
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ Init).
    split.
    + split; [exact IC|]. split; [exact Count|exact I].
    + pose proof (element_expression_size ref init ME_passive) as Printed.
      cbn -[binary_of_module_elem binary_of_vec binary_of_funcidx binary_of_expr]
        in Printed. lia.
  - unfold parse_module_element_6 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [init [last [lb [Parsed [Init Equal]]]]]].
    apply observe_app_inv in Parsed.
    destruct Parsed as [g [ref [third [rb [Parsed [Ref F]]]]]].
    apply observe_app_inv in Parsed.
    destruct Parsed as [h [offset [middle [mb [Parsed [Offset G]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [x [Index <-]].
    subst g f e.
    destruct (expression_vector_image_size _ _ _ _ _ Init) as [IC [Count VS]].
    pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
    pose proof (parse_u32_print_size _ _ _ _ _ Index) as IS.
    destruct (parse_expr_image _ _ _ _ _ Offset) as [OC OS].
    pose proof (observe_consumes _ _ _ _ _ Index).
    pose proof (observe_consumes _ _ _ _ _ Offset).
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ Init).
    split.
    + split; [exact IC|]. split; [exact Count|].
      split; assumption.
    + pose proof (element_expression_size ref init (ME_active x offset)) as Printed.
      change (List.length (binary_of_module_elem
        {| modelem_type := ref; modelem_init := init;
           modelem_mode := ME_active x offset |}) <=
        2 + List.length (leb128.encode_unsigned x) +
          List.length (binary_of_expr offset) +
          List.length (binary_of_vec binary_of_expr init)) in Printed.
      lia.
  - unfold parse_module_element_7 in Parsed.
    apply observe_app_inv in Parsed.
    destruct Parsed as [f [init [middle [mb [Parsed [Init Equal]]]]]].
    apply observe_map_inv in Parsed. destruct Parsed as [ref [Ref <-]].
    subst e.
    destruct (expression_vector_image_size _ _ _ _ _ Init) as [IC [Count VS]].
    pose proof (observe_consumes _ _ _ _ _ Ref).
    pose proof (observe_consumes _ _ _ _ _ Init).
    split.
    + split; [exact IC|]. split; [exact Count|exact I].
    + pose proof (element_expression_size ref init ME_declarative) as Printed.
      cbn -[binary_of_module_elem binary_of_vec binary_of_funcidx binary_of_expr]
        in Printed. lia.
Qed.

Lemma image_codec_element :
  parser_image_codec
    (fun n => @parse_module_element (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_module_elem.
Proof.
  intros n bs bound e rest Parsed.
  destruct (element_image_size _ _ _ _ _ Parsed) as [Valid Size].
  split; [now apply element_encode|exact Size].
Qed.

Lemma image_codec_elemsec :
  parser_image_codec
    (fun n => @parse_elemsec (SizedList byte) _ option _ _ _ _ _ _ n)
    binary_of_elemsec.
Proof.
  unfold parse_elemsec, binary_of_elemsec.
  apply image_codec_section, image_codec_vec, image_codec_element.
Qed.
