(** Whole-module parser/printer roundtrips, including optional and custom
    sections and reconstruction of the separate function and code sections. *)
From Wasm Require Import binary_format_parser_core_properties binary_format_parser
  binary_format_printer datatypes datatypes_properties leb128_properties list_extra.
From Wasm Require Import binary_format_module_codecs.
From Stdlib Require Import ZArith Lia Strings.Byte NArith.Nnat Arith.Peano_dec.
From parseque Require Import Parseque.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition parser_values {A n}
    (p : Parser (SizedList byte) byte option A n) (P : A -> Prop) : Prop :=
  forall m (bound : m <= n) (input : SizedList byte m) s,
    runParser p bound input = Some s -> P (Success.value s).

Lemma parser_values_lower {A m n} (below : m < n)
    (p : Parser (SizedList byte) byte option A n) P :
  parser_values p P ->
  parser_values (Combinators.lt_lower below p) P.
Proof. intros H k bound input s R. eapply H. exact R. Qed.

Lemma iterater_fuel_values {A} fuel :
  forall n (below : n < fuel)
    (p : Parser (SizedList byte) byte option A n)
    (op : Parser (SizedList byte) byte option (A -> A) n) P,
  parser_values p P ->
  parser_values op (fun f => forall a, f a = a) ->
  parser_values
    (call
      (@FixBox (@RChain (SizedList byte) byte option A)
        (fun n rec op val => alt (iterater_aux n rec op val) val) fuel)
      below op p) P.
Proof.
  induction fuel as [|fuel IH]; intros n below p op P Seed Identity;
    [lia|].
  intros m bound input s Parsed.
  cbn [FixBox call] in Parsed.
  rewrite run_alt_option in Parsed.
  destruct (runParser
    (iterater_aux n
      (MkBox
        (fun k ltkn =>
          call
            (@FixBox (@RChain (SizedList byte) byte option A)
              (fun n rec op val => alt (iterater_aux n rec op val) val) fuel)
            (Nat.le_trans _ _ _ ltkn (le_S_n _ _ below)))) op p)
    bound input) as [r|] eqn:Recursive.
  - inversion Parsed; subst r. clear Parsed.
    unfold iterater_aux in Recursive. cbn [runParser] in Recursive.
    destruct (runParser op bound input) as [sop|] eqn:Op; [|discriminate].
    cbn in Recursive.
    match type of Recursive with
    | context [runParser ?q ?b ?i] =>
      destruct (runParser q b i) as [res|] eqn:Rec
    end; [|discriminate].
    inversion Recursive; subst s.
    destruct res as [v k Small left].
    cbn [Success.value Success.lt_lift Success.le_lift Success.map].
    rewrite (Identity _ _ _ _ Op).
    refine (IH _ _ _ _ P _ _ _ _ _ _ Rec).
    + apply parser_values_lower. exact Seed.
    + apply parser_values_lower. exact Identity.
  - eapply Seed. exact Parsed.
Qed.

Lemma custom_before_values {A n}
    (p : Parser (SizedList byte) byte option A n) P :
  parser_values p P ->
  parser_values (parse_with_customsec_star_before p) P.
Proof.
  intro Seed. unfold parse_with_customsec_star_before, iterater, Fix,
    Induction.extract.
  apply iterater_fuel_values; [exact Seed|].
  intros m bound input s Parsed.
  unfold parse_customsec_forget in Parsed. rewrite run_map_option in Parsed.
  destruct (runParser parse_customsec bound input) as [r|]; [|discriminate].
  inversion Parsed; subst s. reflexivity.
Qed.

Definition operator_values {A n}
    (op : Box (Parser (SizedList byte) byte option (A -> A)) n)
    (P : A -> Prop) : Prop :=
  forall k (below : k < n),
    parser_values (call op below) (fun f => forall a, P a -> P (f a)).

Lemma schainl_fuel_values {A} fuel :
  forall n (below : n < fuel)
    (seed : Success.Success (SizedList byte) byte A n)
    (op : Box (Parser (SizedList byte) byte option (A -> A)) n) P,
  P (Success.value seed) ->
  operator_values op P ->
  forall result,
    call
      (@FixBox (@LChain (SizedList byte) byte option A)
        (fun n rec sa operators =>
          Category.alt (schainl_aux n rec sa operators) (fun _ => Some sa)) fuel)
      below seed op = Some result ->
    P (Success.value result).
Proof.
  induction fuel as [|fuel IH]; intros n below seed op P Seed Operators result Parsed;
    [lia|].
  cbn [FixBox call] in Parsed.
  destruct (schainl_aux n
    (MkBox
      (fun k ltkn =>
        call
          (@FixBox (@LChain (SizedList byte) byte option A)
            (fun n rec sa operators =>
              Category.alt (schainl_aux n rec sa operators)
                (fun _ => Some sa)) fuel)
          (Nat.le_trans _ _ _ ltkn (le_S_n _ _ below)))) seed op)
    as [r|] eqn:Recursive; cbn in Parsed.
  - inversion Parsed; subst r. clear Parsed.
    unfold schainl_aux in Recursive.
    destruct (runParser (call op (Success.small seed)) (Nat.le_refl _)
      (Success.leftovers seed)) as [sop|] eqn:Op; [|discriminate].
    cbn in Recursive.
    match type of Recursive with
    | context [call ?rec ?b ?s ?o] =>
      destruct (call rec b s o) as [res|] eqn:Rec
    end; [|discriminate].
    inversion Recursive; subst result.
    destruct res as [v k Small left].
    cbn [Success.value Success.lt_lift Success.le_lift].
    refine (IH _ _ _ _ P _ _ _ Rec).
    + cbn [Success.value Success.map].
      exact (Operators _ _ _ _ _ _ Op _ Seed).
    + intros k' below'. exact (Operators _ _).
  - inversion Parsed; subst result. exact Seed.
Qed.

Lemma custom_after_values {A n}
    (p : Parser (SizedList byte) byte option A n) P :
  parser_values p P ->
  parser_values (parse_with_customsec_star_after p) P.
Proof.
  intros Seed m bound input s Parsed.
  unfold parse_with_customsec_star_after, iteratel in Parsed.
  cbn [runParser] in Parsed.
  destruct (runParser p bound input) as [sa|] eqn:Initial; [|discriminate].
  change (schainl sa
    (Induction.le_lower bound
      (Combinators.box (@parse_customsec_forget
        (SizedList byte) _ option _ _ _ _ _ _ A n))) = Some s) in Parsed.
  unfold schainl, Fix, Induction.extract in Parsed.
  refine (schainl_fuel_values _ _ _ _ _ P _ _ _ Parsed).
  - eapply Seed. exact Initial.
  - intros k below m' b inp sop Op a Pa.
    cbn [Induction.le_lower call Combinators.box Induction.le_close
      Combinators.le_lower runParser] in Op.
    unfold parse_customsec_forget in Op. rewrite run_map_option in Op.
    destruct (runParser parse_customsec _ inp) as [r|]; [|discriminate].
    inversion Op; subst sop. exact Pa.
Qed.

Definition optional_values {A} (P : A -> Prop) (a : option A) :=
  match a with None => True | Some v => P v end.

Lemma parser_values_andm {A B n}
    (p : Parser (SizedList byte) byte option A n)
    (q : Parser (SizedList byte) byte option B n) P Q :
  parser_values p P ->
  parser_values q Q ->
  parser_values (Combinators.andm p q)
    (fun ab => P (fst ab) /\ optional_values Q (snd ab)).
Proof.
  intros PV QV m bound input s Parsed.
  unfold Combinators.andm, Combinators.andmbind in Parsed.
  cbn [runParser] in Parsed.
  destruct (runParser p bound input) as [sa|] eqn:PA; [|discriminate].
  cbn in Parsed.
  match type of Parsed with
  | context [runParser ?q ?b ?i] =>
    destruct (runParser q b i) as [sb|] eqn:QB
  end; cbn in Parsed.
  - inversion Parsed; subst s.
    cbn [Success.value Success.and Success.lt_lift Success.le_lift Success.map
      fst snd optional_values].
    split; [eapply PV; exact PA|eapply QV; exact QB].
  - inversion Parsed; subst s.
    cbn [Success.value Success.map fst snd optional_values].
    split; [eapply PV; exact PA|exact I].
Qed.

Lemma image_codec_values {A}
    (p : forall n, Parser (SizedList byte) byte option A n) encode n :
  parser_image_codec p encode ->
  parser_values (p n) (fun a => printed_section_codec p (encode a) a).
Proof.
  intros Image m bound [bs Length] s Parsed.
  cbn [List.length] in Length. subst m.
  change (runParser (p n) bound (mkSizedList bs) = Some s) in Parsed.
  assert (Observed : observe_leb (runParser (p n) bound (mkSizedList bs)) =
    Some (Success.value s, @Sized.value _ _ _ (Success.leftovers s)))
    by (unfold observe_leb; rewrite Parsed; reflexivity).
  exact (proj1 (Image n bs bound _ _ Observed)).
Qed.

Lemma parser_values_observed {A n}
    (p : Parser (SizedList byte) byte option A n) P
    bs (bound : List.length bs <= n) a rest :
  parser_values p P ->
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, rest) ->
  P a.
Proof.
  intros Values Parsed. apply observe_leb_success in Parsed.
  destruct Parsed as [s [Parsed [<- Left]]]. eapply Values. exact Parsed.
Qed.

Lemma empty_vector_codec {A}
    (p : forall n, Parser (SizedList byte) byte option A n)
    (encode : A -> list byte) :
  printed_section_codec
    (fun n => @parse_vec (SizedList byte) _ option _ _ _ _ _ _ A n (p n))
    (binary_of_vec encode nil) nil.
Proof.
  intros rest n bound.
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := fun _ => False).
  - intros a Impossible. contradiction.
  - constructor.
  - cbn [List.length]. lia.
Qed.

Lemma empty_section_codec {A} id
    (p : forall n, Parser (SizedList byte) byte option A n)
    (encode : A -> list byte) :
  printed_section_codec
    (fun n => parse_section id (@parse_vec
      (SizedList byte) _ option _ _ _ _ _ _ A n (p n)))
    (id :: with_length (binary_of_vec encode nil)) nil.
Proof.
  intros rest n bound.
  eapply parse_section_encode with (valid := fun xs => xs = nil).
  - intros xs Empty suffix sb. subst xs. apply empty_vector_codec.
  - reflexivity.
  - vm_compute. discriminate.
Qed.

Lemma optional_list_codec {A}
    (p : forall n, Parser (SizedList byte) byte option (list A) n)
    encode xs :
  printed_section_codec p (encode nil) nil ->
  optional_values (fun v => printed_section_codec p (encode v) v) xs ->
  printed_section_codec p (encode (option_to_list xs)) (option_to_list xs).
Proof. destruct xs; cbn [optional_values option_to_list]; auto. Qed.

Lemma data_section_count n bs (bound : List.length bs <= n) datas rest :
  observe_leb
    (runParser (@parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (datas, rest) ->
  (N.of_nat (List.length datas) <= 4294967295)%N.
Proof.
  intro Parsed.
  assert (Valid :
    (N.of_nat (List.length datas) <= 4294967295)%N /\
    (N.of_nat (List.length (binary_of_vec binary_of_data datas)) <=
      4294967295)%N).
  { eapply parse_section_image with
      (valid := fun xs => (N.of_nat (List.length xs) <= 4294967295)%N).
    - intros input ib xs suffix R.
      eapply parse_vec_image in R; [exact (proj2 R)|].
      intros. exact I.
    - intros input ib xs suffix R.
      exact (proj2 (image_codec_vec _ _ image_codec_data _ _ _ _ _ R)).
    - exact Parsed. }
  exact (proj1 Valid).
Qed.

Lemma data_section_values n :
  parser_values (@parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
    (fun datas =>
      printed_section_codec
        (fun n => @parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
        (binary_of_datasec datas) datas /\
      (N.of_nat (List.length datas) <= 4294967295)%N).
Proof.
  intros m bound [bs Length] s Parsed. subst m.
  change (runParser (@parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
    bound (mkSizedList bs) = Some s) in Parsed.
  assert (Observed : observe_leb
    (runParser (@parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) =
    Some (Success.value s, @Sized.value _ _ _ (Success.leftovers s)))
    by (unfold observe_leb; rewrite Parsed; reflexivity).
  split.
  - exact (proj1 (image_codec_datasec _ _ _ _ _ Observed)).
  - eapply data_section_count. exact Observed.
Qed.

Lemma data_count_section_codec datas :
  (N.of_nat (List.length datas) <= 4294967295)%N ->
  printed_section_codec
    (fun n => @parse_datacountsec (SizedList byte) _ option _ _ _ _ _ _ n)
    (binary_of_datacountsec datas) (N.of_nat (List.length datas)).
Proof.
  intros Count rest n bound.
  unfold binary_of_datacountsec, binary_of_u32_nat in bound |- *.
  eapply parse_section_encode with
    (valid := fun x => (x <= 4294967295)%N).
  - intros. now apply parse_u32_encode.
  - exact Count.
  - pose proof (encode_u32_length _ Count). lia.
Qed.

Definition module_section_results : Type :=
  unit * option (list function_type) * option (list module_import) *
  option (list typeidx) * option (list module_table) *
  option (list module_mem) * option (list module_global) *
  option (list module_export) * option module_start *
  option (list module_element) * option N *
  option (list module_func_without_type) * option (list module_data).

Definition module_sections_valid (r : module_section_results) : Prop :=
  let '(_, types, imports, funcs, tables, mems, globals, exports, start,
    elems, count, codes, datas) := r in
  ((((((((((((True /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_typesec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_typesec xs) xs) types) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_importsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_importsec xs) xs) imports) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_funcsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_function_type_indices xs) xs) funcs) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_tablesec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_tablesec xs) xs) tables) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_memsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_memsec xs) xs) mems) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_globalsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_globalsec xs) xs) globals) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_exportsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_exportssec xs) xs) exports) /\
    optional_values (fun x => printed_section_codec
      (fun n => @parse_startsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_startsec x) x) start) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_elemsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_elemsec xs) xs) elems) /\
    optional_values (fun _ => True) count) /\
    optional_values (fun xs => printed_section_codec
      (fun n => @parse_codesec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_parsed_codesec xs) xs) codes) /\
    optional_values (fun xs =>
      printed_section_codec
        (fun n => @parse_datasec (SizedList byte) _ option _ _ _ _ _ _ n)
        (binary_of_datasec xs) xs /\
      (N.of_nat (List.length xs) <= 4294967295)%N) datas).

Definition parse_standard_module_sections n :
    Parser (SizedList byte) byte option module_section_results n :=
  ((((((((((((parse_magic &> parse_version) <&?>
    parse_typesec_wrapper) <&?> parse_importsec_wrapper) <&?>
    parse_funcsec_wrapper) <&?> parse_tablesec_wrapper) <&?>
    parse_memsec_wrapper) <&?> parse_globalsec_wrapper) <&?>
    parse_exportsec_wrapper) <&?> parse_startsec_wrapper) <&?>
    parse_elemsec_wrapper) <&?> parse_datacountsec_wrapper) <&?>
    parse_codesec_wrapper) <&?> parse_datasec_wrapper.

Lemma values_optional {A B n}
    {p : Parser (SizedList byte) byte option A n}
    {q : Parser (SizedList byte) byte option B n} {P Q} :
  parser_values p P -> parser_values q Q ->
  parser_values (Combinators.andm p q)
    (fun ab => P (fst ab) /\ optional_values Q (snd ab)).
Proof. apply parser_values_andm. Qed.

Lemma module_sections_values n :
  parser_values
    (parse_with_customsec_star_after (parse_standard_module_sections n))
    module_sections_valid.
Proof.
  assert (Header : parser_values
    (@parse_magic (SizedList byte) _ option _ _ _ _ _ _ n &> parse_version)
    (fun _ => True)) by (intros m bound input s Parsed; exact I).
  pose proof (values_optional Header
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_typesec)))
    as S1.
  pose proof (values_optional S1
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_importsec)))
    as S2.
  pose proof (values_optional S2
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_funcsec)))
    as S3.
  pose proof (values_optional S3
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_tablesec)))
    as S4.
  pose proof (values_optional S4
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_memsec)))
    as S5.
  pose proof (values_optional S5
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_globalsec)))
    as S6.
  pose proof (values_optional S6
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_exportsec)))
    as S7.
  pose proof (values_optional S7
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_startsec)))
    as S8.
  pose proof (values_optional S8
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_elemsec)))
    as S9.
  assert (Count : parser_values
    (@parse_datacountsec_wrapper (SizedList byte) _ option _ _ _ _ _ _ n)
    (fun _ => True)) by (intros m bound input s Parsed; exact I).
  pose proof (values_optional S9 Count) as S10.
  pose proof (values_optional S10
    (custom_before_values _ _ (image_codec_values _ _ n image_codec_codesec)))
    as S11.
  pose proof (values_optional S11 (custom_before_values _ _ (data_section_values n)))
    as S12.
  pose proof (custom_after_values _ _ S12) as All.
  intros m bound input s Parsed.
  specialize (All _ _ _ _ Parsed).
  unfold module_sections_valid.
  destruct (Success.value s) as
    [[[[[[[[[[[[header types] imports] funcs] tables] mems] globals] exports]
      start] elems] count] codes] datas] eqn:Value.
  rewrite Value in All.
  exact All.
Qed.

Definition reconstructed_functions types codes :=
  List.map
    (fun '(a, (b, c)) =>
      {| modfunc_type := a; modfunc_locals := b; modfunc_body := c |})
    (List.combine types codes).

Lemma reconstructed_function_projections types codes :
  List.length types = List.length codes ->
  List.map modfunc_type (reconstructed_functions types codes) = types /\
  untyped_functions (reconstructed_functions types codes) = codes.
Proof.
  revert codes. induction types as [|ty types IH]; intros [|[locals body] codes] Len;
    try discriminate.
  - split; reflexivity.
  - cbn [List.length] in Len.
    destruct (IH codes (Nat.succ_inj _ _ Len)) as [Types Codes].
    split; cbn [reconstructed_functions List.combine List.map untyped_functions];
      f_equal; assumption.
Qed.

Lemma parse_module_sections_image n bs
    (bound : List.length bs <= n) m rest :
  observe_leb
    (runParser (@parse_module (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (m, rest) ->
  module_sections_encodable m.
Proof.
  unfold parse_module, parse_module_sections_after. intro Parsed.
  rewrite observe_guardM_option in Parsed.
  change (match observe_leb
    (runParser (parse_with_customsec_star_after (parse_standard_module_sections n))
      bound (mkSizedList bs)) with
    | Some (r, suffix) =>
      option_map (fun v => (v, suffix))
        (let '(_, types, imports, funcs, tables, mems, globals, exports, start,
          elems, count, codes, datas) := r in
        if Nat.eqb (List.length (option_to_list funcs))
          (List.length (option_to_list codes)) then
        if datacount_agree (N.of_nat (List.length (option_to_list datas))) count then
        if datacount_presence_agree (option_to_list codes) count then
          Some {| mod_types := option_to_list types;
                  mod_funcs := reconstructed_functions
                    (option_to_list funcs) (option_to_list codes);
                  mod_tables := option_to_list tables;
                  mod_mems := option_to_list mems;
                  mod_globals := option_to_list globals;
                  mod_elems := option_to_list elems;
                  mod_datas := option_to_list datas;
                  mod_start := start;
                  mod_imports := option_to_list imports;
                  mod_exports := option_to_list exports |}
        else None else None else None)
    | None => None
    end = Some (m, rest)) in Parsed.
  destruct (observe_leb
    (runParser (parse_with_customsec_star_after (parse_standard_module_sections n))
      bound (mkSizedList bs))) as [[r suffix]|] eqn:Sections; [|discriminate].
  assert (Valid : module_sections_valid r).
  { eapply parser_values_observed; [apply module_sections_values|exact Sections]. }
  destruct r as
    [[[[[[[[[[[[header types] imports] funcs] tables] mems] globals] exports]
      start] elems] count] codes] datas].
  cbn [option_map] in Parsed.
  destruct (Nat.eqb (List.length (option_to_list funcs))
    (List.length (option_to_list codes))) eqn:Length; [|discriminate].
  destruct (datacount_agree (N.of_nat (List.length (option_to_list datas))) count);
    [|discriminate].
  destruct (datacount_presence_agree (option_to_list codes) count); [|discriminate].
  cbn [option_map] in Parsed. inversion Parsed; subst m suffix.
  unfold module_sections_valid in Valid.
  destruct Valid as
    [[[[[[[[[[[[Header Types] Imports] Funcs] Tables] Mems] Globals] Exports]
      Start] Elems] Count] Codes] Datas].
  apply Nat.eqb_eq in Length.
  destruct (reconstructed_function_projections _ _ Length)
    as [FunctionTypes FunctionCodes].
  constructor; cbn [mod_types mod_funcs mod_tables mod_mems mod_globals mod_elems
    mod_datas mod_start mod_imports mod_exports].
  - eapply optional_list_codec; [|exact Types].
    unfold parse_typesec, binary_of_typesec. apply empty_section_codec.
  - eapply optional_list_codec; [|exact Imports].
    unfold parse_importsec, binary_of_importsec. apply empty_section_codec.
  - change (printed_section_codec
      (fun n => @parse_funcsec (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_function_type_indices
        (List.map modfunc_type (reconstructed_functions
          (option_to_list funcs) (option_to_list codes))))
      (List.map modfunc_type (reconstructed_functions
          (option_to_list funcs) (option_to_list codes)))).
    rewrite FunctionTypes.
    eapply optional_list_codec; [|exact Funcs].
    unfold parse_funcsec, binary_of_function_type_indices. apply empty_section_codec.
  - eapply optional_list_codec; [|exact Tables].
    unfold parse_tablesec, binary_of_tablesec. apply empty_section_codec.
  - eapply optional_list_codec; [|exact Mems].
    unfold parse_memsec, binary_of_memsec. apply empty_section_codec.
  - eapply optional_list_codec; [|exact Globals].
    unfold parse_globalsec, binary_of_globalsec. apply empty_section_codec.
  - eapply optional_list_codec; [|exact Exports].
    unfold parse_exportsec, binary_of_exportssec. apply empty_section_codec.
  - intros s Equal. destruct start as [s'|]; [|discriminate].
    inversion Equal; subst s'. exact Start.
  - eapply optional_list_codec; [|exact Elems].
    unfold parse_elemsec, binary_of_elemsec. apply empty_section_codec.
  - apply data_count_section_codec.
    destruct datas as [ds|]; [exact (proj2 Datas)|cbn [option_to_list List.length];lia].
  - rewrite binary_of_codesec_as_parsed, FunctionCodes.
    eapply optional_list_codec; [|exact Codes].
    unfold parse_codesec, binary_of_parsed_codesec. apply empty_section_codec.
  - eapply optional_list_codec.
    + unfold parse_datasec, binary_of_datasec. apply empty_section_codec.
    + destruct datas as [ds|]; [exact (proj1 Datas)|exact I].
Qed.

(** Reprinting may canonicalize encodings and discard custom sections, but
    reparsing preserves the complete module AST. *)
Theorem run_parse_module_roundtrip bs m :
  run_parse_module bs = Some m ->
  run_parse_module (binary_of_module m) = Some m.
Proof.
  intro Parsed. unfold run_parse_module in *.
  apply run_option_observe in Parsed.
  apply parse_module_sections_image in Parsed.
  apply run_option_observe. now apply parse_module_sections_encode.
Qed.
