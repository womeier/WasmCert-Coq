(** Properties of the parsers used by [run_parse_module_str].

    The option instances below are the instances selected by the extracted
    module parser.  RawMonad/RawApplicative do not require laws, so these
    results must not be generalized to arbitrary instances without additional
    hypotheses.

    This file verifies the byte-count and numeric-range guards on the actual
    Parseque execution path.  Recursive LEB128 grammar correspondence and
    encoder roundtrips are proved in [leb128_properties]. *)
From Wasm Require Import binary_format_parser binary_format_printer datatypes
                         leb128_properties utf8 properties bytes.
From compcert Require Import Memdata Floats.
From Stdlib Require Import ZArith Lia Strings.Byte NArith.Nnat Arith.Peano_dec.
From parseque Require Import Parseque.

Local Open Scope nat_scope.
Local Open Scope list_scope.

Section OptionParsers.
  Context {Toks : nat -> Type}.
  Context {m n : nat}.
  Variable bound : m <= n.
  Variable input : Toks m.

  Lemma run_map_option {A B : Type} (f : A -> B)
      (p : Parser Toks Byte.byte option A n) :
    runParser (Combinators.map f p) bound input =
    option_map (Success.map f) (runParser p bound input).
  Proof. reflexivity. Qed.

  Lemma run_bind_option_success {A B : Type}
      (p : Parser Toks Byte.byte option A n)
      (q : A -> Box (Parser Toks Byte.byte option B) n) s :
    runParser (Combinators.bind p q) bound input = Some s ->
    exists r t,
      runParser p bound input = Some r /\
      runParser
        (call (q (Success.value r))
          (Nat.le_trans _ _ _ (Success.small r) bound))
        (Nat.le_refl _) (Success.leftovers r) = Some t /\
      Success.value s = Success.value t /\
      Success.size s = Success.size t.
  Proof.
    unfold Combinators.bind, Combinators.map, Combinators.andbind.
    simpl.
    destruct (runParser p bound input) as [r|] eqn:R; [|discriminate].
    simpl.
    destruct (runParser
      (call (q (Success.value r))
        (Nat.le_trans _ _ _ (Success.small r) bound))
      (Nat.le_refl _) (Success.leftovers r)) as [t|] eqn:T;
      [|discriminate].
    simpl. intro E; inversion E; subst.
    exists r, t. repeat split; assumption.
  Qed.

  Lemma run_guardM_option {A B : Type} (f : A -> option B)
      (p : Parser Toks Byte.byte option A n) :
    runParser (Combinators.guardM f p) bound input =
    match runParser p bound input with
    | Some s => Success.guardM f s
    | None => None
    end.
  Proof.
    unfold Combinators.guardM.
    simpl. destruct (runParser p bound input) as [s|]; [|reflexivity].
    simpl. destruct (Success.guardM f s); reflexivity.
  Qed.

  Lemma run_alt_option {A : Type}
      (p q : Parser Toks Byte.byte option A n) :
    runParser (Combinators.alt p q) bound input =
    match runParser p bound input with
    | Some s => Some s
    | None => runParser q bound input
    end.
  Proof.
    unfold Combinators.alt. simpl.
    destruct (runParser p bound input); reflexivity.
  Qed.

  Lemma run_sized_parser_option {A : Type} (p : Parser Toks Byte.byte option A n) :
    runParser (sized_parser p) bound input =
    option_map
      (fun s => Success.MkSuccess
        (Success.value s, N.of_nat (m - Success.size s))
        (Success.small s) (Success.leftovers s))
      (runParser p bound input).
  Proof.
    unfold sized_parser. simpl.
    destruct (runParser p bound input) as [[a k Hk rest]|]; reflexivity.
  Qed.

  Lemma run_assert_sized_option {A : Type} (p : Parser Toks Byte.byte option A n)
      (constraint : N -> bool) :
    runParser (assert_sized p constraint) bound input =
    match runParser p bound input with
    | Some s =>
        if constraint (N.of_nat (m - Success.size s)) then Some s else None
    | None => None
    end.
  Proof.
    unfold assert_sized.
    rewrite run_guardM_option, run_sized_parser_option.
    destruct (runParser p bound input) as [[a k Hk rest]|]; simpl.
    unfold Success.guardM; simpl.
    - destruct (constraint (N.of_nat (m - k))); reflexivity.
    - reflexivity.
  Qed.

  Lemma assert_sized_option_correct {A : Type}
      (p : Parser Toks Byte.byte option A n) (constraint : N -> bool) s :
    runParser (assert_sized p constraint) bound input = Some s <->
    runParser p bound input = Some s /\
    constraint (N.of_nat (m - Success.size s)) = true.
  Proof.
    rewrite run_assert_sized_option.
    destruct (runParser p bound input) as [r|] eqn:H.
    - destruct (constraint (N.of_nat (m - Success.size r))) eqn:C.
      + split.
        * intro E; inversion E; subst. auto.
        * intros [E _]; inversion E; subst. reflexivity.
      + split; [discriminate |].
        intros [E D]; inversion E; subst. congruence.
    - split; [discriminate | intros [E _]; discriminate].
  Qed.

  Lemma guardM_option_success {A B : Type} (f : A -> option B)
      (p : Parser Toks Byte.byte option A n) s :
    runParser (Combinators.guardM f p) bound input = Some s ->
    exists r,
      runParser p bound input = Some r /\
      f (Success.value r) = Some (Success.value s) /\
      Success.size r = Success.size s.
  Proof.
    rewrite run_guardM_option.
    destruct (runParser p bound input) as [[a k Hk rest]|] eqn:H;
      [|discriminate].
    unfold Success.guardM; simpl.
    destruct (f a) as [b|] eqn:F; [|discriminate].
    intro E; inversion E; subst.
    eexists; repeat split; eauto.
  Qed.
End OptionParsers.

Section ObservedParsers.
  Context {A B : Type} {n : nat}.
  Variable bs : list Byte.byte.
  Variable bound : List.length bs <= n.

  Lemma observe_map_option (f : A -> B)
      (p : Parser (SizedList Byte.byte) Byte.byte option A n) :
    observe_leb (runParser (Combinators.map f p) bound (mkSizedList bs)) =
    option_map (fun '(a, rest) => (f a, rest))
      (observe_leb (runParser p bound (mkSizedList bs))).
  Proof.
    rewrite run_map_option.
    destruct (runParser p bound (mkSizedList bs)); reflexivity.
  Qed.

  Lemma observe_alt_option
      (p q : Parser (SizedList Byte.byte) Byte.byte option A n) :
    observe_leb (runParser (Combinators.alt p q) bound (mkSizedList bs)) =
    match observe_leb (runParser p bound (mkSizedList bs)) with
    | Some result => Some result
    | None => observe_leb (runParser q bound (mkSizedList bs))
    end.
  Proof.
    rewrite run_alt_option.
    destruct (runParser p bound (mkSizedList bs)); reflexivity.
  Qed.

  Lemma observe_andbind_success
      (p : Parser (SizedList Byte.byte) Byte.byte option A n)
      (q : A -> Parser (SizedList Byte.byte) Byte.byte option B n)
      a tail b rest :
    observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) ->
    (forall tail_bound : List.length tail <= n,
      observe_leb (runParser (q a) tail_bound (mkSizedList tail)) =
        Some (b, rest)) ->
    observe_leb
      (runParser (Combinators.andbind p (fun a => q a))
        bound (mkSizedList bs)) = Some ((a, b), rest).
  Proof.
    intros P Q. apply observe_leb_success in P.
    destruct P as [s [P [V Left]]].
    unfold Combinators.andbind. cbn [runParser]. rewrite P. simpl.
    destruct s as [v k Hk [tail' Length]]. simpl in V, Left.
    subst v tail'. subst k. simpl.
    assert (Eta : forall p : List.length tail = List.length tail,
      @Sized.MkSizedType (list byte) (@List.length byte)
        (List.length tail) tail p = mkSizedList tail).
    { intro equality. unfold mkSizedList. f_equal. apply UIP_nat. }
    rewrite !Eta.
    match goal with
    | |- context [runParser (q a) ?tail_bound (mkSizedList tail)] =>
        pose proof (Q tail_bound) as R;
        destruct (runParser (q a) tail_bound (mkSizedList tail)) as [t|] eqn:T
    end.
    - unfold observe_leb in R |- *. simpl in R |- *.
      inversion R. reflexivity.
    - discriminate R.
  Qed.

  Lemma observe_guardM_option (f : A -> option B)
      (p : Parser (SizedList Byte.byte) Byte.byte option A n) :
    observe_leb (runParser (Combinators.guardM f p) bound (mkSizedList bs)) =
    match observe_leb (runParser p bound (mkSizedList bs)) with
    | Some (a, rest) => option_map (fun b => (b, rest)) (f a)
    | None => None
    end.
  Proof.
    rewrite run_guardM_option.
    destruct (runParser p bound (mkSizedList bs)) as [s|]; [|reflexivity].
    unfold observe_leb, Success.guardM. simpl.
    destruct (f (Success.value s)); reflexivity.
  Qed.

  Lemma observe_assert_sized_option
      (p : Parser (SizedList Byte.byte) Byte.byte option A n) constraint :
    observe_leb (runParser (assert_sized p constraint) bound (mkSizedList bs)) =
    match observe_leb (runParser p bound (mkSizedList bs)) with
    | Some (a, rest) =>
        if constraint (N.of_nat (List.length bs - List.length rest))
        then Some (a, rest) else None
    | None => None
    end.
  Proof.
    rewrite run_assert_sized_option.
    destruct (runParser p bound (mkSizedList bs))
      as [[a k Hk [rest Length]]|]; [|reflexivity].
    subst k. unfold observe_leb. simpl.
    destruct (constraint (N.of_nat (List.length bs - List.length rest)));
      reflexivity.
  Qed.
End ObservedParsers.

Lemma observe_andbind_box_success {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : A -> Box (Parser (SizedList byte) byte option B) n) a tail b rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) ->
  (forall below : List.length tail < n,
    observe_leb
      (runParser (call (q a) below) (Nat.le_refl _) (mkSizedList tail)) =
      Some (b, rest)) ->
  observe_leb
    (runParser (Combinators.andbind p q) bound (mkSizedList bs)) =
    Some ((a, b), rest).
Proof.
  intros P Q. apply observe_leb_success in P.
  destruct P as [[v k Hk [tail' Length]] [P [V Left]]].
  cbn [Success.value Success.leftovers Sized.value] in V, Left.
  subst v tail'. subst k.
  unfold Combinators.andbind. cbn [runParser]. rewrite P. simpl.
  assert (Eta : forall equality : List.length tail = List.length tail,
    @Sized.MkSizedType (list byte) (@List.length byte)
      (List.length tail) tail equality = mkSizedList tail).
  { intro equality. unfold mkSizedList. f_equal. apply UIP_nat. }
  rewrite !Eta.
  match goal with
  | |- context [runParser (call (q a) ?below) ?tb (mkSizedList tail)] =>
      pose proof (Q below) as R;
      destruct (runParser (call (q a) below) tb (mkSizedList tail)) as [s|] eqn:S
  end.
  - unfold observe_leb in R |- *. simpl in R |- *. inversion R. reflexivity.
  - discriminate R.
Qed.

Lemma observe_andbind_box_inv {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : A -> Box (Parser (SizedList byte) byte option B) n) a b rest :
  observe_leb
    (runParser (Combinators.andbind p q) bound (mkSizedList bs)) =
    Some ((a, b), rest) ->
  exists tail (below : List.length tail < n),
    observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) /\
    observe_leb
      (runParser (call (q a) below) (Nat.le_refl _) (mkSizedList tail)) =
      Some (b, rest).
Proof.
  unfold Combinators.andbind. cbn [runParser].
  destruct (runParser p bound (mkSizedList bs))
    as [[v k Hk [tail Length]]|] eqn:P; [|discriminate].
  subst k. simpl.
  assert (Eta : forall equality : List.length tail = List.length tail,
    @Sized.MkSizedType (list byte) (@List.length byte)
      (List.length tail) tail equality = mkSizedList tail).
  { intro equality. unfold mkSizedList. f_equal. apply UIP_nat. }
  rewrite !Eta.
  match goal with
  | |- context [runParser (call (q v) ?below) ?tb (mkSizedList tail)] =>
      destruct (runParser (call (q v) below) tb (mkSizedList tail)) as [s|] eqn:S
  end; [|discriminate].
  unfold observe_leb. simpl. intro E. inversion E; subst.
  eexists tail, _. split; [reflexivity |].
  unfold observe_leb in *. rewrite S. reflexivity.
Qed.

Lemma observe_andbind_inv {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : A -> Parser (SizedList byte) byte option B n) a b rest :
  observe_leb
    (runParser (Combinators.andbind p (fun a => q a))
      bound (mkSizedList bs)) = Some ((a, b), rest) ->
  exists tail (tail_bound : List.length tail <= n),
    observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) /\
    observe_leb (runParser (q a) tail_bound (mkSizedList tail)) =
      Some (b, rest).
Proof.
  unfold Combinators.andbind. cbn [runParser].
  destruct (runParser p bound (mkSizedList bs))
    as [[v k Hk [tail Length]]|] eqn:P; [|discriminate].
  subst k. cbn [Success.value Success.size Success.leftovers].
  assert (Eta : forall equality : List.length tail = List.length tail,
    @Sized.MkSizedType (list byte) (@List.length byte)
      (List.length tail) tail equality = mkSizedList tail).
  { intro equality. unfold mkSizedList. f_equal. apply UIP_nat. }
  rewrite !Eta.
  simpl.
  match goal with
  | |- context [runParser (q v) ?tb (mkSizedList tail)] =>
      destruct (runParser (q v) tb (mkSizedList tail)) as [s|] eqn:Q
  end; [|discriminate].
  unfold observe_leb. simpl. intro E. inversion E; subst.
  eexists tail, _. split; [reflexivity |].
  unfold observe_leb in *. rewrite Q. reflexivity.
Qed.

Lemma observe_map_inv {A B : Type} {n} bs
    (bound : List.length bs <= n) (f : A -> B)
    (p : Parser (SizedList byte) byte option A n) b rest :
  observe_leb (runParser (Combinators.map f p) bound (mkSizedList bs)) =
    Some (b, rest) ->
  exists a, observe_leb (runParser p bound (mkSizedList bs)) =
    Some (a, rest) /\ f a = b.
Proof.
  rewrite observe_map_option.
  destruct (observe_leb (runParser p bound (mkSizedList bs)))
    as [[a tail]|]; [|discriminate].
  intro E. inversion E; subst. exists a. auto.
Qed.

Lemma observe_alt_inv {A : Type} {n} bs (bound : List.length bs <= n)
    (p q : Parser (SizedList byte) byte option A n) a rest :
  observe_leb (runParser (Combinators.alt p q) bound (mkSizedList bs)) =
    Some (a, rest) ->
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, rest) \/
  observe_leb (runParser q bound (mkSizedList bs)) = Some (a, rest).
Proof.
  rewrite observe_alt_option.
  destruct (observe_leb (runParser p bound (mkSizedList bs)))
    as [[v tail]|] eqn:P; auto.
Qed.

Lemma observe_map_andbind_success {A B C : Type} {n}
    bs (bound : List.length bs <= n) (f : A * B -> C)
    (p : Parser (SizedList Byte.byte) Byte.byte option A n)
    (q : A -> Parser (SizedList Byte.byte) Byte.byte option B n)
    a tail b rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) ->
  (forall tail_bound : List.length tail <= n,
    observe_leb (runParser (q a) tail_bound (mkSizedList tail)) =
      Some (b, rest)) ->
  observe_leb
    (runParser (Combinators.map f (Combinators.andbind p (fun a => q a)))
      bound (mkSizedList bs)) = Some (f (a, b), rest).
Proof.
  intros P Q. rewrite observe_map_option.
  erewrite observe_andbind_success; [reflexivity | exact P | exact Q].
Qed.

Lemma observe_app_success {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option (A -> B) n)
    (q : Parser (SizedList byte) byte option A n) f tail a rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (f, tail) ->
  (forall tail_bound : List.length tail <= n,
    observe_leb (runParser q tail_bound (mkSizedList tail)) = Some (a, rest)) ->
  observe_leb (runParser (Combinators.app p q) bound (mkSizedList bs)) =
    Some (f a, rest).
Proof.
  intros P Q.
  change (observe_leb
    (runParser
      (Combinators.map snd
        (Combinators.andbind p (fun g => Combinators.map g q)))
      bound (mkSizedList bs)) = Some (f a, rest)).
  eapply observe_map_andbind_success with (a := f) (b := f a)
    (tail := tail); [exact P |].
  intro tb. change
    (observe_leb (runParser (Combinators.map f q) tb (mkSizedList tail)) =
      Some (f a, rest)).
  rewrite observe_map_option, Q. reflexivity.
Qed.

Lemma observe_app_inv {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option (A -> B) n)
    (q : Parser (SizedList byte) byte option A n) b rest :
  observe_leb (runParser (Combinators.app p q) bound (mkSizedList bs)) =
    Some (b, rest) ->
  exists f a tail (tb : List.length tail <= n),
    observe_leb (runParser p bound (mkSizedList bs)) = Some (f, tail) /\
    observe_leb (runParser q tb (mkSizedList tail)) = Some (a, rest) /\
    f a = b.
Proof.
  intro R.
  change (observe_leb
    (runParser
      (Combinators.map snd
        (Combinators.andbind p (fun g => Combinators.map g q)))
      bound (mkSizedList bs)) = Some (b, rest)) in R.
  apply observe_map_inv in R.
  destruct R as [[f v] [R E]]. simpl in E. subst v.
  apply observe_andbind_inv in R.
  destruct R as [tail [tb [P Q]]].
  apply observe_map_inv in Q. destruct Q as [a [Q E]].
  exists f, a, tail, tb. auto.
Qed.

Lemma observe_app_box_success {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option (A -> B) n)
    (q : Box (Parser (SizedList byte) byte option A) n) f tail a rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (f, tail) ->
  (forall below : List.length tail < n,
    observe_leb
      (runParser (call q below) (Nat.le_refl _) (mkSizedList tail)) =
      Some (a, rest)) ->
  observe_leb (runParser (Combinators.app p q) bound (mkSizedList bs)) =
    Some (f a, rest).
Proof.
  intros P Q. unfold Combinators.app, Combinators.bind.
  rewrite observe_map_option.
  erewrite observe_andbind_box_success with
    (a := f) (b := f a) (tail := tail); [reflexivity | exact P |].
  intro below. cbn [Induction.map call].
  rewrite observe_map_option, Q. reflexivity.
Qed.

Lemma observe_app_box_inv {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option (A -> B) n)
    (q : Box (Parser (SizedList byte) byte option A) n) b rest :
  observe_leb (runParser (Combinators.app p q) bound (mkSizedList bs)) =
    Some (b, rest) ->
  exists f a tail (below : List.length tail < n),
    observe_leb (runParser p bound (mkSizedList bs)) = Some (f, tail) /\
    observe_leb
      (runParser (call q below) (Nat.le_refl _) (mkSizedList tail)) =
      Some (a, rest) /\ f a = b.
Proof.
  unfold Combinators.app, Combinators.bind.
  intro R. apply observe_map_inv in R.
  destruct R as [[f v] [R E]]. simpl in E. subst v.
  apply observe_andbind_box_inv in R.
  destruct R as [tail [below [P Q]]].
  cbn [Induction.map call] in Q.
  apply observe_map_inv in Q. destruct Q as [a [Q E]].
  exists f, a, tail, below. auto.
Qed.

Lemma observe_leb_none {A n} result :
  @observe_leb A n result = None <-> result = None.
Proof. destruct result; simpl; split; congruence. Qed.

Lemma observe_map_none {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (f : A -> B) (p : Parser (SizedList byte) byte option A n) :
  observe_leb (runParser p bound (mkSizedList bs)) = None ->
  observe_leb (runParser (Combinators.map f p) bound (mkSizedList bs)) = None.
Proof. intro P. rewrite observe_map_option, P. reflexivity. Qed.

Lemma observe_app_none_left {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option (A -> B) n)
    (q : Box (Parser (SizedList byte) byte option A) n) :
  observe_leb (runParser p bound (mkSizedList bs)) = None ->
  observe_leb (runParser (Combinators.app p q) bound (mkSizedList bs)) = None.
Proof.
  rewrite observe_leb_none. intro P.
  unfold Combinators.app, Combinators.bind, Combinators.map,
    Combinators.andbind.
  cbn [runParser]. rewrite P. reflexivity.
Qed.

Lemma observe_rand_none_left {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : Box (Parser (SizedList byte) byte option B) n) :
  observe_leb (runParser p bound (mkSizedList bs)) = None ->
  observe_leb (runParser (Combinators.rand p q) bound (mkSizedList bs)) = None.
Proof.
  rewrite observe_leb_none. intro P.
  unfold Combinators.rand, Combinators.and, Combinators.map,
    Combinators.andbind.
  cbn [runParser]. rewrite P. reflexivity.
Qed.

Lemma observe_rand_inv {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : Parser (SizedList byte) byte option B n) b rest :
  observe_leb (runParser (Combinators.rand p q) bound (mkSizedList bs)) =
    Some (b, rest) ->
  exists a tail (tb : List.length tail <= n),
    observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) /\
    observe_leb (runParser q tb (mkSizedList tail)) = Some (b, rest).
Proof.
  unfold Combinators.rand, Combinators.and.
  intro R. apply observe_map_inv in R.
  destruct R as [[a b'] [R E]]. simpl in E. subst b'.
  apply observe_andbind_inv in R. firstorder.
Qed.

Lemma observe_rand_reconstruct {A B : Type} {n} bs
    (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : Parser (SizedList byte) byte option B n)
    a tail b rest (tb : List.length tail <= n) :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) ->
  observe_leb (runParser q tb (mkSizedList tail)) = Some (b, rest) ->
  observe_leb (runParser (Combinators.rand p q) bound (mkSizedList bs)) =
    Some (b, rest).
Proof.
  intros P Q.
  change (observe_leb
    (runParser
      (Combinators.map snd (Combinators.andbind p (fun _ => q)))
      bound (mkSizedList bs)) = Some (b, rest)).
  eapply observe_map_andbind_success with (a := a) (b := b) (tail := tail);
    [exact P |].
  intro tb'. replace tb' with tb by apply le_unique. exact Q.
Qed.

Lemma observe_consumes {A : Type} {n} bs (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n) a rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, rest) ->
  List.length rest < List.length bs.
Proof.
  rewrite observe_leb_success. intros [s [_ [_ Left]]].
  pose proof (Success.small s) as Small.
  pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as Length.
  rewrite Left in Length. lia.
Qed.

Lemma parse_u32_observe n bs (bound : List.length bs <= n) :
  observe_leb
    (runParser
      (@parse_u32_as_N (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) =
  match read_unsigned bs with
  | Some (v, rest) =>
      if N.leb (N.of_nat (List.length bs - List.length rest)) 5 then
        if N.leb v 4294967295 then Some (v, rest) else None
      else None
  | None => None
  end.
Proof.
  unfold parse_u32_as_N.
  rewrite observe_guardM_option, observe_assert_sized_option,
    extract_unsigned_correct.
  destruct (read_unsigned bs) as [[v rest]|]; [|reflexivity].
  destruct (N.leb (N.of_nat (List.length bs - List.length rest)) 5);
    [destruct (N.leb v 4294967295) |]; reflexivity.
Qed.

Lemma parse_s32_observe n bs (bound : List.length bs <= n) :
  observe_leb
    (runParser
      (@parse_s32 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) =
  match read_signed bs with
  | Some (z, rest) =>
      if N.leb (N.of_nat (List.length bs - List.length rest)) 5 then
        if andb (Z.leb z 2147483647) (Z.leb (-2147483648) z)
        then Some (Wasm_int.Int32.repr z, rest) else None
      else None
  | None => None
  end.
Proof.
  unfold parse_s32.
  rewrite observe_guardM_option, observe_assert_sized_option,
    extract_signed_correct.
  destruct (read_signed bs) as [[z rest]|]; [|reflexivity].
  destruct (N.leb (N.of_nat (List.length bs - List.length rest)) 5);
    [destruct (andb (Z.leb z 2147483647) (Z.leb (-2147483648) z)) |];
    reflexivity.
Qed.

Lemma parse_s64_observe n bs (bound : List.length bs <= n) :
  observe_leb
    (runParser
      (@parse_s64 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) =
  match read_signed bs with
  | Some (z, rest) =>
      if N.leb (N.of_nat (List.length bs - List.length rest)) 10 then
        if andb (Z.leb z 9223372036854775807)
                (Z.leb (-9223372036854775808) z)
        then Some (Wasm_int.Int64.repr z, rest) else None
      else None
  | None => None
  end.
Proof.
  unfold parse_s64.
  rewrite observe_guardM_option, observe_assert_sized_option,
    extract_signed_correct.
  destruct (read_signed bs) as [[z rest]|]; [|reflexivity].
  destruct (N.leb (N.of_nat (List.length bs - List.length rest)) 10);
    [destruct (andb (Z.leb z 9223372036854775807)
                   (Z.leb (-9223372036854775808) z)) |]; reflexivity.
Qed.

Lemma parse_s33_observe n bs (bound : List.length bs <= n) :
  observe_leb
    (runParser
      (@parse_s33 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) =
  match read_signed bs with
  | Some (z, rest) =>
      if N.leb (N.of_nat (List.length bs - List.length rest)) 5 then
        if andb (Z.leb (-4294967296) z) (Z.leb z 4294967295)
        then Some (z, rest) else None
      else None
  | None => None
  end.
Proof.
  unfold parse_s33.
  rewrite observe_guardM_option, observe_assert_sized_option,
    extract_signed_correct.
  destruct (read_signed bs) as [[z rest]|]; [|reflexivity].
  destruct (N.leb (N.of_nat (List.length bs - List.length rest)) 5);
    [destruct (andb (Z.leb (-4294967296) z) (Z.leb z 4294967295)) |];
    reflexivity.
Qed.

Lemma parse_u32_encode x rest n
    (bound : List.length (leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_u32_as_N (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_unsigned x ++ rest))) =
  Some (x, rest).
Proof.
  intro Range. rewrite parse_u32_observe, read_encode_unsigned.
  rewrite List.length_app, Nat.add_sub.
  assert (Width : N.leb (N.of_nat (List.length (leb128.encode_unsigned x))) 5 =
    true).
  { apply N.leb_le. pose proof (encode_u32_length x Range). lia. }
  rewrite Width. now rewrite (proj2 (N.leb_le _ _) Range).
Qed.

Lemma parse_s32_encode z rest n
    (bound : List.length (leb128.encode_signed z ++ rest) <= n) :
  (-2147483648 <= z <= 2147483647)%Z ->
  observe_leb
    (runParser
      (@parse_s32 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_signed z ++ rest))) =
  Some (Wasm_int.Int32.repr z, rest).
Proof.
  intro Range. rewrite parse_s32_observe, read_encode_signed.
  rewrite List.length_app, Nat.add_sub.
  assert (Width : N.leb (N.of_nat (List.length (leb128.encode_signed z))) 5 =
    true).
  { apply N.leb_le. pose proof (encode_s32_length z Range). lia. }
  assert (Fits :
    andb (Z.leb z 2147483647) (Z.leb (-2147483648) z) = true).
  { apply Bool.andb_true_iff. split; apply Z.leb_le; lia. }
  now rewrite Width, Fits.
Qed.

Lemma parse_s64_encode z rest n
    (bound : List.length (leb128.encode_signed z ++ rest) <= n) :
  (-9223372036854775808 <= z <= 9223372036854775807)%Z ->
  observe_leb
    (runParser
      (@parse_s64 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_signed z ++ rest))) =
  Some (Wasm_int.Int64.repr z, rest).
Proof.
  intro Range. rewrite parse_s64_observe, read_encode_signed.
  rewrite List.length_app, Nat.add_sub.
  assert (Width : N.leb (N.of_nat (List.length (leb128.encode_signed z))) 10 =
    true).
  { apply N.leb_le. pose proof (encode_s64_length z Range). lia. }
  assert (Fits :
    andb (Z.leb z 9223372036854775807) (Z.leb (-9223372036854775808) z) = true).
  { apply Bool.andb_true_iff. split; apply Z.leb_le; lia. }
  now rewrite Width, Fits.
Qed.

Lemma parse_s33_encode z rest n
    (bound : List.length (leb128.encode_signed z ++ rest) <= n) :
  (-4294967296 <= z <= 4294967295)%Z ->
  observe_leb
    (runParser
      (@parse_s33 (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_signed z ++ rest))) =
  Some (z, rest).
Proof.
  intro Range. rewrite parse_s33_observe, read_encode_signed.
  rewrite List.length_app, Nat.add_sub.
  assert (Width : N.leb (N.of_nat (List.length (leb128.encode_signed z))) 5 =
    true).
  { apply N.leb_le. pose proof (encode_s33_length z Range). lia. }
  assert (Fits :
    andb (Z.leb (-4294967296) z) (Z.leb z 4294967295) = true).
  { apply Bool.andb_true_iff. split; apply Z.leb_le; lia. }
  now rewrite Width, Fits.
Qed.

Lemma parse_heap_typeidx_encode x rest n
    (bound : List.length (leb128.encode_signed (Z.of_N x) ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_heap_typeidx (SizedList Byte.byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_signed (Z.of_N x) ++ rest))) =
  Some (x, rest).
Proof.
  intro Range. unfold parse_heap_typeidx.
  rewrite observe_guardM_option, parse_s33_encode.
  - rewrite (proj2 (Z.leb_le _ _) (N2Z.is_nonneg x)).
    simpl. now rewrite N2Z.id.
  - pose proof (N2Z.is_nonneg x).
    apply N2Z.inj_le in Range. lia.
Qed.

Section IntegerGuards.
  Context {Toks : nat -> Type} `{Sized Toks Byte.byte}.
  Context {m n : nat}.
  Variable bound : m <= n.
  Variable input : Toks m.

  (** Both guards are necessary: the value guard rejects overflow, while the
      consumed-byte guard rejects overlong encodings of an in-range value. *)
  Lemma parse_u32_as_N_guards s :
    runParser (@parse_u32_as_N Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    (Success.value s <= 4294967295)%N /\
    (N.of_nat (m - Success.size s) <= 5)%N.
  Proof.
    unfold parse_u32_as_N. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (N.leb (Success.value r) 4294967295) eqn:B; [|discriminate].
    inversion V.
    apply assert_sized_option_correct in R.
    destruct R as [_ W].
    split.
    - now apply N.leb_le.
    - rewrite <- S. now apply N.leb_le.
  Qed.

  Lemma parse_u8_as_N_guards s :
    runParser (@parse_u8_as_N Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    (Success.value s <= 255)%N /\
    (N.of_nat (m - Success.size s) <= 2)%N.
  Proof.
    unfold parse_u8_as_N. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (N.leb (Success.value r) 255) eqn:B; [|discriminate].
    inversion V.
    apply assert_sized_option_correct in R.
    destruct R as [_ W].
    split.
    - now apply N.leb_le.
    - rewrite <- S. now apply N.leb_le.
  Qed.

  Lemma parse_s32_guards s :
    runParser (@parse_s32 Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    exists z,
      Success.value s = Wasm_int.Int32.repr z /\
      Wasm_int.Int32.signed (Success.value s) = z /\
      (-2147483648 <= z <= 2147483647)%Z /\
      (N.of_nat (m - Success.size s) <= 5)%N.
  Proof.
    unfold parse_s32. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (andb (Z.leb (Success.value r) 2147483647)
              (Z.leb (-2147483648) (Success.value r))) eqn:B; [|discriminate].
    apply Bool.andb_true_iff in B. destruct B as [Upper Lower].
    apply Z.leb_le in Upper. apply Z.leb_le in Lower.
    inversion V.
    apply assert_sized_option_correct in R. destruct R as [_ W].
    exists (Success.value r).
    split; [reflexivity |].
    split.
    - apply Wasm_int.Int32.signed_repr.
      change (-2147483648 <= Success.value r <= 2147483647)%Z. lia.
    - split; [lia |]. rewrite <- S. now apply N.leb_le.
  Qed.

  Lemma parse_s64_guards s :
    runParser (@parse_s64 Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    exists z,
      Success.value s = Wasm_int.Int64.repr z /\
      Wasm_int.Int64.signed (Success.value s) = z /\
      (-9223372036854775808 <= z <= 9223372036854775807)%Z /\
      (N.of_nat (m - Success.size s) <= 10)%N.
  Proof.
    unfold parse_s64. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (andb (Z.leb (Success.value r) 9223372036854775807)
              (Z.leb (-9223372036854775808) (Success.value r))) eqn:B;
      [|discriminate].
    apply Bool.andb_true_iff in B. destruct B as [Upper Lower].
    apply Z.leb_le in Upper. apply Z.leb_le in Lower.
    inversion V.
    apply assert_sized_option_correct in R. destruct R as [_ W].
    exists (Success.value r).
    split; [reflexivity |].
    split.
    - apply Wasm_int.Int64.signed_repr.
      change (-9223372036854775808 <= Success.value r <=
        9223372036854775807)%Z. lia.
    - split; [lia |]. rewrite <- S. now apply N.leb_le.
  Qed.

  Lemma parse_s33_guards s :
    runParser (@parse_s33 Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    (-4294967296 <= Success.value s <= 4294967295)%Z /\
    (N.of_nat (m - Success.size s) <= 5)%N.
  Proof.
    unfold parse_s33. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (andb (Z.leb (-4294967296) (Success.value r))
              (Z.leb (Success.value r) 4294967295)) eqn:B;
      [|discriminate].
    apply Bool.andb_true_iff in B. destruct B as [Lower Upper].
    apply Z.leb_le in Lower. apply Z.leb_le in Upper.
    inversion V.
    apply assert_sized_option_correct in R. destruct R as [_ W].
    split; [lia |]. rewrite <- S. now apply N.leb_le.
  Qed.

  Lemma parse_heap_typeidx_guards s :
    runParser (@parse_heap_typeidx Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    (Success.value s <= 4294967295)%N /\
    (N.of_nat (m - Success.size s) <= 5)%N.
  Proof.
    unfold parse_heap_typeidx. intro Hparse.
    apply guardM_option_success in Hparse.
    destruct Hparse as [r [R [V S]]].
    destruct (Z.leb 0 (Success.value r)) eqn:B; [|discriminate].
    apply Z.leb_le in B.
    inversion V.
    apply parse_s33_guards in R. destruct R as [Range Width].
    split.
    - apply N2Z.inj_le. rewrite Z2N.id; lia.
    - rewrite <- S. exact Width.
  Qed.
End IntegerGuards.

Definition encoded_list {A} (encode : A -> list byte) (values : list A) :=
  List.concat (List.map encode values).

Lemma encoded_list_cons {A} (encode : A -> list byte) a values :
  encoded_list encode (a :: values) = encode a ++ encoded_list encode values.
Proof. reflexivity. Qed.

Lemma encoded_list_app {A} (encode : A -> list byte) left right :
  encoded_list encode (left ++ right) =
  encoded_list encode left ++ encoded_list encode right.
Proof.
  unfold encoded_list. now rewrite List.map_app, List.concat_app.
Qed.

Lemma split_list_twice {A} (values : list A) count :
  List.length values = 2 * count ->
  exists left right, values = left ++ right /\
    List.length left = count /\ List.length right = count.
Proof.
  intro Length. exists (List.firstn count values), (List.skipn count values).
  split; [symmetry; apply List.firstn_skipn |].
  split.
  - rewrite List.length_firstn, Nat.min_l; lia.
  - rewrite List.length_skipn. lia.
Qed.

Section ConcreteVectors.
  Context {A : Type} {n : nat}.
  Variable p : Parser (SizedList byte) byte option A n.
  Variable encode : A -> list byte.
  Variable valid : A -> Prop.
  Hypothesis Element :
    forall a, valid a -> forall rest
      (bound : List.length (encode a ++ rest) <= n),
    observe_leb (runParser p bound (mkSizedList (encode a ++ rest))) =
      Some (a, rest).

  Lemma parse_vec_positive_encode count values rest
      (Elements : List.Forall valid values)
      (Count : List.length values = Pos.to_nat count)
      (bound : List.length (encoded_list encode values ++ rest) <= n) :
    observe_leb
      (runParser (parse_vec_aux_positive p count)
        bound (mkSizedList (encoded_list encode values ++ rest))) =
    Some (values, rest).
  Proof.
    revert values rest Elements Count bound.
    induction count as [count IH | count IH |];
      intros values rest Elements Count bound.
    - rewrite Pos2Nat.inj_xI in Count.
      destruct values as [|a values]; [simpl in Count; lia |].
      inversion Elements as [|? ? Head Tail]; subst.
      destruct (split_list_twice values (Pos.to_nat count) ltac:(simpl in Count; lia))
        as [left [right [Split [Left Right]]]].
      subst values. apply List.Forall_app in Tail. destruct Tail as [VL VR].
      revert bound.
      rewrite encoded_list_cons, encoded_list_app, <- !List.app_assoc.
      intro bound. cbn [parse_vec_aux_positive].
      eapply observe_map_andbind_success with
        (a := a) (b := (left, right))
        (tail := encoded_list encode left ++ encoded_list encode right ++ rest).
      + now apply Element.
      + intro tail_bound.
        eapply observe_andbind_success with (a := left) (b := right)
          (tail := encoded_list encode right ++ rest).
        * now apply IH.
        * intro right_bound. now apply IH.
    - rewrite Pos2Nat.inj_xO in Count.
      destruct (split_list_twice values (Pos.to_nat count) Count)
        as [left [right [Split [Left Right]]]].
      subst values. apply List.Forall_app in Elements.
      destruct Elements as [VL VR].
      revert bound. rewrite encoded_list_app, <- List.app_assoc.
      intro bound. cbn [parse_vec_aux_positive].
      eapply observe_map_andbind_success with (a := left) (b := right)
        (tail := encoded_list encode right ++ rest).
      + now apply IH.
      + intro right_bound. now apply IH.
    - change (List.length values = 1) in Count.
      destruct values as [|a values]; [discriminate |].
      destruct values as [|extra values]; [|simpl in Count; lia].
      inversion Elements as [|? ? Head Tail]; subst.
      revert bound. cbn [encoded_list List.map List.concat].
      rewrite List.app_nil_r. intro bound.
      cbn [parse_vec_aux_positive]. rewrite observe_map_option.
      now rewrite (Element a Head rest bound).
  Qed.

  Lemma parse_vec_encode values rest
      (Elements : List.Forall valid values)
      (Range : (N.of_nat (List.length values) <= 4294967295)%N)
      (bound : List.length
        (leb128.encode_unsigned (N.of_nat (List.length values)) ++
          encoded_list encode values ++ rest) <= n) :
    observe_leb
      (runParser (parse_vec p) bound
        (mkSizedList
          (leb128.encode_unsigned (N.of_nat (List.length values)) ++
            encoded_list encode values ++ rest))) =
    Some (values, rest).
  Proof.
    assert (CountParse :
      observe_leb
        (runParser parse_vec_length bound
          (mkSizedList
            (leb128.encode_unsigned (N.of_nat (List.length values)) ++
              encoded_list encode values ++ rest))) =
      Some (N.of_nat (List.length values), encoded_list encode values ++ rest)).
    { unfold parse_vec_length. now apply parse_u32_encode. }
    unfold parse_vec.
    rewrite observe_alt_option, observe_guardM_option, CountParse.
    destruct values as [|a values]; [reflexivity |].
    assert (Nonzero :
      N.eqb (N.of_nat (List.length (a :: values))) 0 = false)
      by (apply N.eqb_neq; simpl; discriminate).
    rewrite Nonzero. cbn [option_map].
    unfold Combinators.bind.
    eapply observe_map_andbind_success with
      (a := N.of_nat (List.length (a :: values))) (b := a :: values)
      (tail := encoded_list encode (a :: values) ++ rest).
    - exact CountParse.
    - intro tail_bound. cbn [parse_vec_aux List.length N.of_nat].
      apply parse_vec_positive_encode; [exact Elements |].
      simpl. now rewrite SuccNat2Pos.id_succ.
  Qed.
End ConcreteVectors.

Section VectorImages.
  Context {A : Type} {n : nat}.
  Variable p : Parser (SizedList byte) byte option A n.
  Variable valid : A -> Prop.
  Hypothesis ElementImage :
    forall bs (bound : List.length bs <= n) a rest,
      observe_leb (runParser p bound (mkSizedList bs)) = Some (a, rest) ->
      valid a.

  Lemma parse_vec_positive_image count bs (bound : List.length bs <= n)
      values rest :
    observe_leb
      (runParser (parse_vec_aux_positive p count) bound (mkSizedList bs)) =
      Some (values, rest) ->
    List.Forall valid values /\ List.length values = Pos.to_nat count.
  Proof.
    revert bs bound values rest.
    induction count as [count IH | count IH |];
      intros bs bound values rest R; cbn [parse_vec_aux_positive] in R;
      apply observe_map_inv in R.
    - destruct R as [[a [left right]] [R E]]. simpl in E. subst values.
      apply observe_andbind_inv in R.
      destruct R as [tail [tb [Head R]]].
      apply observe_andbind_inv in R.
      destruct R as [middle [mb [Left Right]]].
      destruct (IH _ _ _ _ Left) as [VL LL].
      destruct (IH _ _ _ _ Right) as [VR LR].
      split.
      + constructor; [eapply ElementImage; eauto |].
        apply List.Forall_app. auto.
      + simpl. rewrite List.length_app, Pos2Nat.inj_xI. lia.
    - destruct R as [[left right] [R E]]. simpl in E. subst values.
      apply observe_andbind_inv in R.
      destruct R as [tail [tb [Left Right]]].
      destruct (IH _ _ _ _ Left) as [VL LL].
      destruct (IH _ _ _ _ Right) as [VR LR].
      split.
      + apply List.Forall_app. auto.
      + rewrite List.length_app, Pos2Nat.inj_xO. lia.
    - destruct R as [a [R E]]. simpl in E. subst values.
      split; [|reflexivity]. constructor; [|constructor].
      eapply ElementImage; eauto.
  Qed.

  Lemma parse_vec_image bs (bound : List.length bs <= n) values rest :
    observe_leb (runParser (parse_vec p) bound (mkSizedList bs)) =
      Some (values, rest) ->
    List.Forall valid values /\
    (N.of_nat (List.length values) <= 4294967295)%N.
  Proof.
    unfold parse_vec. rewrite observe_alt_option, observe_guardM_option.
    destruct (observe_leb
      (runParser parse_vec_length bound (mkSizedList bs)))
      as [[count tail]|] eqn:Count.
    - destruct (N.eqb count 0) eqn:Zero.
      + simpl. intro E. inversion E; subst. split; [constructor | discriminate].
      + cbn [option_map]. unfold Combinators.bind.
        intro R. apply observe_map_inv in R.
        destruct R as [[count' values'] [R E]]. simpl in E. subst values'.
        apply observe_andbind_inv in R.
        destruct R as [tail' [tb [C R]]].
        rewrite Count in C. inversion C; subst count' tail'.
        assert (Range : (count <= 4294967295)%N).
        { unfold parse_vec_length in Count. rewrite parse_u32_observe in Count.
          destruct (read_unsigned bs) as [[v suffix]|]; [|discriminate].
          destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
            [|discriminate].
          destruct (N.leb v 4294967295) eqn:V; [|discriminate].
          inversion Count; subst. now apply N.leb_le in V. }
        destruct count as [|count]; [discriminate Zero |].
        apply parse_vec_positive_image in R.
        destruct R as [Elements Length]. split; [exact Elements |].
        rewrite Length, positive_nat_N. exact Range.
    - cbn [option_map]. unfold Combinators.bind.
      intro R. apply observe_map_inv in R.
      destruct R as [[k vs] [R E]].
      apply observe_andbind_inv in R.
      destruct R as [tail' [tb [C R]]]. rewrite Count in C. discriminate.
  Qed.
End VectorImages.

Section VectorSizes.
  Context {A : Type} {n : nat}.
  Variable p : Parser (SizedList byte) byte option A n.
  Variable encode : A -> list byte.
  Hypothesis ElementSize :
    forall bs (bound : List.length bs <= n) a rest,
      observe_leb (runParser p bound (mkSizedList bs)) = Some (a, rest) ->
      List.length (encode a) <= List.length bs - List.length rest.

  Lemma parse_vec_positive_print_size count bs
      (bound : List.length bs <= n) values rest :
    observe_leb
      (runParser (parse_vec_aux_positive p count) bound (mkSizedList bs)) =
      Some (values, rest) ->
    List.length (encoded_list encode values) <=
      List.length bs - List.length rest.
  Proof.
    revert bs bound values rest.
    induction count as [count IH | count IH |];
      intros bs bound values rest R; cbn [parse_vec_aux_positive] in R;
      apply observe_map_inv in R.
    - destruct R as [[a [left right]] [R E]]. simpl in E. subst values.
      apply observe_andbind_inv in R.
      destruct R as [tail [tb [Head R]]].
      apply observe_andbind_inv in R.
      destruct R as [middle [mb [Left Right]]].
      pose proof (ElementSize _ _ _ _ Head) as HeadSize.
      pose proof (IH _ _ _ _ Left) as LeftSize.
      pose proof (IH _ _ _ _ Right) as RightSize.
      apply observe_consumes in Head, Left, Right.
      rewrite encoded_list_cons, encoded_list_app, !List.length_app. lia.
    - destruct R as [[left right] [R E]]. simpl in E. subst values.
      apply observe_andbind_inv in R.
      destruct R as [tail [tb [Left Right]]].
      pose proof (IH _ _ _ _ Left) as LeftSize.
      pose proof (IH _ _ _ _ Right) as RightSize.
      apply observe_consumes in Left, Right.
      rewrite encoded_list_app, List.length_app. lia.
    - destruct R as [a [R E]]. simpl in E. subst values.
      rewrite encoded_list_cons.
      change (List.length (encode a ++ nil) <=
        List.length bs - List.length rest).
      rewrite List.app_nil_r. eapply ElementSize; eauto.
  Qed.

  Lemma parse_vec_print_size bs (bound : List.length bs <= n) values rest :
    observe_leb (runParser (parse_vec p) bound (mkSizedList bs)) =
      Some (values, rest) ->
    List.length (binary_of_vec encode values) <=
      List.length bs - List.length rest.
  Proof.
    unfold parse_vec. rewrite observe_alt_option, observe_guardM_option.
    destruct (observe_leb
      (runParser parse_vec_length bound (mkSizedList bs)))
      as [[count tail]|] eqn:Count.
    - pose proof Count as Numeric.
      unfold parse_vec_length in Numeric. rewrite parse_u32_observe in Numeric.
      destruct (read_unsigned bs) as [[v suffix]|] eqn:Read;
        [|discriminate].
      destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
        [|discriminate].
      destruct (N.leb v 4294967295); [|discriminate].
      inversion Numeric; subst v suffix.
      pose proof (read_unsigned_print_size _ _ _ Read) as CountSize.
      pose proof (observe_consumes _ _ _ _ _ Count) as CountConsumes.
      destruct (N.eqb count 0) eqn:Zero.
      + apply N.eqb_eq in Zero. subst count.
        cbn [option_map]. intro E. inversion E; subst values rest.
        exact CountSize.
      + cbn [option_map]. unfold Combinators.bind.
        intro R. apply observe_map_inv in R.
        destruct R as [[count' values'] [R E]]. simpl in E. subst values'.
        apply observe_andbind_inv in R.
        destruct R as [tail' [tb [C R]]].
        rewrite Count in C. inversion C; subst count' tail'.
        destruct count as [|count]; [discriminate Zero |].
        pose proof (parse_vec_positive_print_size _ _ _ _ _ R) as Size.
        pose proof (observe_consumes _ _ _ _ _ R) as Consumes.
        pose proof (parse_vec_positive_image p (fun _ => True)
          ltac:(intros; exact I) _ _ _ _ _ R) as Image.
        destruct Image as [_ Length].
        unfold binary_of_vec, binary_of_u32_nat.
        change (List.length
          (leb128.encode_unsigned (N.of_nat (List.length values)) ++
            encoded_list encode values) <= List.length bs - List.length rest).
        rewrite List.length_app, Length, positive_nat_N. lia.
    - cbn [option_map]. unfold Combinators.bind.
      intro R. apply observe_map_inv in R.
      destruct R as [[k vs] [R E]].
      apply observe_andbind_inv in R.
      destruct R as [tail' [tb [C R]]]. rewrite Count in C. discriminate.
  Qed.
End VectorSizes.

Lemma parse_value_type_image n bs (bound : List.length bs <= n) t rest :
  observe_leb
    (runParser
      (@parse_value_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (t, rest) ->
  t <> T_bot.
Proof.
  unfold parse_value_type. intro R.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end;
  match goal with
  | H : observe_leb (runParser (Combinators.map _ _) _ _) = _ |- _ =>
      apply observe_map_inv in H; destruct H as [v [_ E]];
      subst t; discriminate
  end.
Qed.

Lemma parse_result_type_image n bs (bound : List.length bs <= n) ts rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ value_type n parse_value_type)
      bound (mkSizedList bs)) = Some (ts, rest) ->
  List.Forall (fun t => t <> T_bot) ts /\
  (N.of_nat (List.length ts) <= 4294967295)%N.
Proof.
  apply parse_vec_image. intros. eapply parse_value_type_image; eauto.
Qed.

Lemma parse_value_type_print_size n bs (bound : List.length bs <= n) t rest :
  observe_leb
    (runParser
      (@parse_value_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (t, rest) ->
  List.length (binary_of_value_type t :: nil) <=
    List.length bs - List.length rest.
Proof.
  intro R. apply observe_consumes in R. cbn [List.length]. lia.
Qed.

Lemma parse_result_type_print_size n bs (bound : List.length bs <= n) ts rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ value_type n parse_value_type)
      bound (mkSizedList bs)) = Some (ts, rest) ->
  List.length (binary_of_result_type ts) <=
    List.length bs - List.length rest.
Proof.
  apply parse_vec_print_size. intros.
  eapply parse_value_type_print_size; eauto.
Qed.

Lemma parse_number_type_encode t rest n
    (bound : List.length (binary_of_number_type t :: rest) <= n) :
  observe_leb
    (runParser
      (@parse_number_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_number_type t :: rest))) =
  Some (t, rest).
Proof. destruct t; reflexivity. Qed.

Lemma parse_vector_type_encode t rest n
    (bound : List.length (binary_of_vector_type t :: rest) <= n) :
  observe_leb
    (runParser
      (@parse_vector_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_vector_type t :: rest))) =
  Some (t, rest).
Proof. destruct t; reflexivity. Qed.

Lemma parse_reference_type_encode t rest n
    (bound : List.length (binary_of_reference_type t :: rest) <= n) :
  observe_leb
    (runParser
      (@parse_reference_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_reference_type t :: rest))) =
  Some (t, rest).
Proof. destruct t; reflexivity. Qed.

Lemma parse_value_type_encode t rest n
    (bound : List.length (binary_of_value_type t :: rest) <= n) :
  t <> T_bot ->
  observe_leb
    (runParser
      (@parse_value_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_value_type t :: rest))) =
  Some (t, rest).
Proof.
  intro Valid. destruct t as [i|v|r|]; [destruct i | destruct v | destruct r |];
    try contradiction; reflexivity.
Qed.

Lemma parse_result_type_encode values rest n
    (bound : List.length (binary_of_result_type values ++ rest) <= n) :
  List.Forall (fun t => t <> T_bot) values ->
  (N.of_nat (List.length values) <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ value_type n parse_value_type)
      bound (mkSizedList (binary_of_result_type values ++ rest))) =
  Some (values, rest).
Proof.
  intros Elements Range.
  unfold binary_of_result_type, binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := fun t => t <> T_bot).
  - intros t Good suffix suffix_bound. now apply parse_value_type_encode.
  - exact Elements.
  - exact Range.
Qed.

Lemma parse_function_type_encode args results rest n
    (bound : List.length (binary_of_functype (Tf args results) ++ rest) <= n) :
  List.Forall (fun t => t <> T_bot) args ->
  List.Forall (fun t => t <> T_bot) results ->
  (N.of_nat (List.length args) <= 4294967295)%N ->
  (N.of_nat (List.length results) <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_function_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_functype (Tf args results) ++ rest))) =
  Some (Tf args results, rest).
Proof.
  intros Args Results ArgsLength ResultsLength.
  unfold binary_of_functype in bound |- *.
  revert bound. cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  unfold parse_function_type, Combinators.rand.
  eapply observe_map_andbind_success with
    (a := x60) (b := Tf args results)
    (tail := binary_of_result_type args ++ binary_of_result_type results ++ rest).
  - reflexivity.
  - intro body_bound. unfold Combinators.and.
    eapply observe_map_andbind_success with
      (a := args) (b := results)
      (tail := binary_of_result_type results ++ rest).
    + now apply parse_result_type_encode.
    + intro result_bound. now apply parse_result_type_encode.
Qed.

Lemma parse_function_type_image n bs (bound : List.length bs <= n)
    args results rest :
  observe_leb
    (runParser
      (@parse_function_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (Tf args results, rest) ->
  List.Forall (fun t => t <> T_bot) args /\
  List.Forall (fun t => t <> T_bot) results /\
  (N.of_nat (List.length args) <= 4294967295)%N /\
  (N.of_nat (List.length results) <= 4294967295)%N.
Proof.
  unfold parse_function_type, Combinators.rand.
  intro R. apply observe_map_inv in R.
  destruct R as [[tag ft] [R E]]. simpl in E. subst ft.
  apply observe_andbind_inv in R.
  destruct R as [tail [tb [_ R]]].
  unfold Combinators.and in R. apply observe_map_inv in R.
  destruct R as [[args' results'] [R E]].
  inversion E; subst args' results'.
  apply observe_andbind_inv in R.
  destruct R as [middle [mb [Args Results]]].
  apply parse_result_type_image in Args, Results. tauto.
Qed.

Lemma parse_function_type_print_size n bs (bound : List.length bs <= n)
    ft rest :
  observe_leb
    (runParser
      (@parse_function_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (ft, rest) ->
  List.length (binary_of_functype ft) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_function_type, Combinators.rand.
  intro R. apply observe_map_inv in R.
  destruct R as [[tag ft'] [R E]]. simpl in E. subst ft'.
  apply observe_andbind_inv in R.
  destruct R as [tail [tb [Tag R]]].
  pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
  unfold Combinators.and in R. apply observe_map_inv in R.
  destruct R as [[args results] [R E]]. simpl in E. subst ft.
  apply observe_andbind_inv in R.
  destruct R as [middle [mb [Args Results]]].
  pose proof (parse_result_type_print_size _ _ _ _ _ Args) as ArgsSize.
  pose proof (parse_result_type_print_size _ _ _ _ _ Results) as ResultsSize.
  apply observe_consumes in Args, Results.
  unfold binary_of_functype. cbn [List.length].
  rewrite List.length_app. lia.
Qed.

Definition limits_representable (lim : limits) : Prop :=
  (lim_min lim <= 4294967295)%N /\
  match lim_max lim with
  | None => True
  | Some maximum => (maximum <= 4294967295)%N
  end.

Lemma parse_u32_image n bs (bound : List.length bs <= n) v rest :
  observe_leb
    (runParser
      (@parse_u32_as_N (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (v, rest) ->
  (v <= 4294967295)%N.
Proof.
  rewrite parse_u32_observe.
  destruct (read_unsigned bs) as [[x suffix]|]; [|discriminate].
  destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
    [|discriminate].
  destruct (N.leb x 4294967295) eqn:Range; [|discriminate].
  intro E. inversion E; subst. now apply N.leb_le in Range.
Qed.

Lemma parse_u32_print_size n bs (bound : List.length bs <= n) v rest :
  observe_leb
    (runParser
      (@parse_u32_as_N (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (v, rest) ->
  List.length (leb128.encode_unsigned v) <=
    List.length bs - List.length rest.
Proof.
  rewrite parse_u32_observe.
  destruct (read_unsigned bs) as [[x suffix]|] eqn:Read; [|discriminate].
  destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
    [|discriminate].
  destruct (N.leb x 4294967295); [|discriminate].
  intro E. inversion E; subst. now apply read_unsigned_print_size.
Qed.

Lemma parse_limits_image n bs (bound : List.length bs <= n) lim rest :
  observe_leb
    (runParser
      (@parse_limits (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (lim, rest) ->
  limits_representable lim.
Proof.
  unfold parse_limits. intro R. apply observe_alt_inv in R.
  destruct R as [R|R].
  - apply observe_rand_inv in R.
    destruct R as [tag [tail [tb [_ R]]]].
    apply observe_map_inv in R. destruct R as [minimum [R E]].
    subst lim. split; [|exact I]. eapply parse_u32_image; eauto.
  - apply observe_app_inv in R.
    destruct R as [f [maximum [tail [tb [R [Max E]]]]]].
    apply observe_rand_inv in R.
    destruct R as [tag [middle [mb [_ R]]]].
    apply observe_map_inv in R.
    destruct R as [minimum [Min F]]. subst f lim.
    split; eapply parse_u32_image; eauto.
Qed.

Lemma parse_table_type_image n bs (bound : List.length bs <= n) ty rest :
  observe_leb
    (runParser
      (@parse_table_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (ty, rest) ->
  limits_representable (tt_limits ty).
Proof.
  unfold parse_table_type. intro R. apply observe_app_inv in R.
  destruct R as [f [lim [tail [tb [R [Lim E]]]]]].
  apply observe_map_inv in R. destruct R as [ref [_ F]].
  subst f ty. cbn [tt_limits]. eapply parse_limits_image; eauto.
Qed.

Lemma parse_global_type_image n bs (bound : List.length bs <= n) ty rest :
  observe_leb
    (runParser
      (@parse_global_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (ty, rest) ->
  tg_t ty <> T_bot.
Proof.
  unfold parse_global_type. intro R. apply observe_app_inv in R.
  destruct R as [f [mut [tail [tb [R [_ E]]]]]].
  apply observe_map_inv in R. destruct R as [t [T F]].
  subst f ty. cbn [tg_t]. eapply parse_value_type_image; eauto.
Qed.

Lemma parse_mut_encode mut rest n
    (bound : List.length (binary_of_mutability mut ++ rest) <= n) :
  observe_leb
    (runParser
      (@parse_mut (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_mutability mut ++ rest))) =
  Some (mut, rest).
Proof. destruct mut; reflexivity. Qed.

Lemma parse_limits_encode lim rest n
    (bound : List.length (binary_of_limits lim ++ rest) <= n) :
  limits_representable lim ->
  observe_leb
    (runParser
      (@parse_limits (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_limits lim ++ rest))) =
  Some (lim, rest).
Proof.
  destruct lim as [minimum [maximum|]]; intros [Min Max].
  - unfold binary_of_limits in bound |- *. cbn [lim_min lim_max] in *.
    revert bound. rewrite !ssrnat.nat_of_binK.
    cbn [List.app]. rewrite <- List.app_assoc. intro bound.
    unfold parse_limits. rewrite observe_alt_option.
    change (observe_leb
      (runParser
        ((exact_byte x01 &>
          ((fun lo hi => {| lim_min := lo; lim_max := Some hi |}) <$>
            parse_u32_as_N)) <*> parse_u32_as_N :
          Parser (SizedList byte) byte option limits n)
        bound
        (mkSizedList (x01 :: leb128.encode_unsigned minimum ++
          leb128.encode_unsigned maximum ++ rest))) =
      Some ({| lim_min := minimum; lim_max := Some maximum |}, rest)).
    eapply observe_app_success with
      (f := fun hi => {| lim_min := minimum; lim_max := Some hi |})
      (a := maximum) (tail := leb128.encode_unsigned maximum ++ rest).
    + unfold Combinators.rand, Combinators.and.
      eapply observe_map_andbind_success with (a := x01)
        (b := fun hi => {| lim_min := minimum; lim_max := Some hi |})
        (tail := leb128.encode_unsigned minimum ++
          leb128.encode_unsigned maximum ++ rest).
      * reflexivity.
      * intro tb. rewrite observe_map_option, parse_u32_encode by exact Min.
        reflexivity.
    + intro mb. now apply parse_u32_encode.
  - unfold binary_of_limits in bound |- *. cbn [lim_min lim_max] in *.
    revert bound. rewrite !ssrnat.nat_of_binK. intro bound.
    unfold parse_limits. rewrite observe_alt_option.
    assert (First :
      observe_leb
        (runParser
          (exact_byte x00 &>
            ((fun lo => {| lim_min := lo; lim_max := None |}) <$> parse_u32_as_N) :
            Parser (SizedList byte) byte option limits n)
          bound (mkSizedList
            ((x00 :: leb128.encode_unsigned minimum) ++ rest))) =
      Some ({| lim_min := minimum; lim_max := None |}, rest)).
    { unfold Combinators.rand, Combinators.and.
      eapply observe_map_andbind_success with (a := x00)
        (b := {| lim_min := minimum; lim_max := None |})
        (tail := leb128.encode_unsigned minimum ++ rest).
      - reflexivity.
      - intro tb. rewrite observe_map_option, parse_u32_encode by exact Min.
        reflexivity. }
    rewrite First. reflexivity.
Qed.

Lemma parse_limits_print_size n bs (bound : List.length bs <= n) lim rest :
  observe_leb
    (runParser
      (@parse_limits (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (lim, rest) ->
  List.length (binary_of_limits lim) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_limits. intro R. apply observe_alt_inv in R.
  destruct R as [R|R].
  - apply observe_rand_inv in R.
    destruct R as [tag [tail [tb [Tag R]]]].
    pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
    apply observe_map_inv in R. destruct R as [minimum [R E]].
    subst lim. pose proof (parse_u32_print_size _ _ _ _ _ R) as Size.
    apply observe_consumes in R.
    unfold binary_of_limits. cbn [lim_min lim_max List.length].
    rewrite ssrnat.nat_of_binK. lia.
  - apply observe_app_inv in R.
    destruct R as [f [maximum [tail [tb [R [Max E]]]]]].
    pose proof (parse_u32_print_size _ _ _ _ _ Max) as MaxSize.
    apply observe_consumes in Max.
    apply observe_rand_inv in R.
    destruct R as [tag [middle [mb [Tag R]]]].
    pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
    apply observe_map_inv in R.
    destruct R as [minimum [Min F]]. subst f lim.
    pose proof (parse_u32_print_size _ _ _ _ _ Min) as MinSize.
    apply observe_consumes in Min.
    unfold binary_of_limits. cbn [lim_min lim_max List.length].
    rewrite !ssrnat.nat_of_binK, List.length_app. lia.
Qed.

Lemma parse_table_type_encode ty rest n
    (bound : List.length (binary_of_table_type ty ++ rest) <= n) :
  limits_representable (tt_limits ty) ->
  observe_leb
    (runParser
      (@parse_table_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_table_type ty ++ rest))) =
  Some (ty, rest).
Proof.
  destruct ty as [lim ref]. intro Valid.
  unfold binary_of_table_type, parse_table_type.
  cbn [tt_limits tt_elem_type List.app] in *.
  eapply observe_app_success with
    (f := fun lim => {| tt_limits := lim; tt_elem_type := ref |})
    (a := lim) (tail := binary_of_limits lim ++ rest).
  - rewrite observe_map_option, parse_reference_type_encode. reflexivity.
  - intro tb. now apply parse_limits_encode.
Qed.

Lemma parse_global_type_encode ty rest n
    (bound : List.length (binary_of_global_type ty ++ rest) <= n) :
  tg_t ty <> T_bot ->
  observe_leb
    (runParser
      (@parse_global_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_global_type ty ++ rest))) =
  Some (ty, rest).
Proof.
  destruct ty as [mut ty]. intro Valid.
  unfold binary_of_global_type, parse_global_type.
  cbn [tg_t tg_mut List.app seq.cat] in *.
  eapply observe_app_success with
    (f := fun mut => Build_global_type mut ty)
    (a := mut) (tail := binary_of_mutability mut ++ rest).
  - rewrite observe_map_option.
    rewrite parse_value_type_encode by exact Valid.
    reflexivity.
  - intro tb. apply parse_mut_encode.
Qed.

Lemma encoded_byte_list bs :
  encoded_list (fun b : byte => b :: nil) bs = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity |].
  change (b :: encoded_list (fun b : byte => b :: nil) bs = b :: bs).
  now rewrite IH.
Qed.

Lemma parse_byte_vec_encode bs rest n
    (bound : List.length (binary_of_name bs ++ rest) <= n) :
  (N.of_nat (List.length bs) <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ byte n anyTok)
      bound (mkSizedList (binary_of_name bs ++ rest))) =
  Some (bs, rest).
Proof.
  intro Range.
  unfold binary_of_name, binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := fun _ => True).
  - intros b _ suffix tb. reflexivity.
  - apply List.Forall_forall. auto.
  - exact Range.
Qed.

Definition name_representable (name : name) : Prop :=
  utf8_valid name = true /\
  (N.of_nat (List.length name) <= 4294967295)%N.

Lemma parse_name_encode name rest n
    (bound : List.length (binary_of_name name ++ rest) <= n) :
  name_representable name ->
  observe_leb
    (runParser
      (@parse_name (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_name name ++ rest))) =
  Some (name, rest).
Proof.
  intros [Utf8 Range]. unfold parse_name.
  rewrite observe_guardM_option, parse_byte_vec_encode by exact Range.
  rewrite Utf8. reflexivity.
Qed.

Lemma parse_name_image n bs (bound : List.length bs <= n) name rest :
  observe_leb
    (runParser
      (@parse_name (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (name, rest) ->
  name_representable name.
Proof.
  unfold parse_name. rewrite observe_guardM_option.
  destruct (observe_leb
    (runParser (parse_vec anyTok) bound (mkSizedList bs)))
    as [[bytes suffix]|] eqn:Bytes; [|discriminate].
  destruct (utf8_valid bytes) eqn:Utf8; [|discriminate].
  intro E. inversion E; subst. split; [exact Utf8 |].
  eapply parse_vec_image in Bytes.
  - exact (proj2 Bytes).
  - intros. exact I.
Qed.

Lemma parse_name_print_size n bs (bound : List.length bs <= n) name rest :
  observe_leb
    (runParser
      (@parse_name (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (name, rest) ->
  List.length (binary_of_name name) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_name. rewrite observe_guardM_option.
  destruct (observe_leb
    (runParser (parse_vec anyTok) bound (mkSizedList bs)))
    as [[bytes suffix]|] eqn:Bytes; [|discriminate].
  destruct (utf8_valid bytes); [|discriminate].
  intro E. inversion E; subst.
  eapply parse_vec_print_size in Bytes; [exact Bytes |].
  intros input ib b leftover R.
  apply observe_consumes in R. cbn [List.length]. lia.
Qed.

Section SectionSizes.
  Context {Toks : nat -> Type} `{Sized Toks Byte.byte}.
  Context {A : Type} {m n : nat}.
  Variable bound : m <= n.
  Variable input : Toks m.

  Lemma length_prefixed_payload_guards
      (payload : Parser Toks Byte.byte option A n) s :
    runParser
      (Combinators.bind parse_u32_as_N
        (fun sz => assert_sized payload (fun consumed => N.eqb sz consumed)))
      bound input = Some s ->
    exists r,
      runParser parse_u32_as_N bound input = Some r /\
      (Success.value r <= 4294967295)%N /\
      N.of_nat (Success.size r - Success.size s) = Success.value r.
  Proof.
    intro R. apply run_bind_option_success in R.
    destruct R as [r [t [R [T [V S]]]]].
    change (runParser
      (assert_sized payload
        (fun consumed => N.eqb (Success.value r) consumed))
      (Nat.le_trans _ _ _ (Nat.le_refl _)
        (Nat.lt_le_incl _ _
          (Nat.le_trans _ _ _ (Success.small r) bound)))
      (Success.leftovers r) = Some t) in T.
    apply assert_sized_option_correct in T.
    destruct T as [_ W].
    apply N.eqb_eq in W.
    exists r. split; [exact R |].
    split.
    - now apply parse_u32_as_N_guards in R.
    - rewrite S. symmetry. exact W.
  Qed.
End SectionSizes.

Lemma parse_exact_byte_encode b rest n
    (bound : List.length (b :: rest) <= n) :
  observe_leb
    (runParser
      (@exact_byte (SizedList byte) _ option _ _ _ _ _ _ b n)
      bound (mkSizedList (b :: rest))) = Some (b, rest).
Proof. destruct b; reflexivity. Qed.

Lemma bin_of_nat_eq n : ssrnat.bin_of_nat n = N.of_nat n.
Proof.
  rewrite (N_nat_bin (ssrnat.bin_of_nat n)), ssrnat.bin_of_natK.
  reflexivity.
Qed.

Section SectionCodecs.
  Context {A : Type} {n : nat}.
  Variable id : byte.
  Variable payload : Parser (SizedList byte) byte option A n.
  Variable encode : A -> list byte.
  Variable valid : A -> Prop.
  Hypothesis PayloadEncode :
    forall a, valid a -> forall rest
      (bound : List.length (encode a ++ rest) <= n),
      observe_leb (runParser payload bound (mkSizedList (encode a ++ rest))) =
        Some (a, rest).

  Lemma parse_section_encode a rest
      (bound : List.length ((id :: with_length (encode a)) ++ rest) <= n) :
    valid a ->
    (N.of_nat (List.length (encode a)) <= 4294967295)%N ->
    observe_leb
      (runParser (parse_section id payload) bound
        (mkSizedList ((id :: with_length (encode a)) ++ rest))) =
      Some (a, rest).
  Proof.
    intros Valid Range. unfold with_length in bound |- *.
    revert bound. rewrite bin_of_nat_eq.
    cbn [List.app]. rewrite <- List.app_assoc. intro bound.
    unfold parse_section, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with (a := id) (b := a)
      (tail := leb128.encode_unsigned (N.of_nat (List.length (encode a))) ++
        encode a ++ rest).
    - apply parse_exact_byte_encode.
    - intro tb. unfold Combinators.bind.
      eapply observe_map_andbind_success with
        (a := N.of_nat (List.length (encode a))) (b := a)
        (tail := encode a ++ rest).
      + now apply parse_u32_encode.
      + intro pb. rewrite observe_assert_sized_option,
          PayloadEncode by exact Valid.
        rewrite List.length_app, Nat.add_sub, N.eqb_refl. reflexivity.
  Qed.

  Hypothesis PayloadImage :
    forall bs (bound : List.length bs <= n) a rest,
      observe_leb (runParser payload bound (mkSizedList bs)) = Some (a, rest) ->
      valid a.
  Hypothesis PayloadSize :
    forall bs (bound : List.length bs <= n) a rest,
      observe_leb (runParser payload bound (mkSizedList bs)) = Some (a, rest) ->
      List.length (encode a) <= List.length bs - List.length rest.

  Lemma parse_section_image bs (bound : List.length bs <= n) a rest :
    observe_leb
      (runParser (parse_section id payload) bound (mkSizedList bs)) =
      Some (a, rest) ->
    valid a /\ (N.of_nat (List.length (encode a)) <= 4294967295)%N.
  Proof.
    unfold parse_section. intro R. apply observe_rand_inv in R.
    destruct R as [tag [tail [tb [_ R]]]].
    unfold Combinators.bind in R. apply observe_map_inv in R.
    destruct R as [[size a'] [R E]]. simpl in E. subst a'.
    apply observe_andbind_inv in R.
    destruct R as [middle [mb [Size R]]].
    pose proof (parse_u32_image _ _ _ _ _ Size) as Range.
    rewrite observe_assert_sized_option in R.
    destruct (observe_leb (runParser payload mb (mkSizedList middle)))
      as [[v suffix]|] eqn:P; [|discriminate].
    destruct (N.eqb size
      (N.of_nat (List.length middle - List.length suffix))) eqn:Width;
      [|discriminate].
    inversion R; subst v suffix.
    split; [eapply PayloadImage; eauto |].
    pose proof (PayloadSize _ _ _ _ P).
    apply N.eqb_eq in Width. lia.
  Qed.

  Lemma parse_section_print_size bs (bound : List.length bs <= n) a rest :
    observe_leb
      (runParser (parse_section id payload) bound (mkSizedList bs)) =
      Some (a, rest) ->
    List.length (id :: with_length (encode a)) <=
      List.length bs - List.length rest.
  Proof.
    unfold parse_section. intro R. apply observe_rand_inv in R.
    destruct R as [tag [tail [tb [Tag R]]]].
    pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
    unfold Combinators.bind in R. apply observe_map_inv in R.
    destruct R as [[size a'] [R E]]. simpl in E. subst a'.
    apply observe_andbind_inv in R.
    destruct R as [middle [mb [Size R]]].
    pose proof (parse_u32_print_size _ _ _ _ _ Size) as SizeSize.
    pose proof (observe_consumes _ _ _ _ _ Size) as SizeConsumes.
    rewrite observe_assert_sized_option in R.
    destruct (observe_leb (runParser payload mb (mkSizedList middle)))
      as [[v suffix]|] eqn:P; [|discriminate].
    destruct (N.eqb size
      (N.of_nat (List.length middle - List.length suffix))) eqn:Width;
      [|discriminate].
    inversion R; subst v suffix.
    pose proof (PayloadSize _ _ _ _ P) as PayloadBound.
    pose proof (observe_consumes _ _ _ _ _ P) as PayloadConsumes.
    apply N.eqb_eq in Width.
    assert (Small : (N.of_nat (List.length (encode a)) <= size)%N) by lia.
    pose proof (encode_unsigned_length_monotone _ _ Small) as PrefixBound.
    unfold with_length. cbn [List.length].
    rewrite bin_of_nat_eq, List.length_app. lia.
  Qed.
End SectionCodecs.

Definition expand_nat_locals (groups : list (nat * value_type)) :
    list value_type :=
  List.concat (List.map (fun '(count, ty) => List.repeat ty count) groups).

Lemma expand_nat_locals_app left right :
  expand_nat_locals (left ++ right) =
  expand_nat_locals left ++ expand_nat_locals right.
Proof.
  unfold expand_nat_locals. now rewrite List.map_app, List.concat_app.
Qed.

Lemma bunch_locals_aux_expands ty count acc locals :
  expand_nat_locals (bunch_locals_aux ty count acc locals) =
  expand_nat_locals (List.rev acc) ++ List.repeat ty count ++ locals.
Proof.
  revert ty count acc.
  induction locals as [|head locals IH]; intros ty count acc.
  - cbn [bunch_locals_aux List.rev].
    rewrite expand_nat_locals_app.
    change (expand_nat_locals (List.rev acc) ++ List.repeat ty count ++ nil =
      expand_nat_locals (List.rev acc) ++ List.repeat ty count ++ nil).
    reflexivity.
  - cbn [bunch_locals_aux].
    destruct (eqtype.eq_op ty head) eqn:Equal.
    + assert (E : ty = head) by
        (apply (ssrbool.elimT (@eqtype.eqP _ ty head)); exact Equal).
      subst head. rewrite IH, List.repeat_app.
      cbn [List.repeat]. rewrite <- !List.app_assoc. reflexivity.
    + rewrite IH. cbn [List.rev].
      rewrite expand_nat_locals_app.
      change
        ((expand_nat_locals (List.rev acc) ++ List.repeat ty count ++ nil) ++
          head :: locals =
         expand_nat_locals (List.rev acc) ++ List.repeat ty count ++
          head :: locals).
      rewrite <- List.app_assoc, List.app_nil_r. reflexivity.
Qed.

Lemma bunch_locals_expands locals :
  expand_nat_locals (bunch_locals locals) = locals.
Proof.
  destruct locals as [|ty locals]; [reflexivity |].
  unfold bunch_locals. rewrite bunch_locals_aux_expands. reflexivity.
Qed.

Definition binary_local_groups (groups : list (nat * value_type)) :=
  List.map (fun '(count, ty) => (N.of_nat count, ty)) groups.

Lemma binary_local_groups_count groups acc :
  List.fold_left N.add (List.map fst (binary_local_groups groups)) acc =
  (acc + N.of_nat (List.length (expand_nat_locals groups)))%N.
Proof.
  revert acc. induction groups as [|[count ty] groups IH]; intro acc.
  - cbn [binary_local_groups List.map List.fold_left expand_nat_locals
      List.concat List.length]. lia.
  - change
      (List.fold_left N.add (List.map fst (binary_local_groups groups))
        (acc + N.of_nat count)%N =
       (acc + N.of_nat
         (List.length (List.repeat ty count ++ expand_nat_locals groups)))%N).
    rewrite IH, List.length_app, List.repeat_length, Nat2N.inj_add. lia.
Qed.

Lemma binary_local_groups_expand groups :
  List.concat
    (List.map
      (fun '(count, ty) => List.repeat ty (N.to_nat count))
      (binary_local_groups groups)) = expand_nat_locals groups.
Proof.
  induction groups as [|[count ty] groups IH]; [reflexivity |].
  change
    (List.repeat ty (N.to_nat (N.of_nat count)) ++
      List.concat
        (List.map (fun '(count, ty) => List.repeat ty (N.to_nat count))
          (binary_local_groups groups)) =
     List.repeat ty count ++ expand_nat_locals groups).
  now rewrite Nat2N.id, IH.
Qed.

Lemma verify_bunch_locals locals :
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  verify_locals (binary_local_groups (bunch_locals locals)) = Some locals.
Proof.
  intro Range. unfold verify_locals.
  rewrite binary_local_groups_count, bunch_locals_expands.
  cbn [N.add].
  assert (Fits : (N.of_nat (List.length locals) <? 4294967296)%N = true)
    by (apply N.ltb_lt; lia).
  rewrite Fits, binary_local_groups_expand, bunch_locals_expands.
  reflexivity.
Qed.

Lemma binary_locals_count (groups : list (N * value_type)) acc :
  List.fold_left N.add (List.map fst groups) acc =
  (acc + N.of_nat
    (List.length
      (List.concat
        (List.map (fun '(count, ty) => List.repeat ty (N.to_nat count))
          groups))))%N.
Proof.
  revert acc. induction groups as [|[count ty] groups IH]; intro acc.
  - cbn [List.map List.fold_left List.concat List.length]. lia.
  - cbn [List.map List.fold_left fst List.concat].
    rewrite List.length_app, List.repeat_length, Nat2N.inj_add, N2Nat.id, IH.
    lia.
Qed.

Lemma verify_locals_length groups locals :
  verify_locals groups = Some locals ->
  (N.of_nat (List.length locals) <= 4294967295)%N.
Proof.
  unfold verify_locals. rewrite binary_locals_count.
  cbn [N.add].
  destruct (N.ltb _ 4294967296) eqn:Fits; [|discriminate].
  intro E. inversion E; subst locals.
  apply N.ltb_lt in Fits. lia.
Qed.

Lemma bunch_locals_aux_types (P : value_type -> Prop) ty count acc locals :
  P ty ->
  List.Forall (fun group => P (snd group)) acc ->
  List.Forall P locals ->
  List.Forall (fun group => P (snd group))
    (bunch_locals_aux ty count acc locals).
Proof.
  revert ty count acc.
  induction locals as [|head locals IH]; intros ty count acc Ty Acc Locals.
  - cbn [bunch_locals_aux]. apply List.Forall_rev.
    constructor; assumption.
  - inversion Locals as [|? ? Head Tail]; subst.
    cbn [bunch_locals_aux].
    destruct (eqtype.eq_op ty head); apply IH; auto.
Qed.

Lemma bunch_locals_types (P : value_type -> Prop) locals :
  List.Forall P locals ->
  List.Forall (fun group => P (snd group)) (bunch_locals locals).
Proof.
  destruct locals as [|ty locals]; [constructor |].
  intro Valid. inversion Valid; subst.
  apply bunch_locals_aux_types; auto.
Qed.

Lemma local_group_count_bound groups count ty :
  List.In (count, ty) groups ->
  count <= List.length (expand_nat_locals groups).
Proof.
  induction groups as [|[head ty'] groups IH]; [contradiction |].
  intros [E|In].
  - inversion E; subst.
    change (count <=
      List.length (List.repeat ty count ++ expand_nat_locals groups)).
    rewrite List.length_app, List.repeat_length. lia.
  - specialize (IH In).
    change (count <=
      List.length (List.repeat ty' head ++ expand_nat_locals groups)).
    rewrite List.length_app. lia.
Qed.

Lemma bunch_locals_counts locals :
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  List.Forall
    (fun group => (N.of_nat (fst group) <= 4294967295)%N)
    (bunch_locals locals).
Proof.
  intro Range. apply List.Forall_forall. intros [count ty] In.
  pose proof (local_group_count_bound _ _ _ In) as Bound.
  rewrite bunch_locals_expands in Bound. cbn [fst]. lia.
Qed.

Lemma bunch_locals_aux_group_count ty count acc locals :
  List.length (bunch_locals_aux ty count acc locals) <=
    List.length acc + S (List.length locals).
Proof.
  revert ty count acc.
  induction locals as [|head locals IH]; intros ty count acc.
  - cbn [bunch_locals_aux]. rewrite List.length_rev. simpl. lia.
  - cbn [bunch_locals_aux].
    destruct (eqtype.eq_op ty head).
    + specialize (IH ty (ssrnat.addn count 1) acc).
      cbn [List.length]. lia.
    + specialize (IH head 1 ((count, ty) :: acc)). simpl in *. lia.
Qed.

Lemma bunch_locals_group_count locals :
  List.length (bunch_locals locals) <= List.length locals.
Proof.
  destruct locals as [|ty locals]; [reflexivity |].
  apply (bunch_locals_aux_group_count ty 1 nil locals).
Qed.

Definition binary_of_binary_local (group : N * value_type) : list byte :=
  leb128.encode_unsigned (fst group) ++ binary_of_value_type (snd group) :: nil.

Lemma binary_local_groups_bytes groups :
  binary_of_vec binary_of_binary_local (binary_local_groups groups) =
  binary_of_vec binary_of_local groups.
Proof.
  unfold binary_of_vec, binary_local_groups.
  rewrite List.length_map. f_equal.
  unfold encoded_list. rewrite List.map_map.
  f_equal. apply List.map_ext. intros [count ty].
  unfold binary_of_binary_local, binary_of_local. cbn [fst snd].
  now rewrite bin_of_nat_eq.
Qed.

Definition local_group_representable (group : N * value_type) : Prop :=
  (fst group <= 4294967295)%N /\ snd group <> T_bot.

Lemma parse_locals_encode group rest n
    (bound : List.length (binary_of_binary_local group ++ rest) <= n) :
  local_group_representable group ->
  observe_leb
    (runParser
      (@parse_locals (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_binary_local group ++ rest))) =
  Some (group, rest).
Proof.
  destruct group as [count ty]. intros [Count Ty].
  unfold binary_of_binary_local in bound |- *. cbn [fst snd] in *.
  revert bound. rewrite <- List.app_assoc. cbn [List.app]. intro bound.
  unfold parse_locals, Combinators.and.
  eapply observe_andbind_success with
    (a := count) (b := ty) (tail := binary_of_value_type ty :: rest).
  - now apply parse_u32_encode.
  - intro tb. now apply parse_value_type_encode.
Qed.

Lemma parse_locals_image n bs (bound : List.length bs <= n) group rest :
  observe_leb
    (runParser
      (@parse_locals (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (group, rest) ->
  local_group_representable group.
Proof.
  destruct group as [count ty]. unfold parse_locals, Combinators.and.
  intro R. apply observe_andbind_inv in R.
  destruct R as [tail [tb [Count Ty]]]. split.
  - eapply parse_u32_image; eauto.
  - eapply parse_value_type_image; eauto.
Qed.

Lemma parse_locals_print_size n bs (bound : List.length bs <= n) group rest :
  observe_leb
    (runParser
      (@parse_locals (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (group, rest) ->
  List.length (binary_of_binary_local group) <=
    List.length bs - List.length rest.
Proof.
  destruct group as [count ty]. unfold parse_locals, Combinators.and.
  intro R. apply observe_andbind_inv in R.
  destruct R as [tail [tb [Count Ty]]].
  pose proof (parse_u32_print_size _ _ _ _ _ Count) as CountSize.
  apply observe_consumes in Count, Ty.
  unfold binary_of_binary_local. cbn [fst snd].
  rewrite List.length_app. cbn [List.length]. lia.
Qed.

Lemma bunch_locals_representable locals :
  List.Forall (fun ty => ty <> T_bot) locals ->
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  List.Forall local_group_representable
    (binary_local_groups (bunch_locals locals)).
Proof.
  intros Types Count.
  pose proof (bunch_locals_types _ _ Types) as GroupTypes.
  pose proof (bunch_locals_counts _ Count) as GroupCounts.
  apply List.Forall_forall. intros [c ty] In.
  apply List.in_map_iff in In.
  destruct In as [[count ty'] [E In]]. inversion E; subst c ty'.
  apply List.Forall_forall with (x := (count, ty)) in GroupTypes, GroupCounts;
    [split; assumption | exact In | exact In].
Qed.

Lemma parse_bunched_locals_encode locals rest n
    (bound : List.length
      (binary_of_vec binary_of_local (bunch_locals locals) ++ rest) <= n) :
  List.Forall (fun ty => ty <> T_bot) locals ->
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ (N * value_type) n
        parse_locals)
      bound
      (mkSizedList
        (binary_of_vec binary_of_local (bunch_locals locals) ++ rest))) =
  Some (binary_local_groups (bunch_locals locals), rest).
Proof.
  intros Types Count.
  revert bound. rewrite <- binary_local_groups_bytes. intro bound.
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := local_group_representable).
  - intros. now apply parse_locals_encode.
  - now apply bunch_locals_representable.
  - unfold binary_local_groups. rewrite List.length_map.
    pose proof (bunch_locals_group_count locals). lia.
Qed.

Lemma verify_locals_types (P : value_type -> Prop) groups locals :
  List.Forall (fun group => P (snd group)) groups ->
  verify_locals groups = Some locals ->
  List.Forall P locals.
Proof.
  intros Types. unfold verify_locals.
  destruct (N.ltb _ _); [|discriminate].
  intro E. inversion E; subst locals.
  induction groups as [|[count ty] groups IH]; [constructor |].
  inversion Types as [|? ? Head Tail]; subst.
  cbn [List.map List.concat].
  apply List.Forall_app. split.
  - apply List.Forall_forall. intros t In.
    apply List.repeat_spec in In. now subst t.
  - now apply IH.
Qed.

Lemma parse_code_func_locals_image n bs (bound : List.length bs <= n)
    locals body rest :
  observe_leb
    (runParser
      (@parse_code_func (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some ((locals, body), rest) ->
  List.Forall (fun ty => ty <> T_bot) locals /\
  (N.of_nat (List.length locals) <= 4294967295)%N.
Proof.
  unfold parse_code_func. rewrite observe_guardM_option.
  destruct (observe_leb
    (runParser (parse_vec parse_locals <&> parse_expr) bound (mkSizedList bs)))
    as [[[groups expr] suffix]|] eqn:Parsed; [|discriminate].
  destruct (verify_locals groups) as [types|] eqn:Verified; [|discriminate].
  intro E. inversion E; subst types expr suffix.
  unfold Combinators.and in Parsed. apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [Groups _]]].
  assert (Types : List.Forall local_group_representable groups).
  { eapply parse_vec_image in Groups.
    - exact (proj1 Groups).
    - intros. eapply parse_locals_image; eauto. }
  split.
  - eapply verify_locals_types; [|exact Verified].
    apply List.Forall_forall. intros group In.
    apply List.Forall_forall with (x := group) in Types; [exact (proj2 Types) |].
    exact In.
  - now apply verify_locals_length in Verified.
Qed.

Lemma parse_code_func_encode locals body rest n
    (bound : List.length (binary_of_code_func locals body ++ rest) <= n) :
  List.Forall (fun ty => ty <> T_bot) locals ->
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  (forall suffix (tb : List.length (binary_of_expr body ++ suffix) <= n),
    observe_leb
      (runParser
        (@parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
        tb (mkSizedList (binary_of_expr body ++ suffix))) =
    Some (body, suffix)) ->
  observe_leb
    (runParser
      (@parse_code_func (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_code_func locals body ++ rest))) =
  Some ((locals, body), rest).
Proof.
  intros Types Count Body.
  unfold binary_of_code_func in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  unfold parse_code_func. rewrite observe_guardM_option.
  match goal with
  | |- context [observe_leb ?result] =>
      assert (Parsed : observe_leb result =
        Some ((binary_local_groups (bunch_locals locals), body), rest))
  end.
  { unfold Combinators.and.
    eapply observe_andbind_success with
      (a := binary_local_groups (bunch_locals locals)) (b := body)
      (tail := binary_of_expr body ++ rest).
    - now apply parse_bunched_locals_encode.
    - intro tb. apply Body. }
  rewrite Parsed, verify_bunch_locals by exact Count. reflexivity.
Qed.

Definition function_type_representable (ft : function_type) : Prop :=
  let 'Tf args results := ft in
  List.Forall (fun t => t <> T_bot) args /\
  List.Forall (fun t => t <> T_bot) results /\
  (N.of_nat (List.length args) <= 4294967295)%N /\
  (N.of_nat (List.length results) <= 4294967295)%N.

Definition types_representable (types : list function_type) : Prop :=
  List.Forall function_type_representable types /\
  (N.of_nat (List.length types) <= 4294967295)%N.

Lemma parse_function_types_encode types rest n
    (bound : List.length (binary_of_vec binary_of_functype types ++ rest) <= n) :
  types_representable types ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ function_type n
        parse_function_type)
      bound (mkSizedList (binary_of_vec binary_of_functype types ++ rest))) =
  Some (types, rest).
Proof.
  intros [Elements Count].
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := function_type_representable).
  - intros [args results] [Args [Results [AL RL]]] suffix tb.
    now apply parse_function_type_encode.
  - exact Elements.
  - exact Count.
Qed.

Lemma parse_function_types_image n bs (bound : List.length bs <= n)
    types rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ function_type n
        parse_function_type)
      bound (mkSizedList bs)) = Some (types, rest) ->
  types_representable types.
Proof.
  apply parse_vec_image.
  intros input ib [args results] suffix R.
  now apply parse_function_type_image in R.
Qed.

Lemma parse_function_types_print_size n bs (bound : List.length bs <= n)
    types rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ function_type n
        parse_function_type)
      bound (mkSizedList bs)) = Some (types, rest) ->
  List.length (binary_of_vec binary_of_functype types) <=
    List.length bs - List.length rest.
Proof.
  apply parse_vec_print_size. intros.
  eapply parse_function_type_print_size; eauto.
Qed.

Lemma parse_typesec_encode types rest n
    (bound : List.length (binary_of_typesec types ++ rest) <= n) :
  types_representable types ->
  (N.of_nat (List.length (binary_of_vec binary_of_functype types)) <=
    4294967295)%N ->
  observe_leb
    (runParser
      (@parse_typesec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_typesec types ++ rest))) =
  Some (types, rest).
Proof.
  apply parse_section_encode with (valid := types_representable).
  intros. now apply parse_function_types_encode.
Qed.

Lemma parse_typesec_image n bs (bound : List.length bs <= n) types rest :
  observe_leb
    (runParser
      (@parse_typesec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (types, rest) ->
  types_representable types /\
  (N.of_nat (List.length (binary_of_vec binary_of_functype types)) <=
    4294967295)%N.
Proof.
  apply parse_section_image with
    (payload := parse_vec parse_function_type)
    (encode := binary_of_vec binary_of_functype).
  - intros. eapply parse_function_types_image; eauto.
  - intros. eapply parse_function_types_print_size; eauto.
Qed.

Section VectorLengths.
  Context {Toks : nat -> Type} `{Sized Toks Byte.byte}.
  Context {A : Type} {m n : nat}.
  Variable bound : m <= n.
  Variable input : Toks m.

  (** This theorem covers every successful representation of a zero u32
      length, not just the canonical single zero byte. *)
  Lemma parse_vec_zero_length
      (p : Parser Toks Byte.byte option A n) s :
    runParser (@parse_vec_length Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    Success.value s = 0%N ->
    runParser (parse_vec p) bound input =
      Some (Success.map (fun _ => @nil A) s).
  Proof.
    intros R V.
    unfold parse_vec.
    rewrite run_alt_option, run_guardM_option, R.
    unfold Success.guardM. rewrite V. simpl.
    reflexivity.
  Qed.

  (** For positive counts, the previous length-and-elements parser is used
      unchanged: the zero-count case cannot swallow a nonempty vector. *)
  Lemma parse_vec_positive_length
      (p : Parser Toks Byte.byte option A n) s :
    runParser (@parse_vec_length Toks _ option _ _ _ _ _ _ n)
      bound input = Some s ->
    Success.value s <> 0%N ->
    runParser (parse_vec p) bound input =
    runParser
      (Combinators.bind parse_vec_length (fun k => parse_vec_aux p k))
      bound input.
  Proof.
    intros R V.
    unfold parse_vec.
    rewrite run_alt_option, run_guardM_option, R.
    unfold Success.guardM.
    destruct (N.eqb (Success.value s) 0) eqn:Z; simpl.
    - apply N.eqb_eq in Z. contradiction.
    - reflexivity.
  Qed.
End VectorLengths.

Section CompleteInputs.
  Context {A : Type}.

  (** [run] is the entry point used by [run_parse_module] and hence by the
      extracted interpreter.  In its option instance, a result is accepted
      exactly when the underlying parser succeeds and consumes all input. *)
  Lemma run_option_correct
      (p : forall n, Parser (SizedList Byte.byte) Byte.byte option A n)
      bs a :
    @run option _ _ _ _ Byte.byte tokBytes A bs p = Some a <->
    exists s,
      runParser (p (List.length bs)) (Nat.le_refl _) (mkSizedList bs) = Some s /\
      Success.value s = a /\ Success.size s = 0.
  Proof.
    unfold run, fromText, tokenize; simpl.
    destruct (runParser (p (List.length bs)) (Nat.le_refl _)
      (mkSizedList bs)) as [[v k Hk rest]|] eqn:R; simpl.
    - destruct k; simpl.
      + split.
        * intro E; inversion E; subst.
          eexists; repeat split; reflexivity.
        * intros [s [E [V S]]]; inversion E; subst.
          reflexivity.
      + split; [discriminate |].
        intros [s [E [V S]]]; inversion E; subst; discriminate.
    - split; [discriminate | intros [s [E _]]; discriminate].
  Qed.

  Lemma run_option_has_no_leftovers
      (p : forall n, Parser (SizedList Byte.byte) Byte.byte option A n)
      bs a :
    @run option _ _ _ _ Byte.byte tokBytes A bs p = Some a ->
    exists s,
      runParser (p (List.length bs)) (Nat.le_refl _) (mkSizedList bs) = Some s /\
      Success.value s = a /\
      @Sized.value _ _ _ (Success.leftovers s) = nil.
  Proof.
    rewrite run_option_correct.
    intros [s [R [V S]]]. exists s. split; [exact R |].
    split; [exact V |].
    pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as L.
    rewrite S in L.
    destruct (@Sized.value _ _ _ (Success.leftovers s));
      [reflexivity | discriminate].
  Qed.

  Lemma run_option_observe
      (p : forall n, Parser (SizedList Byte.byte) Byte.byte option A n)
      bs a :
    @run option _ _ _ _ Byte.byte tokBytes A bs p = Some a <->
    observe_leb
      (runParser (p (List.length bs)) (Nat.le_refl _) (mkSizedList bs)) =
    Some (a, nil).
  Proof.
    rewrite run_option_correct, observe_leb_success.
    split.
    - intros [s [R [V S]]]. exists s. split; [exact R |].
      split; [exact V |].
      pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as L.
      rewrite S in L.
      destruct (@Sized.value _ _ _ (Success.leftovers s));
        [reflexivity | discriminate].
    - intros [s [R [V S]]]. exists s. split; [exact R |].
      split; [exact V |].
      pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as L.
      rewrite S in L. simpl in L. symmetry. exact L.
  Qed.
End CompleteInputs.

Theorem run_function_type_roundtrip bs ft :
  @run option _ _ _ _ byte tokBytes function_type bs
    (fun _ => parse_function_type) = Some ft ->
  @run option _ _ _ _ byte tokBytes function_type (binary_of_functype ft)
    (fun _ => parse_function_type) = Some ft.
Proof.
  rewrite !run_option_observe.
  destruct ft as [args results]. intro R.
  apply parse_function_type_image in R.
  destruct R as [Args [Results [ArgsLength ResultsLength]]].
  pose proof (parse_function_type_encode args results nil
    (List.length (binary_of_functype (Tf args results) ++ nil))
    (Nat.le_refl _) Args Results ArgsLength ResultsLength) as E.
  now rewrite List.app_nil_r in E.
Qed.

Theorem run_typesec_roundtrip bs types :
  @run option _ _ _ _ byte tokBytes (list function_type) bs
    (fun _ => parse_typesec) = Some types ->
  @run option _ _ _ _ byte tokBytes (list function_type) (binary_of_typesec types)
    (fun _ => parse_typesec) = Some types.
Proof.
  rewrite !run_option_observe. intro R.
  apply parse_typesec_image in R. destruct R as [Valid Width].
  pose proof (parse_typesec_encode types nil
    (List.length (binary_of_typesec types ++ nil)) (Nat.le_refl _)
    Valid Width) as E.
  now rewrite List.app_nil_r in E.
Qed.

Theorem run_limits_roundtrip bs lim :
  @run option _ _ _ _ byte tokBytes limits bs
    (fun _ => parse_limits) = Some lim ->
  @run option _ _ _ _ byte tokBytes limits (binary_of_limits lim)
    (fun _ => parse_limits) = Some lim.
Proof.
  rewrite !run_option_observe. intro R. apply parse_limits_image in R.
  pose proof (parse_limits_encode lim nil
    (List.length (binary_of_limits lim ++ nil)) (Nat.le_refl _) R) as E.
  now rewrite List.app_nil_r in E.
Qed.

Theorem run_table_type_roundtrip bs ty :
  @run option _ _ _ _ byte tokBytes table_type bs
    (fun _ => parse_table_type) = Some ty ->
  @run option _ _ _ _ byte tokBytes table_type (binary_of_table_type ty)
    (fun _ => parse_table_type) = Some ty.
Proof.
  rewrite !run_option_observe. intro R. apply parse_table_type_image in R.
  pose proof (parse_table_type_encode ty nil
    (List.length (binary_of_table_type ty ++ nil)) (Nat.le_refl _) R) as E.
  now rewrite List.app_nil_r in E.
Qed.

Theorem run_global_type_roundtrip bs ty :
  @run option _ _ _ _ byte tokBytes global_type bs
    (fun _ => parse_global_type) = Some ty ->
  @run option _ _ _ _ byte tokBytes global_type (binary_of_global_type ty)
    (fun _ => parse_global_type) = Some ty.
Proof.
  rewrite !run_option_observe. intro R. apply parse_global_type_image in R.
  pose proof (parse_global_type_encode ty nil
    (List.length (binary_of_global_type ty ++ nil)) (Nat.le_refl _) R) as E.
  now rewrite List.app_nil_r in E.
Qed.

Theorem run_name_roundtrip bs text :
  @run option _ _ _ _ byte tokBytes name bs
    (fun _ => parse_name) = Some text ->
  @run option _ _ _ _ byte tokBytes name (binary_of_name text)
    (fun _ => parse_name) = Some text.
Proof.
  rewrite !run_option_observe. intro R. apply parse_name_image in R.
  pose proof (parse_name_encode text nil
    (List.length (binary_of_name text ++ nil)) (Nat.le_refl _) R) as E.
  now rewrite List.app_nil_r in E.
Qed.

Lemma run_typeidx_guards bs x :
  @run option _ _ _ _ Byte.byte tokBytes N bs (fun _ => parse_typeidx) = Some x ->
  (x <= 4294967295)%N /\ (N.of_nat (List.length bs) <= 5)%N.
Proof.
  rewrite run_option_correct.
  intros [s [R [V S]]].
  unfold parse_typeidx in R.
  apply parse_u32_as_N_guards in R.
  rewrite V, S, Nat.sub_0_r in R. exact R.
Qed.

Lemma run_heap_typeidx_guards bs x :
  run_parse_heap_typeidx bs = Some x ->
  (x <= 4294967295)%N /\ (N.of_nat (List.length bs) <= 5)%N.
Proof.
  unfold run_parse_heap_typeidx. rewrite run_option_correct.
  intros [s [R [V S]]].
  apply parse_heap_typeidx_guards in R.
  rewrite V, S, Nat.sub_0_r in R. exact R.
Qed.

Lemma run_encode_typeidx x :
  (x <= 4294967295)%N ->
  @run option _ _ _ _ Byte.byte tokBytes typeidx (binary_of_typeidx x)
    (fun _ => parse_typeidx) = Some x.
Proof.
  intro Range. apply run_option_observe.
  unfold binary_of_typeidx, binary_of_idx, binary_of_u32, binary_of_N,
    parse_typeidx.
  pose proof (parse_u32_encode x nil
    (List.length (leb128.encode_unsigned x ++ nil)) (Nat.le_refl _) Range) as R.
  now rewrite List.app_nil_r in R.
Qed.

Theorem run_typeidx_roundtrip bs x :
  @run option _ _ _ _ Byte.byte tokBytes typeidx bs
    (fun _ => parse_typeidx) = Some x ->
  @run option _ _ _ _ Byte.byte tokBytes typeidx (binary_of_typeidx x)
    (fun _ => parse_typeidx) = Some x.
Proof.
  intro R. apply run_typeidx_guards in R.
  apply run_encode_typeidx. exact (proj1 R).
Qed.

Lemma run_encode_heap_typeidx x :
  (x <= 4294967295)%N ->
  run_parse_heap_typeidx (leb128.encode_signed (Z.of_N x)) = Some x.
Proof.
  intro Range. unfold run_parse_heap_typeidx. apply run_option_observe.
  pose proof (parse_heap_typeidx_encode x nil
    (List.length (leb128.encode_signed (Z.of_N x) ++ nil))
    (Nat.le_refl _) Range) as R.
  now rewrite List.app_nil_r in R.
Qed.

Theorem run_heap_typeidx_roundtrip bs x :
  run_parse_heap_typeidx bs = Some x ->
  run_parse_heap_typeidx (leb128.encode_signed (Z.of_N x)) = Some x.
Proof.
  intro R. apply run_heap_typeidx_guards in R.
  apply run_encode_heap_typeidx. exact (proj1 R).
Qed.

Theorem run_i32_roundtrip x :
  @run option _ _ _ _ Byte.byte tokBytes _ (binary_of_i32 x)
    (fun _ => parse_s32) = Some x.
Proof.
  apply run_option_observe. unfold binary_of_i32.
  assert (Range :
    (-2147483648 <= Wasm_int.Int32.signed x <= 2147483647)%Z)
    by apply Wasm_int.Int32.signed_range.
  pose proof (parse_s32_encode (Wasm_int.Int32.signed x) nil
    (List.length (leb128.encode_signed (Wasm_int.Int32.signed x) ++ nil))
    (Nat.le_refl _) Range) as R.
  rewrite List.app_nil_r, Wasm_int.Int32.repr_signed in R. exact R.
Qed.

Theorem run_i64_roundtrip x :
  @run option _ _ _ _ Byte.byte tokBytes _ (binary_of_i64 x)
    (fun _ => parse_s64) = Some x.
Proof.
  apply run_option_observe. unfold binary_of_i64.
  assert (Range :
    (-9223372036854775808 <= Wasm_int.Int64.signed x <= 9223372036854775807)%Z)
    by apply Wasm_int.Int64.signed_range.
  pose proof (parse_s64_encode (Wasm_int.Int64.signed x) nil
    (List.length (leb128.encode_signed (Wasm_int.Int64.signed x) ++ nil))
    (Nat.le_refl _) Range) as R.
  rewrite List.app_nil_r, Wasm_int.Int64.repr_signed in R. exact R.
Qed.

Lemma run_vec_empty_count {A : Type}
    (p : forall n, Parser (SizedList Byte.byte) Byte.byte option A n) bs :
  @run option _ _ _ _ Byte.byte tokBytes N bs
    (fun _ => parse_vec_length) = Some 0%N ->
  @run option _ _ _ _ Byte.byte tokBytes (list A) bs
    (fun n => parse_vec (p n)) = Some nil.
Proof.
  rewrite run_option_correct.
  intros [s [R [V S]]].
  apply run_option_correct.
  exists (Success.map (fun _ => @nil A) s).
  split.
  - now apply parse_vec_zero_length.
  - split; [reflexivity | exact S].
Qed.

Lemma signed_nonnegative_terminal_head z b tail v :
  signed_encoding z (b :: tail) ->
  (0 <= z)%Z ->
  signed_terminal b = Some v ->
  (v < 0)%Z -> False.
Proof.
  intros Encoding Nonnegative Terminal Negative.
  inversion Encoding as [b' v' End | b' lo hi tail' End Cont Enc]; subst.
  - rewrite Terminal in End. inversion End. lia.
  - rewrite Terminal in End. discriminate.
Qed.

Lemma parse_value_type_signed_index_fails x rest n
    (bound : List.length (leb128.encode_signed (Z.of_N x) ++ rest) <= n) :
  observe_leb
    (runParser
      (@parse_value_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_signed (Z.of_N x) ++ rest))) = None.
Proof.
  pose proof (encode_signed_encoding (Z.of_N x)) as Encoding.
  destruct (leb128.encode_signed (Z.of_N x)) as [|b bytes];
    [inversion Encoding |].
  destruct b; try reflexivity;
    exfalso;
    match type of Encoding with
    | signed_encoding _ (?head :: _) =>
        let terminal := eval vm_compute in (signed_terminal head) in
        lazymatch terminal with
        | Some ?negative_value =>
            eapply signed_nonnegative_terminal_head with (v := negative_value);
              [exact Encoding | apply N2Z.is_nonneg | reflexivity |
               vm_compute; reflexivity]
        end
    end.
Qed.

Lemma parse_empty_block_signed_index_fails x rest n
    (bound : List.length (leb128.encode_signed (Z.of_N x) ++ rest) <= n) :
  observe_leb
    (runParser
      ((exact_byte x40 $> BT_valtype None) :
        Parser (SizedList byte) byte option block_type n)
      bound (mkSizedList (leb128.encode_signed (Z.of_N x) ++ rest))) = None.
Proof.
  pose proof (encode_signed_encoding (Z.of_N x)) as Encoding.
  destruct (leb128.encode_signed (Z.of_N x)) as [|b bytes];
    [inversion Encoding |].
  destruct b; try reflexivity.
  exfalso. eapply signed_nonnegative_terminal_head with (v := (-64)%Z).
  - exact Encoding.
  - apply N2Z.is_nonneg.
  - reflexivity.
  - lia.
Qed.

Definition block_type_representable (bt : block_type) : Prop :=
  match bt with
  | BT_id x => (x <= 4294967295)%N
  | BT_valtype None => True
  | BT_valtype (Some ty) => ty <> T_bot
  end.

Lemma parse_block_type_encode bt rest n
    (bound : List.length (binary_of_block_type bt ++ rest) <= n) :
  block_type_representable bt ->
  observe_leb
    (runParser
      (@parse_block_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_block_type bt ++ rest))) =
  Some (bt, rest).
Proof.
  destruct bt as [x | [ty|]].
  - intro Range. unfold binary_of_block_type in bound |- *.
    unfold parse_block_type. rewrite !observe_alt_option.
    rewrite parse_empty_block_signed_index_fails, observe_map_option,
      parse_value_type_signed_index_fails.
    cbn [option_map]. rewrite observe_map_option, parse_heap_typeidx_encode
      by exact Range. reflexivity.
  - intro Valid.
    destruct ty as [num|vec|ref|];
      [destruct num | destruct vec | destruct ref | contradiction];
      reflexivity.
  - intros _. reflexivity.
Qed.

Lemma parse_block_type_image n bs (bound : List.length bs <= n) bt rest :
  observe_leb
    (runParser
      (@parse_block_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (bt, rest) ->
  block_type_representable bt.
Proof.
  unfold parse_block_type. intro R.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into R
  end.
  - apply observe_map_inv in R. destruct R as [tag [_ E]].
    subst bt. exact I.
  - apply observe_map_inv in R. destruct R as [ty [R E]]. subst bt.
    now apply parse_value_type_image in R.
  - apply observe_map_inv in R. destruct R as [x [R E]]. subst bt.
    apply observe_leb_success in R. destruct R as [s [R [V _]]].
    apply parse_heap_typeidx_guards in R.
    rewrite V in R. exact (proj1 R).
Qed.

Lemma parse_heap_typeidx_print_size n bs (bound : List.length bs <= n) x rest :
  observe_leb
    (runParser
      (@parse_heap_typeidx (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (x, rest) ->
  List.length (leb128.encode_signed (Z.of_N x)) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_heap_typeidx.
  rewrite observe_guardM_option, parse_s33_observe.
  destruct (read_signed bs) as [[z suffix]|] eqn:Read; [|discriminate].
  destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
    [|discriminate].
  destruct (andb (Z.leb (-4294967296) z) (Z.leb z 4294967295));
    [|discriminate].
  destruct (Z.leb 0 z) eqn:Nonnegative; [|discriminate].
  intro E. inversion E; subst x suffix.
  apply Z.leb_le in Nonnegative. rewrite Z2N.id by exact Nonnegative.
  now apply read_signed_print_size.
Qed.

Lemma parse_block_type_print_size n bs (bound : List.length bs <= n) bt rest :
  observe_leb
    (runParser
      (@parse_block_type (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (bt, rest) ->
  List.length (binary_of_block_type bt) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_block_type. intro R.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into R
  end.
  - apply observe_map_inv in R. destruct R as [tag [Tag E]]. subst bt.
    apply observe_consumes in Tag. cbn [binary_of_block_type List.length]. lia.
  - apply observe_map_inv in R. destruct R as [ty [Ty E]]. subst bt.
    apply observe_consumes in Ty. cbn [binary_of_block_type List.length]. lia.
  - apply observe_map_inv in R. destruct R as [x [Idx E]]. subst bt.
    now apply parse_heap_typeidx_print_size in Idx.
Qed.

Definition language_fuel fuel n (below : n < fuel) :
    @Language (SizedList byte) option n :=
  call
    (@FixBox (@Language (SizedList byte) option)
      (@language_step (SizedList byte) _ option _ _ _ _ _ _) fuel) below.

Definition language_rec fuel n (below : n < S fuel) :
    Box (@Language (SizedList byte) option) n :=
  {| call := fun p plt =>
      call
        (@FixBox (@Language (SizedList byte) option)
          (@language_step (SizedList byte) _ option _ _ _ _ _ _) fuel)
        (Nat.le_trans (S p) n fuel plt (le_S_n n fuel below)) |}.

Lemma language_fuel_step fuel n (below : n < S fuel) :
  language_fuel (S fuel) n below =
  language_step n (language_rec fuel n below).
Proof. reflexivity. Qed.

Lemma language_step_be_not_end n rec rest
    (bound : List.length (x0b :: rest) <= n) :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList (x0b :: rest))) = None.
Proof. reflexivity. Qed.

Lemma language_step_be_not_else n rec rest
    (bound : List.length (x05 :: rest) <= n) :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList (x05 :: rest))) = None.
Proof. reflexivity. Qed.

Lemma language_step_be_excludes_end n rec bs (bound : List.length bs <= n)
    be rest :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some (be, rest) ->
  observe_leb
    (runParser
      ((exact_byte x0b $> nil) :
        Parser (SizedList byte) byte option (list basic_instruction) n)
      bound (mkSizedList bs)) = None.
Proof.
  destruct bs as [|b bs]; [discriminate |].
  destruct b; intro R; try reflexivity.
  rewrite language_step_be_not_end in R. discriminate.
Qed.

Lemma language_step_be_excludes_delimiters n rec bs
    (bound : List.length bs <= n) be rest :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some (be, rest) ->
  observe_leb (runParser (exact_byte x0b) bound (mkSizedList bs)) = None /\
  observe_leb (runParser (exact_byte x05) bound (mkSizedList bs)) = None.
Proof.
  destruct bs as [|b bs]; [discriminate |].
  intro Parsed. split; destruct b; try reflexivity;
    first [rewrite language_step_be_not_end in Parsed |
      rewrite language_step_be_not_else in Parsed]; discriminate.
Qed.

Lemma language_step_end_cons n rec bs (bound : List.length bs <= n)
    be tail bes rest :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some (be, tail) ->
  (forall below : List.length tail < n,
    observe_leb
      (runParser
        (call (Induction.map _bes_end_with_x0b n rec) below)
        (Nat.le_refl _) (mkSizedList tail)) = Some (bes, rest)) ->
  observe_leb
    (runParser
      (_bes_end_with_x0b n
        (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some (be :: bes, rest).
Proof.
  intros Head Tail.
  change (observe_leb
    (runParser
      ((exact_byte x0b $> nil) <|>
        ((cons <$> _be n (language_step n rec)) <*>
          Induction.map _bes_end_with_x0b n rec))
      bound (mkSizedList bs)) = Some (be :: bes, rest)).
  rewrite observe_alt_option,
    (language_step_be_excludes_end _ _ _ _ _ _ Head).
  eapply observe_app_box_success with
    (f := cons be) (a := bes) (tail := tail); [|exact Tail].
  rewrite observe_map_option, Head. reflexivity.
Qed.

Definition instruction_prefix_codec (be : basic_instruction) : Prop :=
  forall fuel n (below : n < fuel) rest
    (bound : List.length (binary_of_be be ++ rest) <= n),
  observe_leb
    (runParser (_be n (language_fuel fuel n below))
      bound (mkSizedList (binary_of_be be ++ rest))) = Some (be, rest).

Lemma binary_of_expr_cons be bes :
  binary_of_expr (be :: bes) = binary_of_be be ++ binary_of_expr bes.
Proof.
  unfold binary_of_expr. cbn [List.map List.concat].
  now rewrite List.app_assoc.
Qed.

Lemma expression_prefix_codec bes :
  List.Forall instruction_prefix_codec bes ->
  forall fuel n (below : n < fuel) rest
    (bound : List.length (binary_of_expr bes ++ rest) <= n),
  observe_leb
    (runParser (_bes_end_with_x0b n (language_fuel fuel n below))
      bound (mkSizedList (binary_of_expr bes ++ rest))) = Some (bes, rest).
Proof.
  intro Instructions. intro fuel. revert bes Instructions.
  induction fuel as [|fuel IH]; intros bes Instructions n below rest bound;
    [lia |].
  destruct bes as [|be bes].
  - reflexivity.
  - inversion Instructions as [|? ? Head Tail]; subst.
    revert bound. rewrite binary_of_expr_cons, <- List.app_assoc. intro bound.
    change (observe_leb
      (runParser (_bes_end_with_x0b n
        (language_fuel (S fuel) n below)) bound
        (mkSizedList (binary_of_be be ++ binary_of_expr bes ++ rest))) =
      Some (be :: bes, rest)).
    rewrite language_fuel_step.
    eapply language_step_end_cons with
      (tail := binary_of_expr bes ++ rest).
    + rewrite <- language_fuel_step. apply Head.
    + intro child_below.
      cbn [Induction.map call language_rec].
      apply IH. exact Tail.
Qed.

Lemma parse_expr_encode bes rest n
    (bound : List.length (binary_of_expr bes ++ rest) <= n) :
  List.Forall instruction_prefix_codec bes ->
  observe_leb
    (runParser
      (@parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_expr bes ++ rest))) = Some (bes, rest).
Proof.
  intro Codecs.
  change (observe_leb
    (runParser (_bes_end_with_x0b n (language_fuel (S n) n (le_n _)))
      bound (mkSizedList (binary_of_expr bes ++ rest))) = Some (bes, rest)).
  now apply expression_prefix_codec.
Qed.

Definition binary_of_if_body (yes no : list basic_instruction) : list byte :=
  List.concat (List.map binary_of_be yes) ++
  match no with
  | nil => x0b :: nil
  | _ => x05 :: binary_of_expr no
  end.

Lemma binary_of_if_body_cons be yes no :
  binary_of_if_body (be :: yes) no =
  binary_of_be be ++ binary_of_if_body yes no.
Proof.
  unfold binary_of_if_body. cbn [List.map List.concat].
  now rewrite List.app_assoc.
Qed.

Lemma language_step_if_cont_cons n rec bs (bound : List.length bs <= n)
    be tail yes no rest :
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some (be, tail) ->
  (forall below : List.length tail < n,
    observe_leb
      (runParser
        (call (Induction.map _bes_end_with_x0b_or_x05_ctd n rec) below)
        (Nat.le_refl _) (mkSizedList tail)) = Some ((yes, no), rest)) ->
  observe_leb
    (runParser
      (_bes_end_with_x0b_or_x05_ctd n
        (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList bs)) = Some ((be :: yes, no), rest).
Proof.
  intros Head Tail.
  destruct (language_step_be_excludes_delimiters _ _ _ _ _ _ Head)
    as [NotEnd NotElse].
  change (observe_leb
    (runParser
      (((nil, nil) <$ exact_byte x0b) <|>
        (((fun x => (nil, x)) <$ exact_byte x05) <*>
          _bes_end_with_x0b n (language_step n rec)) <|>
        (((fun x '(y, z) => (x :: y, z)) <$>
          _be n (language_step n rec)) <*>
          Induction.map _bes_end_with_x0b_or_x05_ctd n rec))
      bound (mkSizedList bs)) = Some ((be :: yes, no), rest)).
  assert (First :
    observe_leb
      (runParser
        (((nil, nil) <$ exact_byte x0b) :
          Parser (SizedList byte) byte option
            (list basic_instruction * list basic_instruction) n)
        bound (mkSizedList bs)) = None).
  { unfold Combinators.cmap. rewrite observe_map_option, NotEnd. reflexivity. }
  assert (Second :
    observe_leb
      (runParser
        ((((fun x => (nil, x)) <$ exact_byte x05) <*>
          _bes_end_with_x0b n (language_step n rec)) :
          Parser (SizedList byte) byte option
            (list basic_instruction * list basic_instruction) n)
        bound (mkSizedList bs)) = None).
  { apply observe_app_none_left.
    unfold Combinators.cmap.
    rewrite observe_map_option, NotElse. reflexivity. }
  rewrite !observe_alt_option, First, Second.
  eapply observe_app_box_success with
    (f := fun '(y, z) => (be :: y, z)) (a := (yes, no)) (tail := tail);
    [|exact Tail].
  rewrite observe_map_option, Head. reflexivity.
Qed.

Lemma language_step_if_else_encode n rec no rest
    (bound : List.length (x05 :: binary_of_expr no ++ rest) <= n) :
  (forall tb : List.length (binary_of_expr no ++ rest) <= n,
    observe_leb
      (runParser
        (_bes_end_with_x0b n
          (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
        tb (mkSizedList (binary_of_expr no ++ rest))) = Some (no, rest)) ->
  observe_leb
    (runParser
      (_bes_end_with_x0b_or_x05_ctd n (language_step n rec))
      bound (mkSizedList (x05 :: binary_of_expr no ++ rest))) =
    Some ((nil, no), rest).
Proof.
  intro Body.
  assert (Else :
    observe_leb
      (runParser
        ((((fun x => (nil, x)) <$ exact_byte x05) <*>
          _bes_end_with_x0b n (language_step n rec)) :
          Parser (SizedList byte) byte option
            (list basic_instruction * list basic_instruction) n)
        bound (mkSizedList (x05 :: binary_of_expr no ++ rest))) =
    Some ((nil, no), rest)).
  { eapply observe_app_success with
      (f := fun x => (nil, x)) (a := no)
      (tail := binary_of_expr no ++ rest).
    - reflexivity.
    - exact Body. }
  change (observe_leb
    (runParser
      (((nil, nil) <$ exact_byte x0b) <|>
        (((fun x => (nil, x)) <$ exact_byte x05) <*>
          _bes_end_with_x0b n (language_step n rec)) <|>
        (((fun x '(y, z) => (x :: y, z)) <$>
          _be n (language_step n rec)) <*>
          Induction.map _bes_end_with_x0b_or_x05_ctd n rec))
      bound (mkSizedList (x05 :: binary_of_expr no ++ rest))) =
    Some ((nil, no), rest)).
  rewrite !observe_alt_option, Else. reflexivity.
Qed.

Lemma if_body_prefix_codec yes no :
  List.Forall instruction_prefix_codec yes ->
  List.Forall instruction_prefix_codec no ->
  forall fuel n (below : n < fuel) rest
    (bound : List.length (binary_of_if_body yes no ++ rest) <= n),
  observe_leb
    (runParser (_bes_end_with_x0b_or_x05_ctd n (language_fuel fuel n below))
      bound (mkSizedList (binary_of_if_body yes no ++ rest))) =
    Some ((yes, no), rest).
Proof.
  intros Yes No fuel. revert yes Yes.
  induction fuel as [|fuel IH]; intros yes Yes n below rest bound; [lia |].
  destruct yes as [|be yes].
  - destruct no as [|other no]; [reflexivity |].
    change (observe_leb
      (runParser (_bes_end_with_x0b_or_x05_ctd n
        (language_fuel (S fuel) n below)) bound
        (mkSizedList (x05 :: binary_of_expr (other :: no) ++ rest))) =
      Some ((nil, other :: no), rest)).
    rewrite language_fuel_step. apply language_step_if_else_encode.
    intro tb. rewrite <- language_fuel_step.
    now apply expression_prefix_codec.
  - inversion Yes as [|? ? Head Tail]; subst.
    revert bound. rewrite binary_of_if_body_cons, <- List.app_assoc.
    intro bound. rewrite language_fuel_step.
    eapply language_step_if_cont_cons with
      (tail := binary_of_if_body yes no ++ rest).
    + rewrite <- language_fuel_step. apply Head.
    + intro child_below. cbn [Induction.map call language_rec].
      now apply IH.
Qed.

Lemma language_step_block_encode n rec bt bes rest
    (bound : List.length
      (x02 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest) <= n) :
  block_type_representable bt ->
  (forall below : List.length (binary_of_expr bes ++ rest) < n,
    observe_leb
      (runParser (call (Induction.map _bes_end_with_x0b n rec) below)
        (Nat.le_refl _) (mkSizedList (binary_of_expr bes ++ rest))) =
      Some (bes, rest)) ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound
      (mkSizedList
        (x02 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest))) =
    Some (BI_block bt bes, rest).
Proof.
  intros Bt Body.
  assert (Block :
    observe_leb
      (runParser
        ((exact_byte x02 &>
          ((BI_block <$> parse_block_type) <*>
            Induction.map _bes_end_with_x0b n rec)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound
        (mkSizedList
          (x02 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest))) =
    Some (BI_block bt bes, rest)).
  { unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x02) (b := BI_block bt bes)
      (tail := binary_of_block_type bt ++ binary_of_expr bes ++ rest).
    - reflexivity.
    - intro tb.
      eapply observe_app_box_success with
        (f := BI_block bt) (a := bes) (tail := binary_of_expr bes ++ rest).
      + rewrite observe_map_option, parse_block_type_encode by exact Bt.
        reflexivity.
      + exact Body. }
  cbn [language_step _be].
  rewrite !observe_alt_option, Block. reflexivity.
Qed.

Lemma instruction_prefix_codec_block bt bes :
  block_type_representable bt ->
  List.Forall instruction_prefix_codec bes ->
  instruction_prefix_codec (BI_block bt bes).
Proof.
  intros Bt Body fuel n below rest bound.
  destruct fuel as [|fuel]; [lia |].
  change
    (List.length ((x02 :: binary_of_block_type bt ++ binary_of_expr bes) ++ rest)
      <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList
        ((x02 :: binary_of_block_type bt ++ binary_of_expr bes) ++ rest))) =
    Some (BI_block bt bes, rest)).
  revert bound. cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step. apply language_step_block_encode; [exact Bt |].
  intro child_below. cbn [Induction.map call language_rec].
  now apply expression_prefix_codec.
Qed.

Lemma language_step_loop_encode n rec bt bes rest
    (bound : List.length
      (x03 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest) <= n) :
  block_type_representable bt ->
  (forall below : List.length (binary_of_expr bes ++ rest) < n,
    observe_leb
      (runParser (call (Induction.map _bes_end_with_x0b n rec) below)
        (Nat.le_refl _) (mkSizedList (binary_of_expr bes ++ rest))) =
      Some (bes, rest)) ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound
      (mkSizedList
        (x03 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest))) =
    Some (BI_loop bt bes, rest).
Proof.
  intros Bt Body.
  assert (Loop :
    observe_leb
      (runParser
        ((exact_byte x03 &>
          ((BI_loop <$> parse_block_type) <*>
            Induction.map _bes_end_with_x0b n rec)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound
        (mkSizedList
          (x03 :: binary_of_block_type bt ++ binary_of_expr bes ++ rest))) =
    Some (BI_loop bt bes, rest)).
  { unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x03) (b := BI_loop bt bes)
      (tail := binary_of_block_type bt ++ binary_of_expr bes ++ rest).
    - reflexivity.
    - intro tb.
      eapply observe_app_box_success with
        (f := BI_loop bt) (a := bes) (tail := binary_of_expr bes ++ rest).
      + rewrite observe_map_option, parse_block_type_encode by exact Bt.
        reflexivity.
      + exact Body. }
  cbn [language_step _be].
  rewrite !observe_alt_option, Loop. reflexivity.
Qed.

Lemma instruction_prefix_codec_loop bt bes :
  block_type_representable bt ->
  List.Forall instruction_prefix_codec bes ->
  instruction_prefix_codec (BI_loop bt bes).
Proof.
  intros Bt Body fuel n below rest bound.
  destruct fuel as [|fuel]; [lia |].
  change
    (List.length ((x03 :: binary_of_block_type bt ++ binary_of_expr bes) ++ rest)
      <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList
        ((x03 :: binary_of_block_type bt ++ binary_of_expr bes) ++ rest))) =
    Some (BI_loop bt bes, rest)).
  revert bound. cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step. apply language_step_loop_encode; [exact Bt |].
  intro child_below. cbn [Induction.map call language_rec].
  now apply expression_prefix_codec.
Qed.

Lemma language_step_if_encode n rec bt yes no rest
    (bound : List.length
      (x04 :: binary_of_block_type bt ++ binary_of_if_body yes no ++ rest) <= n) :
  block_type_representable bt ->
  (forall below : List.length (binary_of_if_body yes no ++ rest) < n,
    observe_leb
      (runParser
        (call (Induction.map _bes_end_with_x0b_or_x05_ctd n rec) below)
        (Nat.le_refl _) (mkSizedList (binary_of_if_body yes no ++ rest))) =
      Some ((yes, no), rest)) ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound
      (mkSizedList
        (x04 :: binary_of_block_type bt ++ binary_of_if_body yes no ++ rest))) =
    Some (BI_if bt yes no, rest).
Proof.
  intros Bt Body.
  assert (If :
    observe_leb
      (runParser
        (((fun '(x, (y, z)) => BI_if x y z) <$>
          (exact_byte x04 &>
            (((fun x y => (x, y)) <$> parse_block_type) <*>
              Induction.map _bes_end_with_x0b_or_x05_ctd n rec))) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound
        (mkSizedList
          (x04 :: binary_of_block_type bt ++ binary_of_if_body yes no ++ rest))) =
    Some (BI_if bt yes no, rest)).
  { rewrite observe_map_option.
    assert (Parsed :
      observe_leb
        (runParser
          ((exact_byte x04 &>
            (((fun x y => (x, y)) <$> parse_block_type) <*>
              Induction.map _bes_end_with_x0b_or_x05_ctd n rec)) :
            Parser (SizedList byte) byte option
              (block_type * (list basic_instruction * list basic_instruction)) n)
          bound
          (mkSizedList
            (x04 :: binary_of_block_type bt ++ binary_of_if_body yes no ++ rest))) =
      Some ((bt, (yes, no)), rest)).
    { unfold Combinators.rand, Combinators.and.
      eapply observe_map_andbind_success with
        (a := x04) (b := (bt, (yes, no)))
        (tail := binary_of_block_type bt ++ binary_of_if_body yes no ++ rest).
      - reflexivity.
      - intro tb.
        eapply observe_app_box_success with
          (f := fun pair => (bt, pair)) (a := (yes, no))
          (tail := binary_of_if_body yes no ++ rest).
        + rewrite observe_map_option, parse_block_type_encode by exact Bt.
          reflexivity.
        + exact Body. }
    rewrite Parsed. reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, If. reflexivity.
Qed.

Lemma binary_of_be_if bt yes no :
  binary_of_be (BI_if bt yes no) =
    x04 :: binary_of_block_type bt ++ binary_of_if_body yes no.
Proof. destruct no; reflexivity. Qed.

Lemma instruction_prefix_codec_if bt yes no :
  block_type_representable bt ->
  List.Forall instruction_prefix_codec yes ->
  List.Forall instruction_prefix_codec no ->
  instruction_prefix_codec (BI_if bt yes no).
Proof.
  intros Bt Yes No fuel n below rest bound.
  destruct fuel as [|fuel]; [lia |].
  revert bound. rewrite binary_of_be_if.
  cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step. apply language_step_if_encode; [exact Bt |].
  intro child_below. cbn [Induction.map call language_rec].
  now apply if_body_prefix_codec.
Qed.

Lemma instruction_prefix_codec_unreachable :
  instruction_prefix_codec BI_unreachable.
Proof.
  intros [|fuel] n below rest bound; [lia |]. reflexivity.
Qed.

Lemma instruction_prefix_codec_nop :
  instruction_prefix_codec BI_nop.
Proof.
  intros [|fuel] n below rest bound; [lia |]. reflexivity.
Qed.

Definition primitive_instruction_parsers n :
    list (Parser (SizedList byte) byte option basic_instruction n) :=
  parse_unreachable :: parse_nop :: parse_br :: parse_br_if ::
  parse_br_table :: parse_return :: parse_call :: parse_call_indirect ::
  parse_return_call :: parse_return_call_indirect ::
  parse_reference_instruction :: parse_parametric_instruction ::
  parse_variable_instruction :: parse_table_instruction ::
  parse_memory_instruction :: parse_numeric_instruction :: nil.

Definition instruction_image_property (p : forall n,
    Parser (SizedList byte) byte option basic_instruction n) : Prop :=
  forall n bs (bound : List.length bs <= n) be rest,
    observe_leb (runParser (p n) bound (mkSizedList bs)) = Some (be, rest) ->
    instruction_prefix_codec be /\
    List.length (binary_of_be be) <= List.length bs - List.length rest.

Lemma single_byte_instruction_prefix_codec opcode be :
  run_parse_be (opcode :: nil) = Some be ->
  instruction_prefix_codec be.
Proof.
  destruct opcode; intro Parsed; vm_compute in Parsed; try discriminate;
    inversion Parsed; subst.
  all: (intros [|fuel] n below rest bound; [lia | reflexivity]).
Qed.

Lemma single_byte_instruction_encoding opcode be :
  run_parse_be (opcode :: nil) = Some be ->
  binary_of_be be = opcode :: nil.
Proof.
  destruct opcode; intro Parsed; vm_compute in Parsed; try discriminate;
    inversion Parsed; subst; reflexivity.
Qed.

Lemma one_byte_instruction_image opcode value :
  run_parse_be (opcode :: nil) = Some value ->
  instruction_image_property
    (fun n => (exact_byte opcode $> value :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Codec n bs bound be rest Parsed.
  apply observe_map_inv in Parsed.
  destruct Parsed as [tag [Tag E]]. subst be.
  split; [now apply single_byte_instruction_prefix_codec in Codec |].
  apply single_byte_instruction_encoding in Codec.
  rewrite Codec. cbn [List.length].
  apply observe_consumes in Tag. lia.
Qed.

Lemma parse_unreachable_image :
  instruction_image_property
    (fun n => @parse_unreachable (SizedList byte) _ option _ _ _ _ _ _ n).
Proof. apply one_byte_instruction_image. reflexivity. Qed.

Lemma parse_nop_image :
  instruction_image_property
    (fun n => @parse_nop (SizedList byte) _ option _ _ _ _ _ _ n).
Proof. apply one_byte_instruction_image. reflexivity. Qed.

Lemma parse_return_image :
  instruction_image_property
    (fun n => @parse_return (SizedList byte) _ option _ _ _ _ _ _ n).
Proof. apply one_byte_instruction_image. reflexivity. Qed.

Inductive variable_opcode :=
| VLocalGet | VLocalSet | VLocalTee | VGlobalGet | VGlobalSet.

Definition variable_instruction_byte kind : byte :=
  match kind with
  | VLocalGet => x20 | VLocalSet => x21 | VLocalTee => x22
  | VGlobalGet => x23 | VGlobalSet => x24
  end.

Definition variable_instruction kind (x : N) : basic_instruction :=
  match kind with
  | VLocalGet => BI_local_get x | VLocalSet => BI_local_set x
  | VLocalTee => BI_local_tee x | VGlobalGet => BI_global_get x
  | VGlobalSet => BI_global_set x
  end.

Lemma binary_of_variable_instruction kind x :
  binary_of_be (variable_instruction kind x) =
  variable_instruction_byte kind :: leb128.encode_unsigned x.
Proof. destruct kind; reflexivity. Qed.

Lemma parse_variable_instruction_encode kind x rest n
    (bound : List.length
      (variable_instruction_byte kind :: leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_variable_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound
      (mkSizedList
        (variable_instruction_byte kind :: leb128.encode_unsigned x ++ rest))) =
    Some (variable_instruction kind x, rest).
Proof.
  intro Range.
  assert (Selected :
    observe_leb
      (runParser
        ((exact_byte (variable_instruction_byte kind) &>
          (variable_instruction kind <$> parse_u32_as_N)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound
        (mkSizedList
          (variable_instruction_byte kind :: leb128.encode_unsigned x ++ rest))) =
    Some (variable_instruction kind x, rest)).
  { unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := variable_instruction_byte kind) (b := variable_instruction kind x)
      (tail := leb128.encode_unsigned x ++ rest).
    - apply parse_exact_byte_encode.
    - intro tb. rewrite observe_map_option, parse_u32_encode by exact Range.
      reflexivity. }
  destruct kind;
    cbv beta iota delta [variable_instruction variable_instruction_byte]
      in Selected |- *;
    unfold parse_variable_instruction, parse_local_get, parse_local_set,
      parse_local_tee, parse_global_get, parse_global_set,
      parse_localidx, parse_globalidx, extract_localidx, extract_globalidx;
    rewrite !observe_alt_option;
    match goal with
    | |- context [observe_leb ?raw] =>
        lazymatch raw with
        | runParser (Combinators.rand (exact_byte ?opcode) _) _
            (mkSizedList (?first_byte :: _)) =>
            constr_eq opcode first_byte;
            lazymatch type of Selected with
            | _ = ?rhs =>
                assert (Actual : observe_leb raw = rhs) by exact Selected;
                rewrite Actual; reflexivity
            end
        end
    end.
Qed.

Lemma language_step_variable_encode n rec kind x rest
    (bound : List.length
      (variable_instruction_byte kind :: leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound
      (mkSizedList
        (variable_instruction_byte kind :: leb128.encode_unsigned x ++ rest))) =
    Some (variable_instruction kind x, rest).
Proof.
  intro Range.
  pose proof (parse_variable_instruction_encode kind x rest n bound Range) as V.
  cbn [language_step _be]. rewrite !observe_alt_option, V.
  destruct kind; reflexivity.
Qed.

Lemma instruction_prefix_codec_variable kind x :
  (x <= 4294967295)%N ->
  instruction_prefix_codec (variable_instruction kind x).
Proof.
  intros Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_variable_instruction. cbn [List.app].
  intro bound. rewrite language_fuel_step.
  now apply language_step_variable_encode.
Qed.

Lemma parse_variable_instruction_image :
  instruction_image_property
    (fun n => @parse_variable_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed.
  unfold parse_variable_instruction in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into Parsed
  end.
  all: unfold parse_local_get, parse_local_set, parse_local_tee,
    parse_global_get, parse_global_set in Parsed.
  all: apply observe_rand_inv in Parsed.
  all: destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  all: apply observe_map_inv in Parsed.
  all: destruct Parsed as [x [Index E]].
  all: cbn [extract_localidx extract_globalidx] in E; subst be.
  all: cbv beta iota delta [extract_localidx extract_globalidx].
  all: pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
  all: pose proof (parse_u32_print_size _ _ _ _ _ Index) as Size.
  all: apply observe_consumes in Tag, Index.
  all: split.
  - exact (instruction_prefix_codec_variable VLocalGet x Range).
  - change (S (List.length (leb128.encode_unsigned x)) <=
      List.length bs - List.length rest). lia.
  - exact (instruction_prefix_codec_variable VLocalSet x Range).
  - change (S (List.length (leb128.encode_unsigned x)) <=
      List.length bs - List.length rest). lia.
  - exact (instruction_prefix_codec_variable VLocalTee x Range).
  - change (S (List.length (leb128.encode_unsigned x)) <=
      List.length bs - List.length rest). lia.
  - exact (instruction_prefix_codec_variable VGlobalGet x Range).
  - change (S (List.length (leb128.encode_unsigned x)) <=
      List.length bs - List.length rest). lia.
  - exact (instruction_prefix_codec_variable VGlobalSet x Range).
  - change (S (List.length (leb128.encode_unsigned x)) <=
      List.length bs - List.length rest). lia.
Qed.

Lemma parse_tagged_u32_encode opcode (constructor : N -> basic_instruction)
    x rest n
    (bound : List.length (opcode :: leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser
      ((exact_byte opcode &> (constructor <$> parse_u32_as_N)) :
        Parser (SizedList byte) byte option basic_instruction n)
      bound (mkSizedList (opcode :: leb128.encode_unsigned x ++ rest))) =
  Some (constructor x, rest).
Proof.
  intro Range. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with
    (a := opcode) (b := constructor x)
    (tail := leb128.encode_unsigned x ++ rest).
  - apply parse_exact_byte_encode.
  - intro tb. rewrite observe_map_option, parse_u32_encode by exact Range.
    reflexivity.
Qed.

Lemma parse_assert_u32_encode k rest n
    (bound : List.length (leb128.encode_unsigned k ++ rest) <= n) :
  (k <= 4294967295)%N ->
  observe_leb
    (runParser
      (@assert_u32 (SizedList byte) _ option _ _ _ _ _ _ n k)
      bound (mkSizedList (leb128.encode_unsigned k ++ rest))) =
  Some (k, rest).
Proof.
  intro Range. unfold assert_u32.
  rewrite observe_guardM_option, parse_u32_encode by exact Range.
  rewrite N.eqb_refl. reflexivity.
Qed.

Lemma parse_fc_payload_encode {A} n k
    (p : Parser (SizedList byte) byte option A n) a payload rest
    (bound : List.length
      (xfc :: leb128.encode_unsigned k ++ payload ++ rest) <= n) :
  (k <= 4294967295)%N ->
  (forall tb : List.length (payload ++ rest) <= n,
    observe_leb (runParser p tb (mkSizedList (payload ++ rest))) =
      Some (a, rest)) ->
  observe_leb
    (runParser (exact_byte xfc &> assert_u32 k &> p) bound
      (mkSizedList (xfc :: leb128.encode_unsigned k ++ payload ++ rest))) =
    Some (a, rest).
Proof.
  intros Range Payload.
  unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := k) (b := a)
    (tail := payload ++ rest).
  - eapply observe_map_andbind_success with (a := xfc) (b := k)
      (tail := leb128.encode_unsigned k ++ payload ++ rest).
    + reflexivity.
    + intro tb. now apply parse_assert_u32_encode.
  - exact Payload.
Qed.

Lemma parse_fc_payload_wrong_opcode {A} n expected actual
    (p : Box (Parser (SizedList byte) byte option A) n) rest
    (bound : List.length
      (xfc :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  actual <> expected ->
  observe_leb
    (runParser (exact_byte xfc &> assert_u32 expected &> p) bound
      (mkSizedList (xfc :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Different. apply observe_rand_none_left.
  destruct (observe_leb
    (runParser
      ((exact_byte xfc &> assert_u32 expected) :
        Parser (SizedList byte) byte option N n)
      bound (mkSizedList (xfc :: leb128.encode_unsigned actual ++ rest))))
    as [[result suffix]|] eqn:Header; [|reflexivity].
  exfalso. apply observe_rand_inv in Header.
  destruct Header as [tag [tail [tb [Tag Value]]]].
  rewrite parse_exact_byte_encode in Tag. inversion Tag; subst tag tail.
  unfold assert_u32 in Value.
  rewrite observe_guardM_option, parse_u32_encode in Value by exact Range.
  rewrite (proj2 (N.eqb_neq _ _) Different) in Value. discriminate.
Qed.
Lemma parse_tagged_u32_image opcode (constructor : N -> basic_instruction) :
  (forall x, binary_of_be (constructor x) =
    opcode :: leb128.encode_unsigned x) ->
  (forall x, (x <= 4294967295)%N -> instruction_prefix_codec (constructor x)) ->
  instruction_image_property
    (fun n => (exact_byte opcode &> (constructor <$> parse_u32_as_N) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Bytes Codec n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Index E]].
  subst be.
  pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
  pose proof (parse_u32_print_size _ _ _ _ _ Index) as Size.
  split; [now apply Codec |].
  rewrite Bytes. cbn [List.length].
  apply observe_consumes in Tag, Index. lia.
Qed.

Inductive direct_index_opcode :=
| DBr | DBrIf | DCall | DReturnCall | DRefFunc | DTableGet | DTableSet.

Definition direct_index_byte kind : byte :=
  match kind with
  | DBr => x0c | DBrIf => x0d | DCall => x10 | DReturnCall => x12
  | DRefFunc => xd2
  | DTableGet => x25 | DTableSet => x26
  end.

Definition direct_index_instruction kind (x : N) : basic_instruction :=
  match kind with
  | DBr => BI_br x | DBrIf => BI_br_if x
  | DCall => BI_call x | DReturnCall => BI_return_call x
  | DRefFunc => BI_ref_func x
  | DTableGet => BI_table_get x | DTableSet => BI_table_set x
  end.

Definition direct_index_parser kind n :
    Parser (SizedList byte) byte option basic_instruction n :=
  match kind with
  | DBr => parse_br | DBrIf => parse_br_if
  | DCall => parse_call | DReturnCall => parse_return_call
  | DRefFunc => parse_ref_func
  | DTableGet => parse_table_get | DTableSet => parse_table_set
  end.

Lemma binary_of_direct_index_instruction kind x :
  binary_of_be (direct_index_instruction kind x) =
    direct_index_byte kind :: leb128.encode_unsigned x.
Proof. destruct kind; reflexivity. Qed.

Lemma direct_index_parser_encode kind x rest n
    (bound : List.length
      (direct_index_byte kind :: leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser (direct_index_parser kind n) bound
      (mkSizedList (direct_index_byte kind :: leb128.encode_unsigned x ++ rest))) =
    Some (direct_index_instruction kind x, rest).
Proof. destruct kind; apply parse_tagged_u32_encode. Qed.

Lemma instruction_prefix_codec_direct_index kind x :
  (x <= 4294967295)%N ->
  instruction_prefix_codec (direct_index_instruction kind x).
Proof.
  intros Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_direct_index_instruction. cbn [List.app].
  intro bound. rewrite language_fuel_step.
  pose proof (direct_index_parser_encode kind x rest n bound Range) as Direct.
  destruct kind;
    cbv beta iota delta
      [direct_index_parser direct_index_byte direct_index_instruction]
      in Direct |- *;
    cbn [language_step _be];
    unfold parse_reference_instruction, parse_table_instruction;
    rewrite !observe_alt_option, Direct; reflexivity.
Qed.

Lemma direct_index_parser_image kind :
  instruction_image_property (direct_index_parser kind).
Proof.
  destruct kind; apply parse_tagged_u32_image.
  all: try (intro x; reflexivity).
  - intros. exact (instruction_prefix_codec_direct_index DBr _ H).
  - intros. exact (instruction_prefix_codec_direct_index DBrIf _ H).
  - intros. exact (instruction_prefix_codec_direct_index DCall _ H).
  - intros. exact (instruction_prefix_codec_direct_index DReturnCall _ H).
  - intros. exact (instruction_prefix_codec_direct_index DRefFunc _ H).
  - intros. exact (instruction_prefix_codec_direct_index DTableGet _ H).
  - intros. exact (instruction_prefix_codec_direct_index DTableSet _ H).
Qed.

Lemma instruction_prefix_codec_ref_null ty :
  instruction_prefix_codec (BI_ref_null ty).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  destruct ty; reflexivity.
Qed.

Lemma parse_reference_instruction_image :
  instruction_image_property
    (fun n => @parse_reference_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed.
  unfold parse_reference_instruction in Parsed.
  apply observe_alt_inv in Parsed. destruct Parsed as [Null|Parsed].
  - unfold parse_ref_null in Null.
    apply observe_rand_inv in Null.
    destruct Null as [tag [tail [tb [Tag Null]]]].
    apply observe_map_inv in Null. destruct Null as [ty [Ty E]]. subst be.
    split; [apply instruction_prefix_codec_ref_null |].
    apply observe_consumes in Tag, Ty.
    destruct ty; change (2 <= List.length bs - List.length rest); lia.
  - apply observe_alt_inv in Parsed. destruct Parsed as [IsNull|Func].
    + eapply (one_byte_instruction_image xd1 BI_ref_is_null);
        [reflexivity | exact IsNull].
    + eapply (direct_index_parser_image DRefFunc); exact Func.
Qed.

Lemma instruction_prefix_codec_select types :
  List.Forall (fun ty => ty <> T_bot) types ->
  (N.of_nat (List.length types) <= 4294967295)%N ->
  instruction_prefix_codec (BI_select (Some types)).
Proof.
  intros Types Count [|fuel] n below rest bound; [lia |].
  change (List.length ((x1c :: binary_of_result_type types) ++ rest) <= n)
    in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList ((x1c :: binary_of_result_type types) ++ rest))) =
    Some (BI_select (Some types), rest)).
  rewrite language_fuel_step.
  assert (Select :
    observe_leb
      (runParser
        (@parse_parametric_instruction (SizedList byte) _ option
          _ _ _ _ _ _ n)
        bound (mkSizedList ((x1c :: binary_of_result_type types) ++ rest))) =
    Some (BI_select (Some types), rest)).
  { unfold parse_parametric_instruction. rewrite !observe_alt_option.
    assert (Typed :
      observe_leb
        (runParser
          (@parse_select_Some (SizedList byte) _ option _ _ _ _ _ _ n)
          bound (mkSizedList ((x1c :: binary_of_result_type types) ++ rest))) =
      Some (BI_select (Some types), rest)).
    { unfold parse_select_Some, Combinators.rand, Combinators.and.
      eapply observe_map_andbind_success with (a := x1c)
        (b := BI_select (Some types)) (tail := binary_of_result_type types ++ rest).
      - reflexivity.
      - intro tb. rewrite observe_map_option, parse_result_type_encode
          by assumption. reflexivity. }
    rewrite Typed. reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Select. reflexivity.
Qed.

Lemma parse_parametric_instruction_image :
  instruction_image_property
    (fun n => @parse_parametric_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed.
  unfold parse_parametric_instruction in Parsed.
  apply observe_alt_inv in Parsed. destruct Parsed as [Drop|Parsed].
  - eapply (one_byte_instruction_image x1a BI_drop); [reflexivity | exact Drop].
  - apply observe_alt_inv in Parsed. destruct Parsed as [Select|Typed].
    + eapply (one_byte_instruction_image x1b (BI_select None));
        [reflexivity | exact Select].
    + unfold parse_select_Some in Typed. apply observe_rand_inv in Typed.
      destruct Typed as [tag [tail [tb [Tag Typed]]]].
      apply observe_map_inv in Typed. destruct Typed as [types [Types E]].
      subst be.
      pose proof (parse_result_type_image _ _ _ _ _ Types) as [Valid Count].
      pose proof (parse_result_type_print_size _ _ _ _ _ Types) as Size.
      split; [now apply instruction_prefix_codec_select |].
      apply observe_consumes in Tag, Types.
      change (S (List.length (binary_of_result_type types)) <=
        List.length bs - List.length rest). lia.
Qed.

Lemma parse_tagged_two_u32_encode opcode
    (constructor : N -> N -> basic_instruction) x y rest n
    (bound : List.length
      (opcode :: leb128.encode_unsigned x ++ leb128.encode_unsigned y ++ rest)
      <= n) :
  (x <= 4294967295)%N ->
  (y <= 4294967295)%N ->
  observe_leb
    (runParser
      ((exact_byte opcode &>
        ((constructor <$> parse_u32_as_N) <*> parse_u32_as_N)) :
        Parser (SizedList byte) byte option basic_instruction n)
      bound
      (mkSizedList
        (opcode :: leb128.encode_unsigned x ++ leb128.encode_unsigned y ++ rest))) =
  Some (constructor x y, rest).
Proof.
  intros X Y. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with
    (a := opcode) (b := constructor x y)
    (tail := leb128.encode_unsigned x ++ leb128.encode_unsigned y ++ rest).
  - apply parse_exact_byte_encode.
  - intro tb. eapply observe_app_success with
      (f := constructor x) (a := y) (tail := leb128.encode_unsigned y ++ rest).
    + rewrite observe_map_option, parse_u32_encode by exact X. reflexivity.
    + intro yb. now apply parse_u32_encode.
Qed.

Lemma parse_tagged_two_u32_image opcode
    (constructor : N -> N -> basic_instruction) :
  (forall x y, binary_of_be (constructor x y) =
    opcode :: leb128.encode_unsigned x ++ leb128.encode_unsigned y) ->
  (forall x y, (x <= 4294967295)%N -> (y <= 4294967295)%N ->
    instruction_prefix_codec (constructor x y)) ->
  instruction_image_property
    (fun n => (exact_byte opcode &>
      ((constructor <$> parse_u32_as_N) <*> parse_u32_as_N) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Bytes Codec n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [y [middle [mb [X [Y E]]]]]].
  apply observe_map_inv in X. destruct X as [x [X F]]. subst f be.
  pose proof (parse_u32_image _ _ _ _ _ X) as XR.
  pose proof (parse_u32_image _ _ _ _ _ Y) as YR.
  pose proof (parse_u32_print_size _ _ _ _ _ X) as XS.
  pose proof (parse_u32_print_size _ _ _ _ _ Y) as YS.
  split; [now apply Codec |].
  rewrite Bytes. cbn [List.length]. rewrite List.length_app.
  apply observe_consumes in Tag, X, Y. lia.
Qed.

Inductive indirect_opcode := ICall | IReturnCall.

Definition indirect_byte kind : byte :=
  match kind with ICall => x11 | IReturnCall => x13 end.

Definition indirect_instruction kind (typ tab : N) : basic_instruction :=
  match kind with
  | ICall => BI_call_indirect tab typ
  | IReturnCall => BI_return_call_indirect tab typ
  end.

Definition indirect_parser kind n :
    Parser (SizedList byte) byte option basic_instruction n :=
  match kind with
  | ICall => parse_call_indirect
  | IReturnCall => parse_return_call_indirect
  end.

Lemma binary_of_indirect_instruction kind typ tab :
  binary_of_be (indirect_instruction kind typ tab) =
    indirect_byte kind :: leb128.encode_unsigned typ ++ leb128.encode_unsigned tab.
Proof. destruct kind; reflexivity. Qed.

Lemma indirect_parser_encode kind typ tab rest n
    (bound : List.length
      (indirect_byte kind ::
        leb128.encode_unsigned typ ++ leb128.encode_unsigned tab ++ rest) <= n) :
  (typ <= 4294967295)%N ->
  (tab <= 4294967295)%N ->
  observe_leb
    (runParser (indirect_parser kind n) bound
      (mkSizedList
        (indirect_byte kind ::
          leb128.encode_unsigned typ ++ leb128.encode_unsigned tab ++ rest))) =
    Some (indirect_instruction kind typ tab, rest).
Proof. destruct kind; apply parse_tagged_two_u32_encode. Qed.

Lemma instruction_prefix_codec_indirect kind typ tab :
  (typ <= 4294967295)%N ->
  (tab <= 4294967295)%N ->
  instruction_prefix_codec (indirect_instruction kind typ tab).
Proof.
  intros Typ Tab [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_indirect_instruction.
  cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step.
  pose proof (indirect_parser_encode kind typ tab rest n bound Typ Tab) as Parsed.
  destruct kind;
    cbv beta iota delta [indirect_parser indirect_byte indirect_instruction]
      in Parsed |- *;
    cbn [language_step _be]; rewrite !observe_alt_option, Parsed; reflexivity.
Qed.

Lemma indirect_parser_image kind :
  instruction_image_property (indirect_parser kind).
Proof.
  destruct kind; apply parse_tagged_two_u32_image.
  all: try (intros; reflexivity).
  - intros. exact (instruction_prefix_codec_indirect ICall _ _ H H0).
  - intros. exact (instruction_prefix_codec_indirect IReturnCall _ _ H H0).
Qed.

Lemma parse_index_vector_encode indices rest n
    (bound : List.length (binary_of_vec binary_of_idx indices ++ rest) <= n) :
  List.Forall (fun x => (x <= 4294967295)%N) indices ->
  (N.of_nat (List.length indices) <= 4294967295)%N ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ N n parse_u32_as_N)
      bound (mkSizedList (binary_of_vec binary_of_idx indices ++ rest))) =
  Some (indices, rest).
Proof.
  intros Elements Count.
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := fun x => (x <= 4294967295)%N).
  - intros. now apply parse_u32_encode.
  - exact Elements.
  - exact Count.
Qed.

Lemma parse_index_vector_image n bs (bound : List.length bs <= n) indices rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ N n parse_u32_as_N)
      bound (mkSizedList bs)) = Some (indices, rest) ->
  List.Forall (fun x => (x <= 4294967295)%N) indices /\
  (N.of_nat (List.length indices) <= 4294967295)%N.
Proof.
  apply parse_vec_image. intros. eapply parse_u32_image; eauto.
Qed.

Lemma parse_index_vector_print_size n bs (bound : List.length bs <= n)
    indices rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ N n parse_u32_as_N)
      bound (mkSizedList bs)) = Some (indices, rest) ->
  List.length (binary_of_vec binary_of_idx indices) <=
    List.length bs - List.length rest.
Proof.
  apply parse_vec_print_size. intros. eapply parse_u32_print_size; eauto.
Qed.

Lemma parse_br_table_aux_correct labels default :
  parse_br_table_aux labels default = BI_br_table labels default.
Proof.
  unfold parse_br_table_aux, extract_labelidx.
  now rewrite List.map_id.
Qed.

Lemma instruction_prefix_codec_br_table labels default :
  List.Forall (fun x => (x <= 4294967295)%N) labels ->
  (N.of_nat (List.length labels) <= 4294967295)%N ->
  (default <= 4294967295)%N ->
  instruction_prefix_codec (BI_br_table labels default).
Proof.
  intros Labels Count Default [|fuel] n below rest bound; [lia |].
  change
    (List.length
      ((x0e :: binary_of_vec binary_of_idx labels ++
        leb128.encode_unsigned default) ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList
        ((x0e :: binary_of_vec binary_of_idx labels ++
          leb128.encode_unsigned default) ++ rest))) =
    Some (BI_br_table labels default, rest)).
  revert bound. cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step.
  assert (Table :
    observe_leb
      (runParser
        (@parse_br_table (SizedList byte) _ option _ _ _ _ _ _ n)
        bound
        (mkSizedList
          (x0e :: binary_of_vec binary_of_idx labels ++
            leb128.encode_unsigned default ++ rest))) =
    Some (BI_br_table labels default, rest)).
  { rewrite <- parse_br_table_aux_correct.
    unfold parse_br_table, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x0e) (b := parse_br_table_aux labels default)
      (tail := binary_of_vec binary_of_idx labels ++
        leb128.encode_unsigned default ++ rest).
    - reflexivity.
    - intro tb. eapply observe_app_success with
        (f := parse_br_table_aux labels) (a := default)
        (tail := leb128.encode_unsigned default ++ rest).
      + rewrite observe_map_option, parse_index_vector_encode by assumption.
        reflexivity.
      + intro db. apply parse_u32_encode. exact Default. }
  cbn [language_step _be]. rewrite !observe_alt_option, Table. reflexivity.
Qed.

Lemma parse_br_table_image :
  instruction_image_property
    (fun n => @parse_br_table (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_br_table in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [default [middle [mb [Labels [Default E]]]]]].
  apply observe_map_inv in Labels. destruct Labels as [labels [Labels F]].
  subst f be. rewrite parse_br_table_aux_correct.
  pose proof (parse_index_vector_image _ _ _ _ _ Labels) as [Valid Count].
  pose proof (parse_index_vector_print_size _ _ _ _ _ Labels) as LabelsSize.
  pose proof (parse_u32_image _ _ _ _ _ Default) as DefaultValid.
  pose proof (parse_u32_print_size _ _ _ _ _ Default) as DefaultSize.
  split; [now apply instruction_prefix_codec_br_table |].
  apply observe_consumes in Tag, Labels, Default.
  change
    (S (List.length
      (binary_of_vec binary_of_idx labels ++ leb128.encode_unsigned default)) <=
      List.length bs - List.length rest).
  rewrite List.length_app. lia.
Qed.

Definition memarg_representable (arg : memarg) : Prop :=
  (memarg_align arg <= 4294967295)%N /\
  (memarg_offset arg <= 4294967295)%N.

Lemma binary_of_memarg_unsigned arg :
  binary_of_memarg arg =
    leb128.encode_unsigned (memarg_align arg) ++
      leb128.encode_unsigned (memarg_offset arg).
Proof.
  unfold binary_of_memarg, binary_of_u32_nat.
  now rewrite <- !N_nat_bin.
Qed.

Lemma parse_memarg_encode arg rest n
    (bound : List.length (binary_of_memarg arg ++ rest) <= n) :
  memarg_representable arg ->
  observe_leb
    (runParser
      (@parse_memarg (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_memarg arg ++ rest))) = Some (arg, rest).
Proof.
  destruct arg as [offset align]. intros [Align Offset].
  revert bound. rewrite binary_of_memarg_unsigned, <- List.app_assoc.
  intro bound. unfold parse_memarg, Combinators.and.
  eapply observe_map_andbind_success with (a := align) (b := offset)
    (tail := leb128.encode_unsigned offset ++ rest).
  - now apply parse_u32_encode.
  - intro tb. now apply parse_u32_encode.
Qed.

Lemma parse_memarg_image n bs (bound : List.length bs <= n) arg rest :
  observe_leb
    (runParser
      (@parse_memarg (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (arg, rest) ->
  memarg_representable arg.
Proof.
  unfold parse_memarg. intro Parsed. apply observe_map_inv in Parsed.
  destruct Parsed as [[align offset] [Parsed E]]. simpl in E. subst arg.
  unfold Combinators.and in Parsed. apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [Align Offset]]].
  split; eapply parse_u32_image; eauto.
Qed.

Lemma parse_memarg_print_size n bs (bound : List.length bs <= n) arg rest :
  observe_leb
    (runParser
      (@parse_memarg (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (arg, rest) ->
  List.length (binary_of_memarg arg) <= List.length bs - List.length rest.
Proof.
  unfold parse_memarg. intro Parsed. apply observe_map_inv in Parsed.
  destruct Parsed as [[align offset] [Parsed E]]. simpl in E. subst arg.
  unfold Combinators.and in Parsed. apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [Align Offset]]].
  pose proof (parse_u32_print_size _ _ _ _ _ Align) as AS.
  pose proof (parse_u32_print_size _ _ _ _ _ Offset) as OS.
  apply observe_consumes in Align, Offset.
  rewrite binary_of_memarg_unsigned, List.length_app.
  cbn [memarg_align memarg_offset]. lia.
Qed.

Definition scalar_memory_opcode_valid opcode : Prop :=
  match opcode with
  | x28 | x29 | x2a | x2b | x2c | x2d | x2e | x2f
  | x30 | x31 | x32 | x33 | x34 | x35 | x36 | x37
  | x38 | x39 | x3a | x3b | x3c | x3d | x3e => True
  | _ => False
  end.

Definition scalar_memory_instruction opcode arg : basic_instruction :=
  match opcode with
  | x28 => BI_load T_i32 None arg
  | x29 => BI_load T_i64 None arg
  | x2a => BI_load T_f32 None arg
  | x2b => BI_load T_f64 None arg
  | x2c => BI_load T_i32 (Some (Tp_i8, SX_S)) arg
  | x2d => BI_load T_i32 (Some (Tp_i8, SX_U)) arg
  | x2e => BI_load T_i32 (Some (Tp_i16, SX_S)) arg
  | x2f => BI_load T_i32 (Some (Tp_i16, SX_U)) arg
  | x30 => BI_load T_i64 (Some (Tp_i8, SX_S)) arg
  | x31 => BI_load T_i64 (Some (Tp_i8, SX_U)) arg
  | x32 => BI_load T_i64 (Some (Tp_i16, SX_S)) arg
  | x33 => BI_load T_i64 (Some (Tp_i16, SX_U)) arg
  | x34 => BI_load T_i64 (Some (Tp_i32, SX_S)) arg
  | x35 => BI_load T_i64 (Some (Tp_i32, SX_U)) arg
  | x36 => BI_store T_i32 None arg
  | x37 => BI_store T_i64 None arg
  | x38 => BI_store T_f32 None arg
  | x39 => BI_store T_f64 None arg
  | x3a => BI_store T_i32 (Some Tp_i8) arg
  | x3b => BI_store T_i32 (Some Tp_i16) arg
  | x3c => BI_store T_i64 (Some Tp_i8) arg
  | x3d => BI_store T_i64 (Some Tp_i16) arg
  | x3e => BI_store T_i64 (Some Tp_i32) arg
  | _ => BI_unreachable
  end.

Lemma binary_of_scalar_memory_instruction opcode arg :
  scalar_memory_opcode_valid opcode ->
  binary_of_be (scalar_memory_instruction opcode arg) =
    opcode :: binary_of_memarg arg.
Proof. destruct opcode; try contradiction; reflexivity. Qed.

Lemma parse_scalar_memory_encode opcode arg rest n
    (bound : List.length (opcode :: binary_of_memarg arg ++ rest) <= n) :
  scalar_memory_opcode_valid opcode ->
  memarg_representable arg ->
  observe_leb
    (runParser
      (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (opcode :: binary_of_memarg arg ++ rest))) =
    Some (scalar_memory_instruction opcode arg, rest).
Proof.
  intros Valid Range.
  assert (Selected :
    observe_leb
      (runParser
        ((exact_byte opcode &>
          (scalar_memory_instruction opcode <$> parse_memarg)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound (mkSizedList (opcode :: binary_of_memarg arg ++ rest))) =
      Some (scalar_memory_instruction opcode arg, rest)).
  { unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with (a := opcode)
      (b := scalar_memory_instruction opcode arg)
      (tail := binary_of_memarg arg ++ rest).
    - apply parse_exact_byte_encode.
    - intro tb. rewrite observe_map_option, parse_memarg_encode by exact Range.
      reflexivity. }
  destruct opcode; try contradiction.
  all: cbv beta iota delta [scalar_memory_instruction] in Selected |- *.
  all: unfold parse_memory_instruction, parse_i32_load, parse_i64_load,
    parse_f32_load, parse_f64_load, parse_i32_load8_s, parse_i32_load8_u,
    parse_i32_load16_s, parse_i32_load16_u, parse_i64_load8_s, parse_i64_load8_u,
    parse_i64_load16_s, parse_i64_load16_u, parse_i64_load32_s,
    parse_i64_load32_u, parse_i32_store, parse_i64_store, parse_f32_store,
    parse_f64_store, parse_i32_store8, parse_i32_store16, parse_i64_store8,
    parse_i64_store16, parse_i64_store32.
  all: rewrite !observe_alt_option.
  all: match goal with
  | |- context [observe_leb ?raw] =>
      lazymatch raw with
      | runParser (Combinators.rand (exact_byte ?opcode) _) _
          (mkSizedList (?first_byte :: _)) =>
          constr_eq opcode first_byte;
          lazymatch type of Selected with
          | _ = ?rhs =>
              assert (Actual : observe_leb raw = rhs) by exact Selected;
              rewrite Actual; reflexivity
          end
      end
  end.
Qed.

Lemma instruction_prefix_codec_scalar_memory opcode arg :
  scalar_memory_opcode_valid opcode ->
  memarg_representable arg ->
  instruction_prefix_codec (scalar_memory_instruction opcode arg).
Proof.
  intros Valid Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_scalar_memory_instruction by exact Valid.
  cbn [List.app]. intro bound. rewrite language_fuel_step.
  pose proof (parse_scalar_memory_encode opcode arg rest n bound Valid Range)
    as Memory.
  cbn [language_step _be]. rewrite !observe_alt_option, Memory.
  destruct opcode; try contradiction; reflexivity.
Qed.

Lemma scalar_memory_instruction_image opcode :
  scalar_memory_opcode_valid opcode ->
  instruction_image_property
    (fun n => (exact_byte opcode &>
      (scalar_memory_instruction opcode <$> parse_memarg) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Valid n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [arg [Arg E]]. subst be.
  pose proof (parse_memarg_image _ _ _ _ _ Arg) as Range.
  pose proof (parse_memarg_print_size _ _ _ _ _ Arg) as Size.
  split; [now apply instruction_prefix_codec_scalar_memory |].
  rewrite binary_of_scalar_memory_instruction by exact Valid.
  cbn [List.length]. apply observe_consumes in Tag, Arg. lia.
Qed.

Lemma encode_unsigned_small_byte b :
  (Byte.to_N b < 128)%N ->
  leb128.encode_unsigned (Byte.to_N b) = b :: nil.
Proof.
  destruct b; vm_compute; intro Small; try discriminate; reflexivity.
Qed.

Lemma parse_subopcode_payload_encode {A} n k
    (p : Parser (SizedList byte) byte option A n) a payload rest
    (bound : List.length (leb128.encode_unsigned k ++ payload ++ rest) <= n) :
  (k <= 4294967295)%N ->
  (forall tb : List.length (payload ++ rest) <= n,
    observe_leb (runParser p tb (mkSizedList (payload ++ rest))) =
      Some (a, rest)) ->
  observe_leb
    (runParser (assert_u32 k &> p) bound
      (mkSizedList (leb128.encode_unsigned k ++ payload ++ rest))) =
    Some (a, rest).
Proof.
  intros Range Payload. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := k) (b := a)
    (tail := payload ++ rest).
  - now apply parse_assert_u32_encode.
  - exact Payload.
Qed.

Lemma parse_byte_subopcode_payload_encode {A} n opcode
    (p : Parser (SizedList byte) byte option A n) a payload rest
    (bound : List.length (opcode :: payload ++ rest) <= n) :
  (Byte.to_N opcode < 128)%N ->
  (forall tb : List.length (payload ++ rest) <= n,
    observe_leb (runParser p tb (mkSizedList (payload ++ rest))) =
      Some (a, rest)) ->
  observe_leb
    (runParser (assert_u32 (Byte.to_N opcode) &> p) bound
      (mkSizedList (opcode :: payload ++ rest))) = Some (a, rest).
Proof.
  intros Small Payload.
  change (List.length ((opcode :: nil) ++ payload ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (assert_u32 (Byte.to_N opcode) &> p) bound
      (mkSizedList ((opcode :: nil) ++ payload ++ rest))) = Some (a, rest)).
  revert bound. rewrite <- (encode_unsigned_small_byte opcode Small).
  intro bound. apply parse_subopcode_payload_encode; [lia |exact Payload].
Qed.

Lemma parse_byte_subopcode_payload_wrong {A} n expected actual
    (p : Box (Parser (SizedList byte) byte option A) n) rest
    (bound : List.length (actual :: rest) <= n) :
  (Byte.to_N actual < 128)%N ->
  Byte.to_N actual <> expected ->
  observe_leb
    (runParser (assert_u32 expected &> p) bound
      (mkSizedList (actual :: rest))) = None.
Proof.
  intros Small Different. apply observe_rand_none_left.
  unfold assert_u32. rewrite observe_guardM_option.
  assert (Number :
    observe_leb
      (runParser
        (@parse_u32_as_N (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (actual :: rest))) =
    Some (Byte.to_N actual, rest)).
  { pose proof (parse_u32_encode (Byte.to_N actual) rest n) as Codec.
    rewrite (encode_unsigned_small_byte actual Small) in Codec.
    apply Codec. lia. }
  rewrite Number, (proj2 (N.eqb_neq _ _) Different). reflexivity.
Qed.

Definition vector_memory_opcode_valid opcode : Prop :=
  match opcode with
  | x00 | x01 | x02 | x03 | x04 | x05 | x06 | x07
  | x08 | x09 | x0a | x0b | x5c | x5d => True
  | _ => False
  end.

Definition vector_memory_instruction opcode arg : basic_instruction :=
  match opcode with
  | x00 => BI_load_vec LVA_none arg
  | x01 => BI_load_vec (LVA_extend (8%N, 8%N) SX_S) arg
  | x02 => BI_load_vec (LVA_extend (8%N, 8%N) SX_U) arg
  | x03 => BI_load_vec (LVA_extend (16%N, 4%N) SX_S) arg
  | x04 => BI_load_vec (LVA_extend (16%N, 4%N) SX_U) arg
  | x05 => BI_load_vec (LVA_extend (32%N, 2%N) SX_S) arg
  | x06 => BI_load_vec (LVA_extend (32%N, 2%N) SX_U) arg
  | x07 => BI_load_vec (LVA_splat 8%N) arg
  | x08 => BI_load_vec (LVA_splat 16%N) arg
  | x09 => BI_load_vec (LVA_splat 32%N) arg
  | x0a => BI_load_vec (LVA_splat 64%N) arg
  | x0b => BI_store_vec arg
  | x5c => BI_load_vec (LVA_zero 32%N) arg
  | x5d => BI_load_vec (LVA_zero 64%N) arg
  | _ => BI_unreachable
  end.

Lemma binary_of_vector_memory_instruction opcode arg :
  vector_memory_opcode_valid opcode ->
  binary_of_be (vector_memory_instruction opcode arg) =
    xfd :: opcode :: binary_of_memarg arg.
Proof. destruct opcode; try contradiction; reflexivity. Qed.

Lemma parse_vector_memory_encode opcode arg rest n
    (bound : List.length
      (xfd :: opcode :: binary_of_memarg arg ++ rest) <= n) :
  vector_memory_opcode_valid opcode ->
  memarg_representable arg ->
  observe_leb
    (runParser
      (@parse_vector_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfd :: opcode :: binary_of_memarg arg ++ rest))) =
    Some (vector_memory_instruction opcode arg, rest).
Proof.
  intros Valid Range.
  assert (Small : (Byte.to_N opcode < 128)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  unfold parse_vector_memory_instruction, Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := xfd)
    (b := vector_memory_instruction opcode arg)
    (tail := opcode :: binary_of_memarg arg ++ rest).
  - reflexivity.
  - intro tb.
    assert (Selected :
      observe_leb
        (runParser
          ((assert_u32 (Byte.to_N opcode) &>
            (vector_memory_instruction opcode <$> parse_memarg)) :
            Parser (SizedList byte) byte option basic_instruction n)
          tb (mkSizedList (opcode :: binary_of_memarg arg ++ rest))) =
      Some (vector_memory_instruction opcode arg, rest)).
    { apply parse_byte_subopcode_payload_encode; [exact Small |].
      intro ab. rewrite observe_map_option, parse_memarg_encode by exact Range.
      reflexivity. }
    destruct opcode; try contradiction.
    all: cbv beta iota delta [vector_memory_instruction Byte.to_N]
      in Selected |- *.
    all: unfold parse_v128_load, parse_v128_load_packed,
      parse_v128_load_splat, parse_v128_load_zero, parse_v128_store,
      parse_v128_load_lane, parse_v128_store_lane.
    all: rewrite !observe_alt_option.
    all: match goal with
    | |- context [observe_leb ?raw] =>
        lazymatch raw with
        | runParser (Combinators.rand (assert_u32 ?expected) _) _
            (mkSizedList (?first_byte :: _)) =>
            let actual := eval vm_compute in (Byte.to_N first_byte) in
            constr_eq expected actual;
            lazymatch type of Selected with
            | _ = ?rhs =>
                assert (Actual : observe_leb raw = rhs) by exact Selected;
                rewrite Actual
            end
        end
    end.
    all: repeat match goal with
    | |- context [observe_leb ?raw] =>
        let Wrong := fresh "Wrong" in
        assert (Wrong : observe_leb raw = None) by
          (apply parse_byte_subopcode_payload_wrong;
            [vm_compute; reflexivity | discriminate]);
        rewrite Wrong
    end.
    all: reflexivity.
Qed.

Lemma instruction_prefix_codec_vector_memory opcode arg :
  vector_memory_opcode_valid opcode ->
  memarg_representable arg ->
  instruction_prefix_codec (vector_memory_instruction opcode arg).
Proof.
  intros Valid Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_vector_memory_instruction by exact Valid.
  cbn [List.app]. intro bound. rewrite language_fuel_step.
  pose proof (parse_vector_memory_encode opcode arg rest n bound Valid Range)
    as Vector.
  assert (Memory :
    observe_leb
      (runParser
        (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (xfd :: opcode :: binary_of_memarg arg ++ rest))) =
    Some (vector_memory_instruction opcode arg, rest)).
  { unfold parse_memory_instruction. rewrite !observe_alt_option, Vector.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Memory. reflexivity.
Qed.

Lemma vector_memory_instruction_image opcode :
  vector_memory_opcode_valid opcode ->
  instruction_image_property
    (fun n => (exact_byte xfd &>
      (assert_u32 (Byte.to_N opcode) &>
        (vector_memory_instruction opcode <$> parse_memarg)) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Valid n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [middle [mb [Sub Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [arg [Arg E]]. subst be.
  pose proof (parse_memarg_image _ _ _ _ _ Arg) as Range.
  pose proof (parse_memarg_print_size _ _ _ _ _ Arg) as Size.
  split; [now apply instruction_prefix_codec_vector_memory |].
  rewrite binary_of_vector_memory_instruction by exact Valid.
  cbn [List.length]. apply observe_consumes in Tag, Sub, Arg. lia.
Qed.

Lemma binary_of_laneidx_byte b :
  binary_of_laneidx (Byte.to_N b) = b :: nil.
Proof. unfold binary_of_laneidx. now rewrite Byte.of_to_N. Qed.

Lemma parse_byte_subopcode_continuation {A} n opcode
    (p : Parser (SizedList byte) byte option A n) a bytes rest
    (bound : List.length (opcode :: bytes) <= n) :
  (Byte.to_N opcode < 128)%N ->
  (forall tb : List.length bytes <= n,
    observe_leb (runParser p tb (mkSizedList bytes)) = Some (a, rest)) ->
  observe_leb
    (runParser (assert_u32 (Byte.to_N opcode) &> p) bound
      (mkSizedList (opcode :: bytes))) = Some (a, rest).
Proof.
  intros Small Body. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with
    (a := Byte.to_N opcode) (b := a) (tail := bytes); [|exact Body].
  pose proof (parse_assert_u32_encode (Byte.to_N opcode) bytes n) as Header.
  rewrite (encode_unsigned_small_byte opcode Small) in Header.
  apply Header. lia.
Qed.

Definition vector_lane_opcode_valid opcode : Prop :=
  match opcode with
  | x54 | x55 | x56 | x57 | x58 | x59 | x5a | x5b => True
  | _ => False
  end.

Definition vector_lane_instruction opcode arg lane : basic_instruction :=
  match opcode with
  | x54 => BI_load_vec_lane 8%N arg lane
  | x55 => BI_load_vec_lane 16%N arg lane
  | x56 => BI_load_vec_lane 32%N arg lane
  | x57 => BI_load_vec_lane 64%N arg lane
  | x58 => BI_store_vec_lane 8%N arg lane
  | x59 => BI_store_vec_lane 16%N arg lane
  | x5a => BI_store_vec_lane 32%N arg lane
  | x5b => BI_store_vec_lane 64%N arg lane
  | _ => BI_unreachable
  end.

Lemma binary_of_vector_lane_instruction opcode arg lane :
  vector_lane_opcode_valid opcode ->
  binary_of_be (vector_lane_instruction opcode arg (Byte.to_N lane)) =
    xfd :: opcode :: binary_of_memarg arg ++ lane :: nil.
Proof.
  intro Valid. destruct opcode; try contradiction;
    cbv beta iota zeta delta [vector_lane_instruction binary_of_be
      binary_of_load_vec_lane binary_of_store_vec_lane];
    now rewrite binary_of_laneidx_byte.
Qed.

Lemma parse_vector_lane_encode opcode arg lane rest n
    (bound : List.length
      (xfd :: opcode :: binary_of_memarg arg ++ lane :: rest) <= n) :
  vector_lane_opcode_valid opcode ->
  memarg_representable arg ->
  observe_leb
    (runParser
      (@parse_vector_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound
      (mkSizedList (xfd :: opcode :: binary_of_memarg arg ++ lane :: rest))) =
    Some (vector_lane_instruction opcode arg (Byte.to_N lane), rest).
Proof.
  intros Valid Range.
  assert (Small : (Byte.to_N opcode < 128)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  unfold parse_vector_memory_instruction, Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := xfd)
    (b := vector_lane_instruction opcode arg (Byte.to_N lane))
    (tail := opcode :: binary_of_memarg arg ++ lane :: rest).
  - reflexivity.
  - intro tb.
    assert (Selected :
      observe_leb
        (runParser
          ((assert_u32 (Byte.to_N opcode) &>
            ((vector_lane_instruction opcode <$> parse_memarg) <*> parse_laneidx)) :
            Parser (SizedList byte) byte option basic_instruction n)
          tb (mkSizedList (opcode :: binary_of_memarg arg ++ lane :: rest))) =
      Some (vector_lane_instruction opcode arg (Byte.to_N lane), rest)).
    { apply parse_byte_subopcode_continuation; [exact Small |].
      intro ab. eapply observe_app_success with
        (f := vector_lane_instruction opcode arg) (a := Byte.to_N lane)
        (tail := lane :: rest).
      - rewrite observe_map_option, parse_memarg_encode by exact Range.
        reflexivity.
      - intro lb. reflexivity. }
    destruct opcode; try contradiction.
    all: cbv beta iota delta [vector_lane_instruction Byte.to_N]
      in Selected |- *.
    all: unfold parse_v128_load, parse_v128_load_packed, parse_v128_load_splat,
      parse_v128_load_zero, parse_v128_store, parse_v128_load_lane,
      parse_v128_store_lane.
    all: rewrite !observe_alt_option.
    all: match goal with
    | |- context [observe_leb ?raw] =>
        lazymatch raw with
        | runParser (Combinators.rand (assert_u32 ?expected) _) _
            (mkSizedList (?first_byte :: _)) =>
            let actual := eval vm_compute in (Byte.to_N first_byte) in
            constr_eq expected actual;
            lazymatch type of Selected with
            | _ = ?rhs =>
                assert (Actual : observe_leb raw = rhs) by exact Selected;
                rewrite Actual
            end
        end
    end.
    all: repeat match goal with
    | |- context [observe_leb ?raw] =>
        let Wrong := fresh "Wrong" in
        assert (Wrong : observe_leb raw = None) by
          (apply parse_byte_subopcode_payload_wrong;
            [vm_compute; reflexivity | discriminate]);
        rewrite Wrong
    end.
    all: reflexivity.
Qed.

Lemma instruction_prefix_codec_vector_lane opcode arg lane :
  vector_lane_opcode_valid opcode ->
  memarg_representable arg ->
  instruction_prefix_codec (vector_lane_instruction opcode arg (Byte.to_N lane)).
Proof.
  intros Valid Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_vector_lane_instruction by exact Valid.
  cbn [List.app]. rewrite <- List.app_assoc. cbn [List.app]. intro bound.
  rewrite language_fuel_step.
  pose proof (parse_vector_lane_encode opcode arg lane rest n bound Valid Range)
    as Vector.
  assert (Memory :
    observe_leb
      (runParser
        (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound
        (mkSizedList (xfd :: opcode :: binary_of_memarg arg ++ lane :: rest))) =
    Some (vector_lane_instruction opcode arg (Byte.to_N lane), rest)).
  { unfold parse_memory_instruction. rewrite !observe_alt_option, Vector.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Memory. reflexivity.
Qed.

Lemma vector_lane_instruction_image opcode :
  vector_lane_opcode_valid opcode ->
  instruction_image_property
    (fun n => (exact_byte xfd &>
      (assert_u32 (Byte.to_N opcode) &>
        ((vector_lane_instruction opcode <$> parse_memarg) <*> parse_laneidx)) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Valid n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [middle [mb [Sub Parsed]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [lane [remaining [lb [Arg [Lane E]]]]]].
  apply observe_map_inv in Arg. destruct Arg as [arg [Arg F]]. subst f be.
  unfold parse_laneidx in Lane. apply observe_map_inv in Lane.
  destruct Lane as [b [Byte E]]. subst lane.
  pose proof (parse_memarg_image _ _ _ _ _ Arg) as Range.
  pose proof (parse_memarg_print_size _ _ _ _ _ Arg) as Size.
  split; [now apply instruction_prefix_codec_vector_lane |].
  rewrite binary_of_vector_lane_instruction by exact Valid.
  cbn [List.length]. rewrite List.length_app. cbn [List.length].
  apply observe_consumes in Tag, Sub, Arg, Byte. lia.
Qed.

Lemma parse_vector_memory_instruction_image :
  instruction_image_property
    (fun n => @parse_vector_memory_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed.
  unfold parse_vector_memory_instruction in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  unfold parse_v128_load, parse_v128_load_packed, parse_v128_load_splat,
    parse_v128_load_zero, parse_v128_store, parse_v128_load_lane,
    parse_v128_store_lane in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ =>
      first [constr_eq H Tag; fail 1 | rename H into Parsed]
  end.
  all: lazymatch type of Parsed with
  | observe_leb
      (runParser (Combinators.rand (assert_u32 ?subopcode) _) _ _) = _ =>
      let encoded := eval vm_compute in (Byte.of_N subopcode) in
      lazymatch encoded with
      | Some ?opcode =>
          first [
            eapply (vector_memory_instruction_image opcode I n bs bound be rest) |
            eapply (vector_lane_instruction_image opcode I n bs bound be rest)]
      end
  end.
  all: (eapply observe_rand_reconstruct; [exact Tag |exact Parsed]).
Qed.

Lemma parse_assert_u32_wrong expected actual rest n
    (bound : List.length (leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  actual <> expected ->
  observe_leb
    (runParser
      (@assert_u32 (SizedList byte) _ option _ _ _ _ _ _ n expected)
      bound (mkSizedList (leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Different. unfold assert_u32.
  rewrite observe_guardM_option, parse_u32_encode by exact Range.
  rewrite (proj2 (N.eqb_neq _ _) Different). reflexivity.
Qed.

Lemma parse_subopcode_payload_wrong {A} n expected actual
    (p : Box (Parser (SizedList byte) byte option A) n) rest
    (bound : List.length (leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  actual <> expected ->
  observe_leb
    (runParser (assert_u32 expected &> p) bound
      (mkSizedList (leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Different. apply observe_rand_none_left.
  unfold assert_u32.
  rewrite observe_guardM_option, parse_u32_encode by exact Range.
  rewrite (proj2 (N.eqb_neq _ _) Different). reflexivity.
Qed.

Definition vector_memory_subopcode_supported opcode : bool :=
  N.leb opcode 11 ||
    (N.leb 84 opcode && N.leb opcode 93).

Lemma parse_vector_memory_wrong_subopcode actual rest n
    (bound : List.length (xfd :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  vector_memory_subopcode_supported actual = false ->
  observe_leb
    (runParser
      (@parse_vector_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfd :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Unsupported.
  destruct (observe_leb
    (runParser
      (@parse_vector_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfd :: leb128.encode_unsigned actual ++ rest))))
    as [[be suffix]|] eqn:Parsed; [|reflexivity].
  exfalso. unfold parse_vector_memory_instruction in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  rewrite parse_exact_byte_encode in Tag. inversion Tag; subst tag tail.
  unfold parse_v128_load, parse_v128_load_packed, parse_v128_load_splat,
    parse_v128_load_zero, parse_v128_store, parse_v128_load_lane,
    parse_v128_store_lane in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb (runParser (Combinators.rand (assert_u32 ?expected) _) _ _) =
      Some _ |- _ =>
      assert (Different : actual <> expected) by
        (intro Same; subst actual; vm_compute in Unsupported; discriminate);
      rewrite (parse_subopcode_payload_wrong _ _ _ _ _ _ Range Different) in H;
      discriminate
  end.
Qed.

Lemma parse_prefix_assert_encode prefix n k rest
    (bound : List.length (prefix :: leb128.encode_unsigned k ++ rest) <= n) :
  (k <= 4294967295)%N ->
  observe_leb
    (runParser
      ((exact_byte prefix &> assert_u32 k) :
        Parser (SizedList byte) byte option N n)
      bound (mkSizedList (prefix :: leb128.encode_unsigned k ++ rest))) =
    Some (k, rest).
Proof.
  intro Range. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := prefix) (b := k)
    (tail := leb128.encode_unsigned k ++ rest).
  - apply parse_exact_byte_encode.
  - intro tb. now apply parse_assert_u32_encode.
Qed.

Lemma parse_prefix_assert_wrong prefix n expected actual rest
    (bound : List.length (prefix :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  actual <> expected ->
  observe_leb
    (runParser
      ((exact_byte prefix &> assert_u32 expected) :
        Parser (SizedList byte) byte option N n)
      bound (mkSizedList (prefix :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Different.
  destruct (observe_leb
    (runParser
      ((exact_byte prefix &> assert_u32 expected) :
        Parser (SizedList byte) byte option N n)
      bound (mkSizedList (prefix :: leb128.encode_unsigned actual ++ rest))))
    as [[value suffix]|] eqn:Parsed; [|reflexivity].
  exfalso. apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Value]]]].
  rewrite parse_exact_byte_encode in Tag. inversion Tag; subst tag tail.
  rewrite (parse_assert_u32_wrong _ _ _ _ _ Range Different) in Value.
  discriminate.
Qed.

Lemma parse_prefix_assert_payload_encode {A} prefix n k
    (p : Parser (SizedList byte) byte option A n) a payload rest
    (bound : List.length
      (prefix :: leb128.encode_unsigned k ++ payload ++ rest) <= n) :
  (k <= 4294967295)%N ->
  (forall tb : List.length (payload ++ rest) <= n,
    observe_leb (runParser p tb (mkSizedList (payload ++ rest))) =
      Some (a, rest)) ->
  observe_leb
    (runParser (exact_byte prefix &> assert_u32 k &> p) bound
      (mkSizedList (prefix :: leb128.encode_unsigned k ++ payload ++ rest))) =
    Some (a, rest).
Proof.
  intros Range Payload. unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with (a := k) (b := a)
    (tail := payload ++ rest).
  - eapply observe_map_andbind_success with (a := prefix) (b := k)
      (tail := leb128.encode_unsigned k ++ payload ++ rest).
    + apply parse_exact_byte_encode.
    + intro tb. now apply parse_assert_u32_encode.
  - exact Payload.
Qed.

Lemma parse_prefix_assert_payload_wrong {A} prefix n expected actual
    (p : Box (Parser (SizedList byte) byte option A) n) rest
    (bound : List.length
      (prefix :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  actual <> expected ->
  observe_leb
    (runParser (exact_byte prefix &> assert_u32 expected &> p) bound
      (mkSizedList (prefix :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Different. apply observe_rand_none_left.
  destruct (observe_leb
    (runParser
      ((exact_byte prefix &> assert_u32 expected) :
        Parser (SizedList byte) byte option N n)
      bound (mkSizedList (prefix :: leb128.encode_unsigned actual ++ rest))))
    as [[value suffix]|] eqn:Header; [|reflexivity].
  exfalso. apply observe_rand_inv in Header.
  destruct Header as [tag [tail [tb [Tag Value]]]].
  rewrite parse_exact_byte_encode in Tag. inversion Tag; subst tag tail.
  unfold assert_u32 in Value.
  rewrite observe_guardM_option, parse_u32_encode in Value by exact Range.
  rewrite (proj2 (N.eqb_neq _ _) Different) in Value. discriminate.
Qed.

Lemma parse_fc_tagged_u32_image subopcode
    (constructor : N -> basic_instruction) :
  List.length (leb128.encode_unsigned subopcode) = 1 ->
  (forall x, binary_of_be (constructor x) =
    xfc :: leb128.encode_unsigned subopcode ++ leb128.encode_unsigned x) ->
  (forall x, (x <= 4294967295)%N -> instruction_prefix_codec (constructor x)) ->
  instruction_image_property
    (fun n => (exact_byte xfc &> assert_u32 subopcode &>
      (constructor <$> parse_u32_as_N) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Width Bytes Codec n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Index E]]. subst be.
  pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
  pose proof (parse_u32_print_size _ _ _ _ _ Index) as Size.
  split; [now apply Codec |].
  rewrite Bytes. cbn [List.length]. rewrite List.length_app, Width.
  apply observe_consumes in Tag, Sub, Index. lia.
Qed.

Inductive table_unary_opcode := TElemDrop | TTableGrow | TTableSize | TTableFill.

Definition table_unary_subopcode kind : N :=
  match kind with
  | TElemDrop => 13 | TTableGrow => 15 | TTableSize => 16 | TTableFill => 17
  end%N.

Definition table_unary_instruction kind (x : N) : basic_instruction :=
  match kind with
  | TElemDrop => BI_elem_drop x | TTableGrow => BI_table_grow x
  | TTableSize => BI_table_size x | TTableFill => BI_table_fill x
  end.

Definition table_unary_parser kind n :
    Parser (SizedList byte) byte option basic_instruction n :=
  match kind with
  | TElemDrop => parse_elem_drop | TTableGrow => parse_table_grow
  | TTableSize => parse_table_size | TTableFill => parse_table_fill
  end.

Lemma binary_of_table_unary_instruction kind x :
  binary_of_be (table_unary_instruction kind x) =
    xfc :: leb128.encode_unsigned (table_unary_subopcode kind) ++
      leb128.encode_unsigned x.
Proof. destruct kind; reflexivity. Qed.

Lemma table_unary_parser_encode kind x rest n
    (bound : List.length
      (xfc :: leb128.encode_unsigned (table_unary_subopcode kind) ++
        leb128.encode_unsigned x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser (table_unary_parser kind n) bound
      (mkSizedList
        (xfc :: leb128.encode_unsigned (table_unary_subopcode kind) ++
          leb128.encode_unsigned x ++ rest))) =
  Some (table_unary_instruction kind x, rest).
Proof.
  intro Range. destruct kind;
    (apply parse_fc_payload_encode;
    [vm_compute; discriminate |
      intro tb; rewrite observe_map_option, parse_u32_encode by exact Range;
      reflexivity]).
Qed.

Lemma instruction_prefix_codec_table_unary kind x :
  (x <= 4294967295)%N ->
  instruction_prefix_codec (table_unary_instruction kind x).
Proof.
  intros Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_table_unary_instruction.
  cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step.
  assert (Table :
    observe_leb
      (runParser
        (@parse_table_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound
        (mkSizedList
          (xfc :: leb128.encode_unsigned (table_unary_subopcode kind) ++
            leb128.encode_unsigned x ++ rest))) =
    Some (table_unary_instruction kind x, rest)).
  { pose proof (table_unary_parser_encode kind x rest n bound Range) as Unary.
    destruct kind;
      cbv beta iota delta
        [table_unary_parser table_unary_instruction table_unary_subopcode]
      in Unary |- *;
      unfold parse_table_instruction; rewrite !observe_alt_option, Unary;
      unfold parse_table_get, parse_table_set, parse_table_init, parse_elem_drop,
        parse_table_copy, parse_table_grow, parse_table_size, parse_table_fill;
      repeat match goal with
      | |- context [observe_leb ?raw] =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (apply parse_fc_payload_wrong_opcode;
              [vm_compute; discriminate | discriminate]);
          rewrite Wrong
      end;
      reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Table. reflexivity.
Qed.

Lemma table_unary_parser_image kind :
  instruction_image_property (table_unary_parser kind).
Proof.
  destruct kind; apply parse_fc_tagged_u32_image.
  all: try (intros; reflexivity).
  - intros. exact (instruction_prefix_codec_table_unary TElemDrop _ H).
  - intros. exact (instruction_prefix_codec_table_unary TTableGrow _ H).
  - intros. exact (instruction_prefix_codec_table_unary TTableSize _ H).
  - intros. exact (instruction_prefix_codec_table_unary TTableFill _ H).
Qed.

Lemma parse_fc_two_u32_image subopcode
    (constructor : N -> N -> basic_instruction) :
  List.length (leb128.encode_unsigned subopcode) = 1 ->
  (forall x y, binary_of_be (constructor x y) =
    xfc :: leb128.encode_unsigned subopcode ++
      leb128.encode_unsigned x ++ leb128.encode_unsigned y) ->
  (forall x y, (x <= 4294967295)%N -> (y <= 4294967295)%N ->
    instruction_prefix_codec (constructor x y)) ->
  instruction_image_property
    (fun n => (exact_byte xfc &> assert_u32 subopcode &>
      ((constructor <$> parse_u32_as_N) <*> parse_u32_as_N) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Width Bytes Codec n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [y [remaining [yb [X [Y E]]]]]].
  apply observe_map_inv in X. destruct X as [x [X F]]. subst f be.
  pose proof (parse_u32_image _ _ _ _ _ X) as XR.
  pose proof (parse_u32_image _ _ _ _ _ Y) as YR.
  pose proof (parse_u32_print_size _ _ _ _ _ X) as XS.
  pose proof (parse_u32_print_size _ _ _ _ _ Y) as YS.
  split; [now apply Codec |].
  rewrite Bytes. cbn [List.length]. rewrite !List.length_app, Width.
  apply observe_consumes in Tag, Sub, X, Y. lia.
Qed.

Inductive table_binary_opcode := TTableInit | TTableCopy.

Definition table_binary_subopcode kind : N :=
  match kind with TTableInit => 12 | TTableCopy => 14 end%N.

Definition table_binary_instruction kind (x y : N) : basic_instruction :=
  match kind with
  | TTableInit => BI_table_init y x
  | TTableCopy => BI_table_copy x y
  end.

Definition table_binary_parser kind n :
    Parser (SizedList byte) byte option basic_instruction n :=
  match kind with
  | TTableInit => parse_table_init | TTableCopy => parse_table_copy
  end.

Lemma binary_of_table_binary_instruction kind x y :
  binary_of_be (table_binary_instruction kind x y) =
    xfc :: leb128.encode_unsigned (table_binary_subopcode kind) ++
      leb128.encode_unsigned x ++ leb128.encode_unsigned y.
Proof. destruct kind; reflexivity. Qed.

Lemma table_binary_parser_encode kind x y rest n
    (bound : List.length
      (xfc :: leb128.encode_unsigned (table_binary_subopcode kind) ++
        (leb128.encode_unsigned x ++ leb128.encode_unsigned y) ++ rest) <= n) :
  (x <= 4294967295)%N ->
  (y <= 4294967295)%N ->
  observe_leb
    (runParser (table_binary_parser kind n) bound
      (mkSizedList
        (xfc :: leb128.encode_unsigned (table_binary_subopcode kind) ++
          (leb128.encode_unsigned x ++ leb128.encode_unsigned y) ++ rest))) =
  Some (table_binary_instruction kind x y, rest).
Proof.
  intros X Y. destruct kind;
    (apply parse_fc_payload_encode; [vm_compute; discriminate |]).
  all: intro tb; revert tb; rewrite <- List.app_assoc; intro tb.
  - eapply observe_app_success with
      (f := fun y => BI_table_init y x) (a := y)
      (tail := leb128.encode_unsigned y ++ rest).
    + rewrite observe_map_option, parse_u32_encode by exact X. reflexivity.
    + intro yb. now apply parse_u32_encode.
  - eapply observe_app_success with
      (f := BI_table_copy x) (a := y)
      (tail := leb128.encode_unsigned y ++ rest).
    + rewrite observe_map_option, parse_u32_encode by exact X. reflexivity.
    + intro yb. now apply parse_u32_encode.
Qed.

Lemma instruction_prefix_codec_table_binary kind x y :
  (x <= 4294967295)%N ->
  (y <= 4294967295)%N ->
  instruction_prefix_codec (table_binary_instruction kind x y).
Proof.
  intros X Y [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_table_binary_instruction.
  cbn [List.app].
  rewrite <- (List.app_assoc
    (leb128.encode_unsigned (table_binary_subopcode kind))
    (leb128.encode_unsigned x ++ leb128.encode_unsigned y) rest).
  intro bound. rewrite language_fuel_step.
  assert (Table :
    observe_leb
      (runParser
        (@parse_table_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound
        (mkSizedList
          (xfc :: leb128.encode_unsigned (table_binary_subopcode kind) ++
            (leb128.encode_unsigned x ++ leb128.encode_unsigned y) ++ rest))) =
    Some (table_binary_instruction kind x y, rest)).
  { pose proof (table_binary_parser_encode kind x y rest n bound X Y) as Binary.
    destruct kind;
      cbv beta iota delta
        [table_binary_parser table_binary_instruction table_binary_subopcode]
        in Binary |- *;
      unfold parse_table_instruction; rewrite !observe_alt_option, Binary;
      unfold parse_table_get, parse_table_set, parse_table_init, parse_elem_drop,
        parse_table_copy, parse_table_grow, parse_table_size, parse_table_fill;
      repeat match goal with
      | |- context [observe_leb ?raw] =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (apply parse_fc_payload_wrong_opcode;
              [vm_compute; discriminate | discriminate]);
          rewrite Wrong
      end;
      reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Table. reflexivity.
Qed.

Lemma table_binary_parser_image kind :
  instruction_image_property (table_binary_parser kind).
Proof.
  destruct kind; apply parse_fc_two_u32_image.
  all: try (intros; reflexivity).
  - intros. exact (instruction_prefix_codec_table_binary TTableInit _ _ H H0).
  - intros. exact (instruction_prefix_codec_table_binary TTableCopy _ _ H H0).
Qed.

Lemma parse_table_instruction_image :
  instruction_image_property
    (fun n => @parse_table_instruction (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed.
  unfold parse_table_instruction in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into Parsed
  end.
  - exact (direct_index_parser_image DTableGet _ _ _ _ _ Parsed).
  - exact (direct_index_parser_image DTableSet _ _ _ _ _ Parsed).
  - exact (table_binary_parser_image TTableInit _ _ _ _ _ Parsed).
  - exact (table_unary_parser_image TElemDrop _ _ _ _ _ Parsed).
  - exact (table_binary_parser_image TTableCopy _ _ _ _ _ Parsed).
  - exact (table_unary_parser_image TTableGrow _ _ _ _ _ Parsed).
  - exact (table_unary_parser_image TTableSize _ _ _ _ _ Parsed).
  - exact (table_unary_parser_image TTableFill _ _ _ _ _ Parsed).
Qed.

Lemma parse_table_wrong_fc_opcode actual rest n
    (bound : List.length (xfc :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual < 12)%N ->
  observe_leb
    (runParser
      (@parse_table_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfc :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intro Small.
  unfold parse_table_instruction. rewrite !observe_alt_option.
  unfold parse_table_get, parse_table_set, parse_table_init, parse_elem_drop,
    parse_table_copy, parse_table_grow, parse_table_size, parse_table_fill.
  repeat match goal with
  | |- context [observe_leb ?raw] =>
      let Wrong := fresh "Wrong" in
      assert (Wrong : observe_leb raw = None) by
        (apply parse_fc_payload_wrong_opcode; lia);
      rewrite Wrong
  end.
  reflexivity.
Qed.

Lemma instruction_prefix_codec_memory_size :
  instruction_prefix_codec BI_memory_size.
Proof.
  intros [|fuel] n below rest bound; [lia |]. reflexivity.
Qed.

Lemma instruction_prefix_codec_memory_grow :
  instruction_prefix_codec BI_memory_grow.
Proof.
  intros [|fuel] n below rest bound; [lia |]. reflexivity.
Qed.

Lemma parse_memory_size_image :
  instruction_image_property
    (fun n => @parse_memory_size (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_memory_size in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [zero [Zero E]]. subst be.
  split; [exact instruction_prefix_codec_memory_size |].
  apply observe_consumes in Tag, Zero.
  change (2 <= List.length bs - List.length rest). lia.
Qed.

Lemma parse_memory_grow_image :
  instruction_image_property
    (fun n => @parse_memory_grow (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_memory_grow in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [zero [Zero E]]. subst be.
  split; [exact instruction_prefix_codec_memory_grow |].
  apply observe_consumes in Tag, Zero.
  change (2 <= List.length bs - List.length rest). lia.
Qed.

Lemma language_step_bulk_memory_lift n rec actual bytes
    (bound : List.length (xfc :: leb128.encode_unsigned actual ++ bytes) <= n)
    be rest :
  (actual < 12)%N ->
  observe_leb
    (runParser
      (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfc :: leb128.encode_unsigned actual ++ bytes))) =
    Some (be, rest) ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList (xfc :: leb128.encode_unsigned actual ++ bytes))) =
    Some (be, rest).
Proof.
  intros Small Memory.
  pose proof (parse_table_wrong_fc_opcode actual bytes n bound Small) as Table.
  cbn [language_step _be]. rewrite !observe_alt_option, Table, Memory.
  reflexivity.
Qed.

Inductive bulk_memory_opcode := BMemoryInit | BDataDrop | BMemoryCopy | BMemoryFill.

Definition bulk_memory_subopcode kind : N :=
  match kind with
  | BMemoryInit => 8 | BDataDrop => 9 | BMemoryCopy => 10 | BMemoryFill => 11
  end%N.

Definition bulk_memory_instruction kind (x : N) : basic_instruction :=
  match kind with
  | BMemoryInit => BI_memory_init x | BDataDrop => BI_data_drop x
  | BMemoryCopy => BI_memory_copy | BMemoryFill => BI_memory_fill
  end.

Definition bulk_memory_payload kind x : list byte :=
  match kind with
  | BMemoryInit => leb128.encode_unsigned x ++ x00 :: nil
  | BDataDrop => leb128.encode_unsigned x
  | BMemoryCopy => x00 :: x00 :: nil
  | BMemoryFill => x00 :: nil
  end.

Definition bulk_memory_parser kind n :
    Parser (SizedList byte) byte option basic_instruction n :=
  match kind with
  | BMemoryInit => parse_memory_init | BDataDrop => parse_data_drop
  | BMemoryCopy => parse_memory_copy | BMemoryFill => parse_memory_fill
  end.

Lemma binary_of_bulk_memory_instruction kind x :
  binary_of_be (bulk_memory_instruction kind x) =
    xfc :: leb128.encode_unsigned (bulk_memory_subopcode kind) ++
      bulk_memory_payload kind x.
Proof. destruct kind; reflexivity. Qed.

Lemma bulk_memory_parser_encode kind x rest n
    (bound : List.length
      (xfc :: leb128.encode_unsigned (bulk_memory_subopcode kind) ++
        bulk_memory_payload kind x ++ rest) <= n) :
  (x <= 4294967295)%N ->
  observe_leb
    (runParser (bulk_memory_parser kind n) bound
      (mkSizedList
        (xfc :: leb128.encode_unsigned (bulk_memory_subopcode kind) ++
          bulk_memory_payload kind x ++ rest))) =
    Some (bulk_memory_instruction kind x, rest).
Proof.
  intro Range. destruct kind;
    (apply parse_fc_payload_encode; [vm_compute; discriminate |]).
  all: cbv beta iota delta [bulk_memory_payload].
  - intro tb. change (List.length ((leb128.encode_unsigned x ++ x00 :: nil) ++
      rest) <= n) in tb.
    revert tb. rewrite <- List.app_assoc. intro tb.
    eapply observe_app_success with (f := fun _ => BI_memory_init x)
      (a := x00) (tail := x00 :: rest).
    + rewrite observe_map_option, parse_u32_encode by exact Range. reflexivity.
    + intro zb. reflexivity.
  - intro tb. rewrite observe_map_option, parse_u32_encode by exact Range.
    reflexivity.
  - intro tb. reflexivity.
  - intro tb. reflexivity.
Qed.

Lemma instruction_prefix_codec_bulk_memory kind x :
  (x <= 4294967295)%N ->
  instruction_prefix_codec (bulk_memory_instruction kind x).
Proof.
  intros Range [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_bulk_memory_instruction.
  cbn [List.app]. rewrite <- List.app_assoc. intro bound.
  rewrite language_fuel_step.
  apply language_step_bulk_memory_lift.
  - destruct kind; vm_compute; reflexivity.
  - pose proof (bulk_memory_parser_encode kind x rest n bound Range) as Bulk.
    destruct kind;
      cbv beta iota delta
        [bulk_memory_parser bulk_memory_instruction bulk_memory_subopcode]
        in Bulk |- *;
      unfold parse_memory_instruction; rewrite !observe_alt_option, Bulk;
      unfold parse_memory_init, parse_data_drop, parse_memory_copy,
        parse_memory_fill;
      repeat match goal with
      | |- context [observe_leb ?raw] =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (apply parse_fc_payload_wrong_opcode;
              [vm_compute; discriminate | discriminate]);
          rewrite Wrong
      end;
      reflexivity.
Qed.

Lemma parse_data_drop_image :
  instruction_image_property
    (fun n => @parse_data_drop (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  apply parse_fc_tagged_u32_image; try (intros; reflexivity).
  intros. exact (instruction_prefix_codec_bulk_memory BDataDrop _ H).
Qed.

Lemma parse_memory_init_image :
  instruction_image_property
    (fun n => @parse_memory_init (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_memory_init in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [zero [remaining [zb [Index [Zero E]]]]]].
  apply observe_map_inv in Index. destruct Index as [x [Index F]]. subst f be.
  pose proof (parse_u32_image _ _ _ _ _ Index) as Range.
  pose proof (parse_u32_print_size _ _ _ _ _ Index) as Size.
  split; [exact (instruction_prefix_codec_bulk_memory BMemoryInit x Range) |].
  apply observe_consumes in Tag, Sub, Index, Zero.
  change
    (S (S (List.length (leb128.encode_unsigned x ++ x00 :: nil))) <=
      List.length bs - List.length rest).
  rewrite List.length_app. cbn [List.length]. lia.
Qed.

Lemma parse_memory_copy_image :
  instruction_image_property
    (fun n => @parse_memory_copy (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_memory_copy in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_app_inv in Parsed.
  destruct Parsed as [f [zero [remaining [zb [First [Second E]]]]]].
  apply observe_map_inv in First. destruct First as [zero' [First F]].
  subst f be. split.
  - exact (instruction_prefix_codec_bulk_memory BMemoryCopy 0 ltac:(discriminate)).
  - apply observe_consumes in Tag, Sub, First, Second.
    change (4 <= List.length bs - List.length rest). lia.
Qed.

Lemma parse_memory_fill_image :
  instruction_image_property
    (fun n => @parse_memory_fill (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_memory_fill in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [zero [Zero E]].
  subst be. split.
  - exact (instruction_prefix_codec_bulk_memory BMemoryFill 0 ltac:(discriminate)).
  - apply observe_consumes in Tag, Sub, Zero.
    change (3 <= List.length bs - List.length rest). lia.
Qed.

Lemma parse_memory_instruction_image_from_vector :
  instruction_image_property
    (fun n => @parse_vector_memory_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n) ->
  instruction_image_property
    (fun n => @parse_memory_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros Vector n bs bound be rest Parsed.
  unfold parse_memory_instruction in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into Parsed
  end.
  - exact (scalar_memory_instruction_image x28 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x29 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2a I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2b I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2c I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2d I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2e I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x2f I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x30 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x31 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x32 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x33 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x34 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x35 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x36 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x37 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x38 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x39 I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x3a I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x3b I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x3c I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x3d I _ _ _ _ _ Parsed).
  - exact (scalar_memory_instruction_image x3e I _ _ _ _ _ Parsed).
  - exact (Vector _ _ _ _ _ Parsed).
  - exact (parse_memory_size_image _ _ _ _ _ Parsed).
  - exact (parse_memory_grow_image _ _ _ _ _ Parsed).
  - exact (parse_memory_init_image _ _ _ _ _ Parsed).
  - exact (parse_data_drop_image _ _ _ _ _ Parsed).
  - exact (parse_memory_copy_image _ _ _ _ _ Parsed).
  - exact (parse_memory_fill_image _ _ _ _ _ Parsed).
Qed.

Lemma parse_memory_wrong_simd_subopcode actual rest n
    (bound : List.length (xfd :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual <= 4294967295)%N ->
  vector_memory_subopcode_supported actual = false ->
  observe_leb
    (runParser
      (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfd :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intros Range Unsupported.
  pose proof (parse_vector_memory_wrong_subopcode actual rest n bound
    Range Unsupported) as Vector.
  unfold parse_memory_instruction. rewrite !observe_alt_option, Vector.
  reflexivity.
Qed.

Lemma language_step_simd_lift n rec opcode bytes
    (bound : List.length (xfd :: leb128.encode_unsigned opcode ++ bytes) <= n)
    be rest :
  (opcode <= 4294967295)%N ->
  vector_memory_subopcode_supported opcode = false ->
  opcode <> 12%N ->
  observe_leb
    (runParser
      ((exact_byte xfd &> parse_simd_instruction) :
        Parser (SizedList byte) byte option basic_instruction n)
      bound (mkSizedList (xfd :: leb128.encode_unsigned opcode ++ bytes))) =
    Some (be, rest) ->
  observe_leb
    (runParser
      (_be n (@language_step (SizedList byte) _ option _ _ _ _ _ _ n rec))
      bound (mkSizedList (xfd :: leb128.encode_unsigned opcode ++ bytes))) =
    Some (be, rest).
Proof.
  intros Range Unsupported NotConst Simd.
  pose proof (parse_memory_wrong_simd_subopcode opcode bytes n bound
    Range Unsupported) as Memory.
  assert (Const :
    observe_leb
      (runParser
        (@parse_v128_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (xfd :: leb128.encode_unsigned opcode ++ bytes))) =
    None).
  { unfold parse_v128_const.
    apply parse_prefix_assert_payload_wrong; assumption. }
  assert (Numeric :
    observe_leb
      (runParser
        (@parse_numeric_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (xfd :: leb128.encode_unsigned opcode ++ bytes))) =
    Some (be, rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const, Simd.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Memory, Numeric.
  reflexivity.
Qed.

Inductive simd_opcode_class :=
| SUnary | SBinary | STernary | STest | SShift.

Definition simd_opcode_flag kind opcode : bool :=
  match kind with
  | SUnary => opcode_is_unop opcode | SBinary => opcode_is_binop opcode
  | STernary => opcode_is_ternop opcode | STest => opcode_is_testop opcode
  | SShift => opcode_is_shiftop opcode
  end.

Definition simd_opcode_instruction kind opcode : basic_instruction :=
  match kind with
  | SUnary => BI_vunop opcode | SBinary => BI_vbinop (opcode, nil)
  | STernary => BI_vternop opcode | STest => BI_vtestop opcode
  | SShift => BI_vshiftop opcode
  end.

Lemma simd_opcode_bound kind opcode :
  simd_opcode_flag kind opcode = true -> (opcode <= 255)%N.
Proof.
  destruct kind; unfold simd_opcode_flag, opcode_is_unop, opcode_is_binop,
    opcode_is_ternop, opcode_is_testop, opcode_is_shiftop;
    intro Flag.
  all: repeat match goal with
  | H : orb _ _ = true |- _ =>
      apply Bool.orb_true_iff in H; destruct H
  | H : andb _ _ = true |- _ =>
      apply Bool.andb_true_iff in H; destruct H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  end.
  all: lia.
Qed.

Lemma simd_opcode_dispatch kind opcode :
  simd_opcode_flag kind opcode = true ->
  opcode_is_unop opcode = (match kind with SUnary => true | _ => false end) /\
  opcode_is_binop opcode = (match kind with SBinary => true | _ => false end) /\
  opcode_is_ternop opcode = (match kind with STernary => true | _ => false end) /\
  opcode_is_testop opcode = (match kind with STest => true | _ => false end) /\
  opcode_is_shiftop opcode = (match kind with SShift => true | _ => false end) /\
  vector_memory_subopcode_supported opcode = false /\
  opcode <> 12%N /\ opcode <> 13%N.
Proof.
  intro Flag. pose proof (simd_opcode_bound kind opcode Flag) as Bound.
  destruct (Byte.of_N opcode) as [b|] eqn:Byte.
  - apply Byte.to_of_N in Byte. rewrite <- Byte in Flag |- *.
    destruct kind; destruct b; vm_compute in Flag |- *; try discriminate;
      repeat split; congruence.
  - apply Byte.of_N_None_iff in Byte. lia.
Qed.

Lemma binary_of_simd_opcode_instruction kind opcode :
  binary_of_be (simd_opcode_instruction kind opcode) =
    xfd :: leb128.encode_unsigned opcode.
Proof.
  destruct kind; try reflexivity.
  unfold simd_opcode_instruction, binary_of_be, binary_of_vbinop.
  destruct (N.eqb opcode 13) eqn:Shuffle; [|reflexivity].
  apply N.eqb_eq in Shuffle. subst opcode. reflexivity.
Qed.

Lemma parse_simd_opcode_encode kind opcode rest n
    (bound : List.length (leb128.encode_unsigned opcode ++ rest) <= n) :
  simd_opcode_flag kind opcode = true ->
  observe_leb
    (runParser
      (@parse_simd_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_unsigned opcode ++ rest))) =
    Some (simd_opcode_instruction kind opcode, rest).
Proof.
  intro Flag.
  pose proof (simd_opcode_bound kind opcode Flag) as Bound.
  destruct (simd_opcode_dispatch kind opcode Flag)
    as [Unary [Binary [Ternary [Test [Shift [Unsupported [NotConst NotShuffle]]]]]]].
  unfold parse_simd_instruction, parse_simd_unop, parse_simd_binop,
    parse_simd_ternop, parse_simd_testop, parse_simd_shiftop.
  rewrite !observe_alt_option, !observe_guardM_option,
    !parse_u32_encode by lia.
  repeat match goal with
  | |- context [observe_leb ?raw] =>
      let Wrong := fresh "Wrong" in
      assert (Wrong : observe_leb raw = None) by
        (apply parse_subopcode_payload_wrong; [lia |exact NotShuffle]);
      rewrite Wrong
  end.
  rewrite Unary, Binary, Ternary, Test, Shift.
  destruct kind; reflexivity.
Qed.

Lemma instruction_prefix_codec_simd_opcode kind opcode :
  simd_opcode_flag kind opcode = true ->
  instruction_prefix_codec (simd_opcode_instruction kind opcode).
Proof.
  intros Flag [|fuel] n below rest bound; [lia |].
  pose proof (simd_opcode_bound kind opcode Flag) as Bound.
  destruct (simd_opcode_dispatch kind opcode Flag)
    as [_ [_ [_ [_ [_ [Unsupported [NotConst _]]]]]]].
  revert bound. rewrite binary_of_simd_opcode_instruction.
  cbn [List.app]. intro bound. rewrite language_fuel_step.
  apply language_step_simd_lift; [lia |exact Unsupported |exact NotConst |].
  unfold Combinators.rand, Combinators.and.
  eapply observe_map_andbind_success with
    (a := xfd) (b := simd_opcode_instruction kind opcode)
    (tail := leb128.encode_unsigned opcode ++ rest).
  - reflexivity.
  - intro tb. now apply parse_simd_opcode_encode.
Qed.

Lemma simd_opcode_guard_image kind :
  instruction_image_property
    (fun n => (exact_byte xfd &>
      guardM
        (fun opcode => if simd_opcode_flag kind opcode
          then Some (simd_opcode_instruction kind opcode) else None)
        parse_u32_as_N :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  rewrite observe_guardM_option in Parsed.
  destruct (observe_leb (runParser parse_u32_as_N tb (mkSizedList tail)))
    as [[opcode suffix]|] eqn:Number; [|discriminate].
  destruct (simd_opcode_flag kind opcode) eqn:Flag; [|discriminate].
  inversion Parsed; subst be suffix.
  pose proof (parse_u32_print_size _ _ _ _ _ Number) as Size.
  split; [now apply instruction_prefix_codec_simd_opcode |].
  rewrite binary_of_simd_opcode_instruction. cbn [List.length].
  apply observe_consumes in Tag, Number. lia.
Qed.

Definition splat_subopcode shape : N :=
  match shape with
  | VS_i VSI_8_16 => 15 | VS_i VSI_16_8 => 16
  | VS_i VSI_32_4 => 17 | VS_i VSI_64_2 => 18
  | VS_f VSF_32_4 => 19 | VS_f VSF_64_2 => 20
  end%N.

Lemma binary_of_splat_subopcode shape :
  binary_of_be (BI_splat_vec shape) =
    xfd :: leb128.encode_unsigned (splat_subopcode shape).
Proof.
  destruct shape as [i|f]; [destruct i|destruct f]; reflexivity.
Qed.

Lemma parse_simd_splat_encode shape rest n
    (bound : List.length
      (leb128.encode_unsigned (splat_subopcode shape) ++ rest) <= n) :
  observe_leb
    (runParser
      (@parse_simd_splat (SizedList byte) _ option _ _ _ _ _ _ n)
      bound
      (mkSizedList (leb128.encode_unsigned (splat_subopcode shape) ++ rest))) =
    Some (BI_splat_vec shape, rest).
Proof.
  unfold parse_simd_splat, Combinators.cmap, assert_u32.
  rewrite !observe_alt_option, !observe_map_option, !observe_guardM_option.
  rewrite !parse_u32_encode by
    (destruct shape as [i|f]; [destruct i|destruct f]; vm_compute; discriminate).
  destruct shape as [i|f]; [destruct i|destruct f]; reflexivity.
Qed.

Lemma instruction_prefix_codec_splat shape :
  instruction_prefix_codec (BI_splat_vec shape).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_splat_subopcode. cbn [List.app].
  intro bound. rewrite language_fuel_step.
  apply language_step_simd_lift.
  - destruct shape as [i|f]; [destruct i|destruct f]; vm_compute; discriminate.
  - destruct shape as [i|f]; [destruct i|destruct f]; reflexivity.
  - destruct shape as [i|f]; [destruct i|destruct f]; discriminate.
  - unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with (a := xfd)
      (b := BI_splat_vec shape)
      (tail := leb128.encode_unsigned (splat_subopcode shape) ++ rest).
    + reflexivity.
    + intro tb.
      pose proof (parse_simd_splat_encode shape rest n tb) as Splat.
      unfold parse_simd_instruction, parse_simd_unop, parse_simd_binop,
        parse_simd_ternop, parse_simd_testop, parse_simd_shiftop.
      rewrite !observe_alt_option, Splat, !observe_guardM_option.
      rewrite !parse_u32_encode by
        (destruct shape as [i|f]; [destruct i|destruct f];
          vm_compute; discriminate).
      assert (NotShuffle : splat_subopcode shape <> 13%N).
      { destruct shape as [i|f]; [destruct i|destruct f]; discriminate. }
      repeat match goal with
      | |- context [observe_leb ?raw] =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (apply parse_subopcode_payload_wrong;
              [destruct shape as [i|f]; [destruct i|destruct f];
                vm_compute; discriminate |exact NotShuffle]);
          rewrite Wrong
      end.
      destruct shape as [i|f]; [destruct i|destruct f]; reflexivity.
Qed.

Lemma parse_simd_splat_image :
  instruction_image_property
    (fun n => (exact_byte xfd &> parse_simd_splat :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed. apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  unfold parse_simd_splat in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb (runParser (Combinators.cmap _ _) _ _) = _ |- _ =>
      unfold Combinators.cmap in H; apply observe_map_inv in H;
      destruct H as [sub [Sub E]]; subst be
  end.
  all: split; [apply instruction_prefix_codec_splat |].
  all: apply observe_consumes in Tag, Sub.
  all: change (2 <= List.length bs - List.length rest); lia.
Qed.

Definition simd_lane_opcode_valid opcode : Prop :=
  match opcode with
  | x15 | x16 | x17 | x18 | x19 | x1a | x1b
  | x1c | x1d | x1e | x1f | x20 | x21 | x22 => True
  | _ => False
  end.

Definition simd_lane_instruction opcode lane : basic_instruction :=
  match opcode with
  | x15 => BI_extract_vec (VS_i VSI_8_16) (Some SX_S) lane
  | x16 => BI_extract_vec (VS_i VSI_8_16) (Some SX_U) lane
  | x17 => BI_replace_vec (VS_i VSI_8_16) lane
  | x18 => BI_extract_vec (VS_i VSI_16_8) (Some SX_S) lane
  | x19 => BI_extract_vec (VS_i VSI_16_8) (Some SX_U) lane
  | x1a => BI_replace_vec (VS_i VSI_16_8) lane
  | x1b => BI_extract_vec (VS_i VSI_32_4) None lane
  | x1c => BI_replace_vec (VS_i VSI_32_4) lane
  | x1d => BI_extract_vec (VS_i VSI_64_2) None lane
  | x1e => BI_replace_vec (VS_i VSI_64_2) lane
  | x1f => BI_extract_vec (VS_f VSF_32_4) None lane
  | x20 => BI_replace_vec (VS_f VSF_32_4) lane
  | x21 => BI_extract_vec (VS_f VSF_64_2) None lane
  | x22 => BI_replace_vec (VS_f VSF_64_2) lane
  | _ => BI_unreachable
  end.

Lemma binary_of_simd_lane_instruction opcode lane :
  simd_lane_opcode_valid opcode ->
  binary_of_be (simd_lane_instruction opcode (Byte.to_N lane)) =
    xfd :: leb128.encode_unsigned (Byte.to_N opcode) ++ lane :: nil.
Proof.
  intro Valid. destruct opcode; try contradiction;
    cbv beta iota zeta delta [simd_lane_instruction binary_of_be
      binary_of_extract_vec binary_of_replace_vec];
    rewrite binary_of_laneidx_byte; reflexivity.
Qed.

Lemma parse_extract_replace_lane_encode opcode lane rest n
    (bound : List.length
      (leb128.encode_unsigned (Byte.to_N opcode) ++ lane :: rest) <= n) :
  simd_lane_opcode_valid opcode ->
  observe_leb
    (runParser
      (@parse_extract_replace_lane (SizedList byte) _ option _ _ _ _ _ _ n)
      bound
      (mkSizedList (leb128.encode_unsigned (Byte.to_N opcode) ++ lane :: rest))) =
    Some (simd_lane_instruction opcode (Byte.to_N lane), rest).
Proof.
  intro Valid.
  assert (Small : (Byte.to_N opcode < 128)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  revert bound. rewrite (encode_unsigned_small_byte opcode Small).
  cbn [List.app]. intro bound.
  assert (Selected :
    observe_leb
      (runParser
        ((assert_u32 (Byte.to_N opcode) &>
          (simd_lane_instruction opcode <$> parse_laneidx)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound (mkSizedList (opcode :: lane :: rest))) =
    Some (simd_lane_instruction opcode (Byte.to_N lane), rest)).
  { apply parse_byte_subopcode_continuation; [exact Small |].
    intro tb. rewrite observe_map_option.
    change (option_map
      (fun '(x, rest) => (simd_lane_instruction opcode x, rest))
      (Some (Byte.to_N lane, rest)) =
      Some (simd_lane_instruction opcode (Byte.to_N lane), rest)).
    reflexivity. }
  destruct opcode; try contradiction.
  all: cbv beta iota delta [simd_lane_instruction Byte.to_N] in Selected |- *.
  all: unfold parse_extract_replace_lane; rewrite !observe_alt_option.
  all: match goal with
  | |- context [observe_leb ?raw] =>
      lazymatch raw with
      | runParser (Combinators.rand (assert_u32 ?expected) _) _
          (mkSizedList (?first_byte :: _)) =>
          let actual := eval vm_compute in (Byte.to_N first_byte) in
          constr_eq expected actual;
          lazymatch type of Selected with
          | _ = ?rhs =>
              assert (Actual : observe_leb raw = rhs) by exact Selected;
              rewrite Actual
          end
      end
  end.
  all: repeat match goal with
  | |- context [observe_leb ?raw] =>
      let Wrong := fresh "Wrong" in
      assert (Wrong : observe_leb raw = None) by
        (apply parse_byte_subopcode_payload_wrong;
          [vm_compute; reflexivity | discriminate]);
      rewrite Wrong
  end.
  all: reflexivity.
Qed.

Lemma instruction_prefix_codec_simd_lane opcode lane :
  simd_lane_opcode_valid opcode ->
  instruction_prefix_codec (simd_lane_instruction opcode (Byte.to_N lane)).
Proof.
  intros Valid [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_simd_lane_instruction by exact Valid.
  cbn [List.app]. rewrite <- List.app_assoc. cbn [List.app]. intro bound.
  rewrite language_fuel_step.
  apply language_step_simd_lift.
  - destruct opcode; try contradiction; vm_compute; discriminate.
  - destruct opcode; try contradiction; reflexivity.
  - destruct opcode; try contradiction; discriminate.
  - unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with (a := xfd)
      (b := simd_lane_instruction opcode (Byte.to_N lane))
      (tail := leb128.encode_unsigned (Byte.to_N opcode) ++ lane :: rest).
    + reflexivity.
    + intro tb.
      pose proof (parse_extract_replace_lane_encode opcode lane rest n tb Valid)
        as Lane.
      unfold parse_simd_instruction, parse_simd_unop, parse_simd_binop,
        parse_simd_ternop, parse_simd_testop, parse_simd_shiftop,
        parse_simd_splat, Combinators.cmap.
      rewrite !observe_alt_option, Lane, !observe_map_option,
        !observe_guardM_option.
      rewrite !parse_u32_encode by
        (destruct opcode; try contradiction; vm_compute; discriminate).
      destruct opcode; try contradiction.
      all: repeat match goal with
      | |- context [observe_leb ?raw] =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (first [apply parse_subopcode_payload_wrong |
              apply parse_assert_u32_wrong];
              [vm_compute; discriminate | discriminate]);
          rewrite Wrong
      end.
      all: reflexivity.
Qed.

Lemma simd_lane_instruction_image opcode :
  simd_lane_opcode_valid opcode ->
  instruction_image_property
    (fun n => (exact_byte xfd &>
      (assert_u32 (Byte.to_N opcode) &>
        (simd_lane_instruction opcode <$> parse_laneidx)) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Valid n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [middle [mb [Sub Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [lane [Lane E]].
  subst be. unfold parse_laneidx in Lane. apply observe_map_inv in Lane.
  destruct Lane as [b [Byte E]]. subst lane.
  split; [now apply instruction_prefix_codec_simd_lane |].
  rewrite binary_of_simd_lane_instruction by exact Valid.
  assert (Small : (Byte.to_N opcode < 128)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  rewrite (encode_unsigned_small_byte opcode Small).
  cbn [List.length List.app].
  apply observe_consumes in Tag, Sub, Byte. lia.
Qed.

Lemma parse_extract_replace_lane_image :
  instruction_image_property
    (fun n => (exact_byte xfd &> parse_extract_replace_lane :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed. apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  unfold parse_extract_replace_lane in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb (runParser (Combinators.rand (assert_u32 ?subopcode) _) _ _) =
      Some _ |- _ =>
      let encoded := eval vm_compute in (Byte.of_N subopcode) in
      lazymatch encoded with
      | Some ?opcode =>
          eapply (simd_lane_instruction_image opcode I n bs bound be rest);
          eapply observe_rand_reconstruct; [exact Tag |exact H]
      end
  end.
Qed.

Lemma parse_any_byte_encode b rest n (bound : List.length (b :: rest) <= n) :
  observe_leb
    (runParser
      (anyTok : Parser (SizedList byte) byte option byte n)
      bound (mkSizedList (b :: rest))) = Some (b, rest).
Proof. reflexivity. Qed.

Lemma parse_raw_bytes_encode count bytes rest n
    (bound : List.length (bytes ++ rest) <= n) :
  List.length bytes = Pos.to_nat count ->
  observe_leb
    (runParser
      (parse_vec_aux_positive
        (anyTok : Parser (SizedList byte) byte option byte n) count)
      bound (mkSizedList (bytes ++ rest))) = Some (bytes, rest).
Proof.
  intro Count.
  pose proof (parse_vec_positive_encode
    (anyTok : Parser (SizedList byte) byte option byte n)
    (fun b => b :: nil) (fun _ => True) ltac:(intros; apply parse_any_byte_encode)
    count bytes rest) as Codec.
  rewrite encoded_byte_list in Codec.
  apply Codec; [apply List.Forall_forall; auto |exact Count].
Qed.

Lemma parse_raw_bytes_image count n bs (bound : List.length bs <= n) bytes rest :
  observe_leb
    (runParser
      (parse_vec_aux_positive
        (anyTok : Parser (SizedList byte) byte option byte n) count)
      bound (mkSizedList bs)) = Some (bytes, rest) ->
  List.length bytes = Pos.to_nat count /\
  List.length bytes <= List.length bs - List.length rest.
Proof.
  intro Parsed.
  pose proof (parse_vec_positive_image
    (anyTok : Parser (SizedList byte) byte option byte n)
    (fun _ => True) ltac:(intros; exact I) _ _ _ _ _ Parsed) as Image.
  pose proof (parse_vec_positive_print_size
    (anyTok : Parser (SizedList byte) byte option byte n)
    (fun b => b :: nil)
    ltac:(intros input ib b leftover R; apply observe_consumes in R;
      cbn [List.length]; lia) _ _ _ _ _ Parsed) as Size.
  rewrite encoded_byte_list in Size.
  split; [exact (proj2 Image) |exact Size].
Qed.

Lemma parse_16_raw_bytes_encode bytes rest n
    (bound : List.length (bytes ++ rest) <= n) :
  List.length bytes = 16 ->
  observe_leb
    (runParser
      (@parse_vec_aux (SizedList byte) option _ _ _ _ _ _ byte n anyTok 16%N)
      bound (mkSizedList (bytes ++ rest))) = Some (bytes, rest).
Proof.
  apply (parse_raw_bytes_encode 16%positive).
Qed.

Lemma parse_16_raw_bytes_image n bs (bound : List.length bs <= n) bytes rest :
  observe_leb
    (runParser
      (@parse_vec_aux (SizedList byte) option _ _ _ _ _ _ byte n anyTok 16%N)
      bound (mkSizedList bs)) = Some (bytes, rest) ->
  List.length bytes = 16 /\ List.length bytes <=
    List.length bs - List.length rest.
Proof.
  apply (parse_raw_bytes_image 16%positive).
Qed.

Lemma binary_of_shuffle_bytes bs :
  binary_of_vbinop (13%N, List.map Byte.to_N bs) =
  xfd :: x0d :: bs.
Proof.
  change (xfd :: x0d ::
    List.concat (List.map binary_of_laneidx (List.map Byte.to_N bs)) =
    xfd :: x0d :: bs).
  f_equal. f_equal.
  induction bs as [|b bs IH]; [reflexivity |].
  cbn [List.map List.concat].
  rewrite binary_of_laneidx_byte. simpl. now rewrite IH.
Qed.

Lemma parse_simd_shuffle_encode bytes rest n
    (bound : List.length (leb128.encode_unsigned 13 ++ bytes ++ rest) <= n) :
  List.length bytes = 16 ->
  observe_leb
    (runParser
      (@parse_simd_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (leb128.encode_unsigned 13 ++ bytes ++ rest))) =
    Some (BI_vbinop (13%N, List.map Byte.to_N bytes), rest).
Proof.
  intro Count.
  assert (Shuffle :
    observe_leb
      (runParser
        ((assert_u32 13%N &>
          ((fun bytes => BI_vbinop (13%N, List.map Byte.to_N bytes)) <$>
            parse_vec_aux anyTok 16%N)) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound (mkSizedList (leb128.encode_unsigned 13 ++ bytes ++ rest))) =
    Some (BI_vbinop (13%N, List.map Byte.to_N bytes), rest)).
  { apply parse_subopcode_payload_encode; [discriminate |].
    intro tb. rewrite observe_map_option, parse_16_raw_bytes_encode by exact Count.
    reflexivity. }
  assert (Binary :
    observe_leb
      (runParser
        (@parse_simd_binop (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (leb128.encode_unsigned 13 ++ bytes ++ rest))) =
    Some (BI_vbinop (13%N, List.map Byte.to_N bytes), rest)).
  { unfold parse_simd_binop. rewrite observe_alt_option, Shuffle. reflexivity. }
  unfold parse_simd_instruction. rewrite !observe_alt_option, Binary.
  unfold parse_simd_unop.
  rewrite observe_guardM_option, parse_u32_encode by discriminate.
  reflexivity.
Qed.

Lemma instruction_prefix_codec_shuffle bytes :
  List.length bytes = 16 ->
  instruction_prefix_codec (BI_vbinop (13%N, List.map Byte.to_N bytes)).
Proof.
  intros Count [|fuel] n below rest bound; [lia |].
  change (List.length
    (binary_of_vbinop (13%N, List.map Byte.to_N bytes) ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList (binary_of_vbinop (13%N, List.map Byte.to_N bytes) ++ rest))) =
    Some (BI_vbinop (13%N, List.map Byte.to_N bytes), rest)).
  revert bound. rewrite binary_of_shuffle_bytes. cbn [List.app]. intro bound.
  rewrite language_fuel_step.
  apply language_step_simd_lift with (opcode := 13%N).
  - discriminate.
  - reflexivity.
  - discriminate.
  - unfold Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := xfd) (b := BI_vbinop (13%N, List.map Byte.to_N bytes))
      (tail := leb128.encode_unsigned 13 ++ bytes ++ rest).
    + reflexivity.
    + intro tb. now apply parse_simd_shuffle_encode.
Qed.

Lemma simd_shuffle_instruction_image :
  instruction_image_property
    (fun n => (exact_byte xfd &>
      (assert_u32 13%N &>
        ((fun bytes => BI_vbinop (13%N, List.map Byte.to_N bytes)) <$>
          parse_vec_aux anyTok 16%N)) :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [middle [mb [Sub Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [bytes [Bytes E]].
  subst be.
  pose proof (parse_16_raw_bytes_image _ _ _ _ _ Bytes) as [Count Size].
  split; [now apply instruction_prefix_codec_shuffle |].
  change
    (List.length (binary_of_vbinop (13%N, List.map Byte.to_N bytes)) <=
      List.length bs - List.length rest).
  rewrite binary_of_shuffle_bytes. cbn [List.length].
  apply observe_consumes in Tag, Sub, Bytes. lia.
Qed.

Lemma parse_simd_binop_image :
  instruction_image_property
    (fun n => (exact_byte xfd &> parse_simd_binop :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed. apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  unfold parse_simd_binop in Parsed. apply observe_alt_inv in Parsed.
  destruct Parsed as [Shuffle|Binary].
  - eapply simd_shuffle_instruction_image.
    eapply observe_rand_reconstruct; [exact Tag |exact Shuffle].
  - eapply (simd_opcode_guard_image SBinary).
    eapply observe_rand_reconstruct; [exact Tag |exact Binary].
Qed.

Lemma parse_simd_instruction_image :
  instruction_image_property
    (fun n => (exact_byte xfd &> parse_simd_instruction :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros n bs bound be rest Parsed. apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  unfold parse_simd_instruction in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: match goal with
  | H : observe_leb (runParser ?p _ _) = Some _ |- _ =>
      first [constr_eq H Tag; fail 1 | rename H into Parsed]
  end.
  - eapply (simd_opcode_guard_image SUnary).
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply parse_simd_binop_image.
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply (simd_opcode_guard_image STernary).
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply (simd_opcode_guard_image STest).
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply (simd_opcode_guard_image SShift).
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply parse_simd_splat_image.
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
  - eapply parse_extract_replace_lane_image.
    eapply observe_rand_reconstruct; [exact Tag |exact Parsed].
Qed.

Lemma parse_i32_print_size n bs (bound : List.length bs <= n) x rest :
  observe_leb
    (runParser
      (@parse_s32 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (x, rest) ->
  List.length (binary_of_i32 x) <= List.length bs - List.length rest.
Proof.
  rewrite parse_s32_observe.
  destruct (read_signed bs) as [[z suffix]|] eqn:Read; [|discriminate].
  destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 5);
    [|discriminate].
  destruct (andb (Z.leb z 2147483647) (Z.leb (-2147483648) z)) eqn:Fits;
    [|discriminate].
  intro E. inversion E; subst x suffix.
  apply Bool.andb_true_iff in Fits. destruct Fits as [Upper Lower].
  apply Z.leb_le in Upper, Lower.
  unfold binary_of_i32.
  rewrite Wasm_int.Int32.signed_repr by (change (-2147483648 <= z <= 2147483647)%Z;
    lia).
  now apply read_signed_print_size.
Qed.

Lemma parse_i64_print_size n bs (bound : List.length bs <= n) x rest :
  observe_leb
    (runParser
      (@parse_s64 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (x, rest) ->
  List.length (binary_of_i64 x) <= List.length bs - List.length rest.
Proof.
  rewrite parse_s64_observe.
  destruct (read_signed bs) as [[z suffix]|] eqn:Read; [|discriminate].
  destruct (N.leb (N.of_nat (List.length bs - List.length suffix)) 10);
    [|discriminate].
  destruct (andb (Z.leb z 9223372036854775807) (Z.leb (-9223372036854775808) z))
    eqn:Fits; [|discriminate].
  intro E. inversion E; subst x suffix.
  apply Bool.andb_true_iff in Fits. destruct Fits as [Upper Lower].
  apply Z.leb_le in Upper, Lower.
  unfold binary_of_i64.
  rewrite Wasm_int.Int64.signed_repr by
    (change (-9223372036854775808 <= z <= 9223372036854775807)%Z; lia).
  now apply read_signed_print_size.
Qed.

Lemma instruction_prefix_codec_i32_const x :
  instruction_prefix_codec (BI_const_num (VAL_int32 x)).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  change (List.length (x41 :: binary_of_i32 x ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList (x41 :: binary_of_i32 x ++ rest))) =
    Some (BI_const_num (VAL_int32 x), rest)).
  rewrite language_fuel_step.
  assert (Const :
    observe_leb
      (runParser (@parse_i32_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (x41 :: binary_of_i32 x ++ rest))) =
    Some (BI_const_num (VAL_int32 x), rest)).
  { unfold parse_i32_const, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x41) (b := BI_const_num (VAL_int32 x)) (tail := binary_of_i32 x ++ rest).
    - reflexivity.
    - intro tb. rewrite observe_map_option. unfold binary_of_i32.
      pose proof (parse_s32_encode (Wasm_int.Int32.signed x) rest n tb
        (Wasm_int.Int32.signed_range x)) as Signed.
      rewrite Wasm_int.Int32.repr_signed in Signed.
      match goal with
      | |- context [observe_leb ?raw] =>
          assert (Actual : observe_leb raw = Some (x, rest)) by exact Signed;
          rewrite Actual; reflexivity
      end. }
  assert (Numeric :
    observe_leb
      (runParser (@parse_numeric_instruction (SizedList byte) _ option
        _ _ _ _ _ _ n) bound (mkSizedList (x41 :: binary_of_i32 x ++ rest))) =
    Some (BI_const_num (VAL_int32 x), rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Numeric. reflexivity.
Qed.

Lemma instruction_prefix_codec_i64_const x :
  instruction_prefix_codec (BI_const_num (VAL_int64 x)).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  change (List.length (x42 :: binary_of_i64 x ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList (x42 :: binary_of_i64 x ++ rest))) =
    Some (BI_const_num (VAL_int64 x), rest)).
  rewrite language_fuel_step.
  assert (Const :
    observe_leb
      (runParser (@parse_i64_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (x42 :: binary_of_i64 x ++ rest))) =
    Some (BI_const_num (VAL_int64 x), rest)).
  { unfold parse_i64_const, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x42) (b := BI_const_num (VAL_int64 x)) (tail := binary_of_i64 x ++ rest).
    - reflexivity.
    - intro tb. rewrite observe_map_option. unfold binary_of_i64.
      pose proof (parse_s64_encode (Wasm_int.Int64.signed x) rest n tb
        (Wasm_int.Int64.signed_range x)) as Signed.
      rewrite Wasm_int.Int64.repr_signed in Signed.
      match goal with
      | |- context [observe_leb ?raw] =>
          assert (Actual : observe_leb raw = Some (x, rest)) by exact Signed;
          rewrite Actual; reflexivity
      end. }
  assert (Numeric :
    observe_leb
      (runParser (@parse_numeric_instruction (SizedList byte) _ option
        _ _ _ _ _ _ n) bound (mkSizedList (x42 :: binary_of_i64 x ++ rest))) =
    Some (BI_const_num (VAL_int64 x), rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Numeric. reflexivity.
Qed.

Lemma parse_i32_const_image :
  instruction_image_property
    (fun n => @parse_i32_const (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_i32_const in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Number E]]. subst be.
  pose proof (parse_i32_print_size _ _ _ _ _ Number) as Size.
  split; [apply instruction_prefix_codec_i32_const |].
  apply observe_consumes in Tag, Number.
  change (S (List.length (binary_of_i32 x)) <=
    List.length bs - List.length rest). lia.
Qed.

Lemma parse_i64_const_image :
  instruction_image_property
    (fun n => @parse_i64_const (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_i64_const in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Number E]]. subst be.
  pose proof (parse_i64_print_size _ _ _ _ _ Number) as Size.
  split; [apply instruction_prefix_codec_i64_const |].
  apply observe_consumes in Tag, Number.
  change (S (List.length (binary_of_i64 x)) <=
    List.length bs - List.length rest). lia.
Qed.

Lemma binary_of_v128_parsed_bytes bytes :
  binary_of_be
    (BI_const_vec (VAL_vec128 (List.map compcert_byte_of_byte bytes))) =
    xfd :: x0c :: bytes.
Proof.
  change (xfd :: x0c ::
    List.map byte_of_compcert_byte (List.map compcert_byte_of_byte bytes) =
    xfd :: x0c :: bytes).
  f_equal. f_equal.
  induction bytes as [|b bytes IH]; [reflexivity |].
  cbn [List.map]. rewrite coq_byte_roundtrip, IH. reflexivity.
Qed.

Lemma instruction_prefix_codec_v128_const bytes :
  List.length bytes = 16 ->
  instruction_prefix_codec
    (BI_const_vec (VAL_vec128 (List.map compcert_byte_of_byte bytes))).
Proof.
  intros Count [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_v128_parsed_bytes. cbn [List.app]. intro bound.
  rewrite language_fuel_step.
  assert (Const :
    observe_leb
      (runParser (@parse_v128_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (xfd :: x0c :: bytes ++ rest))) =
    Some (BI_const_vec (VAL_vec128 (List.map compcert_byte_of_byte bytes)), rest)).
  { unfold parse_v128_const.
    apply parse_prefix_assert_payload_encode with (k := 12%N) (payload := bytes);
      [discriminate |].
    intro tb. unfold parse_16bytes.
    rewrite !observe_map_option, parse_16_raw_bytes_encode by exact Count.
    reflexivity. }
  assert (Numeric :
    observe_leb
      (runParser
        (@parse_numeric_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (xfd :: x0c :: bytes ++ rest))) =
    Some (BI_const_vec (VAL_vec128 (List.map compcert_byte_of_byte bytes)), rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const.
    reflexivity. }
  pose proof (parse_memory_wrong_simd_subopcode 12 (bytes ++ rest) n bound
    ltac:(discriminate) eq_refl) as Memory.
  cbn [language_step _be]. rewrite !observe_alt_option, Numeric.
  match goal with
  | |- context [observe_leb ?raw] =>
      assert (ActualMemory : observe_leb raw = None) by exact Memory;
      rewrite ActualMemory; reflexivity
  end.
Qed.

Lemma parse_v128_const_image :
  instruction_image_property
    (fun n => @parse_v128_const (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_v128_const in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [sub [tail [tb [Header Parsed]]]].
  apply observe_rand_inv in Header.
  destruct Header as [tag [middle [mb [Tag Sub]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [v [Vector E]].
  subst be. unfold parse_16bytes in Vector. apply observe_map_inv in Vector.
  destruct Vector as [bytes [Bytes E]]. subst v.
  pose proof (parse_16_raw_bytes_image _ _ _ _ _ Bytes) as [Count Size].
  split; [now apply instruction_prefix_codec_v128_const |].
  rewrite binary_of_v128_parsed_bytes. cbn [List.length].
  apply observe_consumes in Tag, Sub, Bytes. lia.
Qed.

Lemma parse_memory_wrong_fc_opcode actual rest n
    (bound : List.length (xfc :: leb128.encode_unsigned actual ++ rest) <= n) :
  (actual < 8)%N ->
  observe_leb
    (runParser
      (@parse_memory_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (xfc :: leb128.encode_unsigned actual ++ rest))) = None.
Proof.
  intro Small. unfold parse_memory_instruction. rewrite !observe_alt_option.
  unfold parse_memory_init, parse_data_drop, parse_memory_copy, parse_memory_fill.
  repeat match goal with
  | |- context [observe_leb ?raw] =>
      let Wrong := fresh "Wrong" in
      assert (Wrong : observe_leb raw = None) by
        (apply parse_fc_payload_wrong_opcode; lia);
      rewrite Wrong
  end.
  reflexivity.
Qed.

Definition saturating_opcode_valid opcode : Prop :=
  match opcode with
  | x00 | x01 | x02 | x03 | x04 | x05 | x06 | x07 => True
  | _ => False
  end.

Definition saturating_instruction opcode : basic_instruction :=
  match opcode with
  | x00 => BI_cvtop T_i32 CVO_trunc_sat T_f32 (Some SX_S)
  | x01 => BI_cvtop T_i32 CVO_trunc_sat T_f32 (Some SX_U)
  | x02 => BI_cvtop T_i32 CVO_trunc_sat T_f64 (Some SX_S)
  | x03 => BI_cvtop T_i32 CVO_trunc_sat T_f64 (Some SX_U)
  | x04 => BI_cvtop T_i64 CVO_trunc_sat T_f32 (Some SX_S)
  | x05 => BI_cvtop T_i64 CVO_trunc_sat T_f32 (Some SX_U)
  | x06 => BI_cvtop T_i64 CVO_trunc_sat T_f64 (Some SX_S)
  | x07 => BI_cvtop T_i64 CVO_trunc_sat T_f64 (Some SX_U)
  | _ => BI_unreachable
  end.

Lemma binary_of_saturating_instruction opcode :
  saturating_opcode_valid opcode ->
  binary_of_be (saturating_instruction opcode) =
    xfc :: leb128.encode_unsigned (Byte.to_N opcode).
Proof. destruct opcode; try contradiction; reflexivity. Qed.

Lemma parse_numeric_saturating_encode opcode rest n
    (bound : List.length
      (xfc :: leb128.encode_unsigned (Byte.to_N opcode) ++ rest) <= n) :
  saturating_opcode_valid opcode ->
  observe_leb
    (runParser
      (@parse_numeric_instruction (SizedList byte) _ option _ _ _ _ _ _ n)
      bound
      (mkSizedList (xfc :: leb128.encode_unsigned (Byte.to_N opcode) ++ rest))) =
    Some (saturating_instruction opcode, rest).
Proof.
  intro Valid.
  assert (Selected :
    observe_leb
      (runParser
        (((exact_byte xfc &> assert_u32 (Byte.to_N opcode)) $>
          saturating_instruction opcode) :
          Parser (SizedList byte) byte option basic_instruction n)
        bound
        (mkSizedList (xfc :: leb128.encode_unsigned (Byte.to_N opcode) ++ rest))) =
    Some (saturating_instruction opcode, rest)).
  { unfold Combinators.cmap.
    rewrite observe_map_option, parse_prefix_assert_encode by
      (destruct opcode; try contradiction; vm_compute; discriminate).
    reflexivity. }
  unfold parse_numeric_instruction. rewrite !observe_alt_option.
  destruct opcode; try contradiction.
  all: cbv beta iota delta
    [saturating_instruction Byte.to_N Combinators.cmap] in Selected |- *.
  all: lazymatch type of Selected with
  | _ = ?rhs =>
      match goal with
      | |- context [observe_leb ?raw] =>
          lazymatch raw with
          | runParser
              (Combinators.map _ (Combinators.rand (exact_byte xfc) _)) _ _ =>
              assert (Actual : observe_leb raw = rhs) by exact Selected;
              rewrite Actual
          end
      end
  end.
  all: repeat match goal with
  | |- context [observe_leb ?raw] =>
      lazymatch raw with
      | runParser
          (Combinators.map _ (Combinators.rand (exact_byte xfc) _)) _ _ =>
          let Wrong := fresh "Wrong" in
          assert (Wrong : observe_leb raw = None) by
            (apply observe_map_none; apply parse_prefix_assert_wrong;
              [vm_compute; discriminate | discriminate]);
          rewrite Wrong
      end
  end.
  all: reflexivity.
Qed.

Lemma instruction_prefix_codec_saturating opcode :
  saturating_opcode_valid opcode ->
  instruction_prefix_codec (saturating_instruction opcode).
Proof.
  intros Valid [|fuel] n below rest bound; [lia |].
  revert bound. rewrite binary_of_saturating_instruction by exact Valid.
  cbn [List.app]. intro bound. rewrite language_fuel_step.
  assert (Small : (Byte.to_N opcode < 8)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  pose proof (parse_memory_wrong_fc_opcode (Byte.to_N opcode) rest n bound Small)
    as Memory.
  pose proof (parse_table_wrong_fc_opcode (Byte.to_N opcode) rest n bound
    ltac:(lia)) as Table.
  pose proof (parse_numeric_saturating_encode opcode rest n bound Valid) as Numeric.
  cbn [language_step _be]. rewrite !observe_alt_option, Table, Memory, Numeric.
  reflexivity.
Qed.

Lemma saturating_instruction_image opcode :
  saturating_opcode_valid opcode ->
  instruction_image_property
    (fun n => ((exact_byte xfc &> assert_u32 (Byte.to_N opcode)) $>
      saturating_instruction opcode :
      Parser (SizedList byte) byte option basic_instruction n)).
Proof.
  intros Valid n bs bound be rest Parsed.
  apply observe_map_inv in Parsed. destruct Parsed as [sub [Header E]]. subst be.
  apply observe_rand_inv in Header.
  destruct Header as [tag [tail [tb [Tag Sub]]]].
  split; [now apply instruction_prefix_codec_saturating |].
  rewrite binary_of_saturating_instruction by exact Valid.
  assert (Small : (Byte.to_N opcode < 128)%N).
  { destruct opcode; try contradiction; vm_compute; reflexivity. }
  rewrite (encode_unsigned_small_byte opcode Small).
  cbn [List.length]. apply observe_consumes in Tag, Sub. lia.
Qed.

Lemma compcert_bytes_roundtrip encoded :
  List.map compcert_byte_of_byte (List.map byte_of_compcert_byte encoded) = encoded.
Proof.
  induction encoded as [|b encoded IH]; [reflexivity |].
  cbn [List.map]. rewrite compcert_byte_roundtrip, IH. reflexivity.
Qed.

Lemma binary_of_f32_length x : List.length (binary_of_f32 x) = 4.
Proof.
  unfold binary_of_f32, serialise_f32.
  now rewrite List.length_map, Memdata.encode_int_length.
Qed.

Lemma binary_of_f64_length x : List.length (binary_of_f64 x) = 8.
Proof.
  unfold binary_of_f64, serialise_f64.
  now rewrite List.length_map, Memdata.encode_int_length.
Qed.

Lemma parse_f32_encode x rest n
    (bound : List.length (binary_of_f32 x ++ rest) <= n) :
  observe_leb
    (runParser
      (@parse_f32 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_f32 x ++ rest))) = Some (x, rest).
Proof.
  unfold parse_f32. rewrite observe_map_option.
  match goal with
  | |- context [observe_leb ?raw] =>
      assert (Raw : observe_leb raw = Some (binary_of_f32 x, rest)) by
        (apply (parse_raw_bytes_encode 4%positive); apply binary_of_f32_length);
      rewrite Raw
  end.
  cbn [option_map].
  unfold binary_of_f32, serialise_f32.
  rewrite compcert_bytes_roundtrip, Memdata.decode_encode_int_4.
  change (Some (Floats.Float32.of_bits (Floats.Float32.to_bits x), rest) =
    Some (x, rest)).
  now rewrite Floats.Float32.of_to_bits.
Qed.

Lemma parse_f64_encode x rest n
    (bound : List.length (binary_of_f64 x ++ rest) <= n) :
  observe_leb
    (runParser
      (@parse_f64 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_f64 x ++ rest))) = Some (x, rest).
Proof.
  unfold parse_f64. rewrite observe_map_option.
  match goal with
  | |- context [observe_leb ?raw] =>
      assert (Raw : observe_leb raw = Some (binary_of_f64 x, rest)) by
        (apply (parse_raw_bytes_encode 8%positive); apply binary_of_f64_length);
      rewrite Raw
  end.
  cbn [option_map].
  unfold binary_of_f64, serialise_f64.
  rewrite compcert_bytes_roundtrip, Memdata.decode_encode_int_8.
  change (Some (Floats.Float.of_bits (Floats.Float.to_bits x), rest) =
    Some (x, rest)).
  now rewrite Floats.Float.of_to_bits.
Qed.

Lemma parse_f32_print_size n bs (bound : List.length bs <= n) x rest :
  observe_leb
    (runParser
      (@parse_f32 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (x, rest) ->
  List.length (binary_of_f32 x) <= List.length bs - List.length rest.
Proof.
  unfold parse_f32. intro Parsed. apply observe_map_inv in Parsed.
  destruct Parsed as [bytes [Bytes E]].
  apply (parse_raw_bytes_image 4%positive) in Bytes.
  rewrite binary_of_f32_length. destruct Bytes as [Count Size]. lia.
Qed.

Lemma parse_f64_print_size n bs (bound : List.length bs <= n) x rest :
  observe_leb
    (runParser
      (@parse_f64 (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (x, rest) ->
  List.length (binary_of_f64 x) <= List.length bs - List.length rest.
Proof.
  unfold parse_f64. intro Parsed. apply observe_map_inv in Parsed.
  destruct Parsed as [bytes [Bytes E]].
  apply (parse_raw_bytes_image 8%positive) in Bytes.
  rewrite binary_of_f64_length. destruct Bytes as [Count Size]. lia.
Qed.

Lemma instruction_prefix_codec_f32_const x :
  instruction_prefix_codec (BI_const_num (VAL_float32 x)).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  change (List.length (x43 :: binary_of_f32 x ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList (x43 :: binary_of_f32 x ++ rest))) =
    Some (BI_const_num (VAL_float32 x), rest)).
  rewrite language_fuel_step.
  assert (Const :
    observe_leb
      (runParser (@parse_f32_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (x43 :: binary_of_f32 x ++ rest))) =
    Some (BI_const_num (VAL_float32 x), rest)).
  { unfold parse_f32_const, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x43) (b := BI_const_num (VAL_float32 x)) (tail := binary_of_f32 x ++ rest).
    - reflexivity.
    - intro tb. rewrite observe_map_option, parse_f32_encode. reflexivity. }
  assert (Numeric :
    observe_leb
      (runParser (@parse_numeric_instruction (SizedList byte) _ option
        _ _ _ _ _ _ n) bound (mkSizedList (x43 :: binary_of_f32 x ++ rest))) =
    Some (BI_const_num (VAL_float32 x), rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Numeric. reflexivity.
Qed.

Lemma instruction_prefix_codec_f64_const x :
  instruction_prefix_codec (BI_const_num (VAL_float64 x)).
Proof.
  intros [|fuel] n below rest bound; [lia |].
  change (List.length (x44 :: binary_of_f64 x ++ rest) <= n) in bound.
  change (observe_leb
    (runParser (_be n (language_fuel (S fuel) n below)) bound
      (mkSizedList (x44 :: binary_of_f64 x ++ rest))) =
    Some (BI_const_num (VAL_float64 x), rest)).
  rewrite language_fuel_step.
  assert (Const :
    observe_leb
      (runParser (@parse_f64_const (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList (x44 :: binary_of_f64 x ++ rest))) =
    Some (BI_const_num (VAL_float64 x), rest)).
  { unfold parse_f64_const, Combinators.rand, Combinators.and.
    eapply observe_map_andbind_success with
      (a := x44) (b := BI_const_num (VAL_float64 x)) (tail := binary_of_f64 x ++ rest).
    - reflexivity.
    - intro tb. rewrite observe_map_option, parse_f64_encode. reflexivity. }
  assert (Numeric :
    observe_leb
      (runParser (@parse_numeric_instruction (SizedList byte) _ option
        _ _ _ _ _ _ n) bound (mkSizedList (x44 :: binary_of_f64 x ++ rest))) =
    Some (BI_const_num (VAL_float64 x), rest)).
  { unfold parse_numeric_instruction. rewrite !observe_alt_option, Const.
    reflexivity. }
  cbn [language_step _be]. rewrite !observe_alt_option, Numeric. reflexivity.
Qed.

Lemma parse_f32_const_image :
  instruction_image_property
    (fun n => @parse_f32_const (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_f32_const in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Number E]]. subst be.
  pose proof (parse_f32_print_size _ _ _ _ _ Number) as Size.
  split; [apply instruction_prefix_codec_f32_const |].
  apply observe_consumes in Tag, Number.
  change (S (List.length (binary_of_f32 x)) <=
    List.length bs - List.length rest). lia.
Qed.

Lemma parse_f64_const_image :
  instruction_image_property
    (fun n => @parse_f64_const (SizedList byte) _ option _ _ _ _ _ _ n).
Proof.
  intros n bs bound be rest Parsed. unfold parse_f64_const in Parsed.
  apply observe_rand_inv in Parsed.
  destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
  apply observe_map_inv in Parsed. destruct Parsed as [x [Number E]]. subst be.
  pose proof (parse_f64_print_size _ _ _ _ _ Number) as Size.
  split; [apply instruction_prefix_codec_f64_const |].
  apply observe_consumes in Tag, Number.
  change (S (List.length (binary_of_f64 x)) <=
    List.length bs - List.length rest). lia.
Qed.

Lemma parse_numeric_instruction_image_from_float_constants :
  instruction_image_property
    (fun n => @parse_f32_const (SizedList byte) _ option _ _ _ _ _ _ n) ->
  instruction_image_property
    (fun n => @parse_f64_const (SizedList byte) _ option _ _ _ _ _ _ n) ->
  instruction_image_property
    (fun n => @parse_numeric_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  intros Float32 Float64 n bs bound be rest Parsed.
  unfold parse_numeric_instruction, Combinators.cmap in Parsed.
  repeat match goal with
  | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
      apply observe_alt_inv in H; destruct H
  end.
  all: try solve [
    match goal with
    | H : observe_leb
        (runParser (Combinators.map (fun _ => ?value) (exact_byte ?opcode)) _ _) =
        Some _ |- _ =>
        exact (one_byte_instruction_image opcode value
          ltac:(reflexivity) n bs bound be rest H)
    end].
  all: try solve [
    match goal with
    | H : observe_leb
        (runParser (Combinators.map ?mapper
          (Combinators.rand (exact_byte xfc) _)) _ _) =
        Some _ |- _ =>
        let value := eval cbv beta iota in (mapper 0%N) in
        let code := lazymatch value with
        | BI_cvtop T_i32 CVO_trunc_sat T_f32 (Some SX_S) => constr:(x00)
        | BI_cvtop T_i32 CVO_trunc_sat T_f32 (Some SX_U) => constr:(x01)
        | BI_cvtop T_i32 CVO_trunc_sat T_f64 (Some SX_S) => constr:(x02)
        | BI_cvtop T_i32 CVO_trunc_sat T_f64 (Some SX_U) => constr:(x03)
        | BI_cvtop T_i64 CVO_trunc_sat T_f32 (Some SX_S) => constr:(x04)
        | BI_cvtop T_i64 CVO_trunc_sat T_f32 (Some SX_U) => constr:(x05)
        | BI_cvtop T_i64 CVO_trunc_sat T_f64 (Some SX_S) => constr:(x06)
        | BI_cvtop T_i64 CVO_trunc_sat T_f64 (Some SX_U) => constr:(x07)
        end in
        exact (saturating_instruction_image code I n bs bound be rest H)
    end].
  all: match goal with
  | H : observe_leb _ = Some _ |- _ => rename H into Parsed
  end.
  - exact (parse_i32_const_image _ _ _ _ _ Parsed).
  - exact (parse_i64_const_image _ _ _ _ _ Parsed).
  - exact (Float32 _ _ _ _ _ Parsed).
  - exact (Float64 _ _ _ _ _ Parsed).
  - exact (parse_v128_const_image _ _ _ _ _ Parsed).
  - exact (parse_simd_instruction_image _ _ _ _ _ Parsed).
Qed.

Lemma parse_numeric_instruction_image :
  instruction_image_property
    (fun n => @parse_numeric_instruction (SizedList byte) _ option
      _ _ _ _ _ _ n).
Proof.
  apply parse_numeric_instruction_image_from_float_constants.
  - exact parse_f32_const_image.
  - exact parse_f64_const_image.
Qed.

Definition language_image_property fuel n (below : n < fuel) : Prop :=
  let lang := language_fuel fuel n below in
  (forall bs (bound : List.length bs <= n) be rest,
    observe_leb (runParser (_be n lang) bound (mkSizedList bs)) =
      Some (be, rest) ->
    instruction_prefix_codec be /\
    List.length (binary_of_be be) <= List.length bs - List.length rest) /\
  (forall bs (bound : List.length bs <= n) bes rest,
    observe_leb (runParser (_bes_end_with_x0b n lang) bound (mkSizedList bs)) =
      Some (bes, rest) ->
    List.Forall instruction_prefix_codec bes /\
    List.length (binary_of_expr bes) <= List.length bs - List.length rest) /\
  (forall bs (bound : List.length bs <= n) yes no rest,
    observe_leb
      (runParser (_bes_end_with_x0b_or_x05_ctd n lang) bound (mkSizedList bs)) =
      Some ((yes, no), rest) ->
    List.Forall instruction_prefix_codec yes /\
    List.Forall instruction_prefix_codec no /\
    List.length (binary_of_if_body yes no) <=
      List.length bs - List.length rest).

(** The mutual recursion is proved independently of the nonrecursive opcode
    families.  [PrimitiveImage] is an explicit theorem parameter, not an axiom:
    below, every family is discharged.  These results do not use the admitted module
    theorem.  Their types do inherit the existing float parser's classical
    dependencies, just as [run_single_byte_instruction_roundtrip] does. *)
Section RecursiveInstructionImages.
  Hypothesis PrimitiveImage :
    forall n p, List.In p (primitive_instruction_parsers n) ->
    forall bs (bound : List.length bs <= n) be rest,
      observe_leb (runParser p bound (mkSizedList bs)) = Some (be, rest) ->
      instruction_prefix_codec be /\
      List.length (binary_of_be be) <= List.length bs - List.length rest.

  Lemma language_fuel_image fuel :
    forall n (below : n < fuel), language_image_property fuel n below.
  Proof.
    induction fuel as [|fuel IH]; intros n below; [lia |].
    unfold language_image_property.
    rewrite language_fuel_step.
    set (rec := language_rec fuel n below).
    assert (Be :
      forall bs (bound : List.length bs <= n) be rest,
        observe_leb
          (runParser (_be n (language_step n rec)) bound (mkSizedList bs)) =
          Some (be, rest) ->
        instruction_prefix_codec be /\
        List.length (binary_of_be be) <= List.length bs - List.length rest).
    { intros bs bound be rest Parsed.
      cbn [language_step _be] in Parsed.
      repeat match goal with
      | H : observe_leb (runParser (Combinators.alt _ _) _ _) = _ |- _ =>
          apply observe_alt_inv in H; destruct H
      end.
      all: try solve [
        match goal with
        | H : observe_leb (runParser ?primitive_parser _ _) = _ |- _ =>
            eapply PrimitiveImage with (p := primitive_parser);
              [cbn [primitive_instruction_parsers List.In];
               repeat match goal with
               | |- ?left_parser = ?right_parser \/ _ =>
                   first [constr_eq left_parser right_parser; left; reflexivity |
                     right]
               end | exact H]
        end].
      all: match goal with
      | H : observe_leb _ = Some _ |- _ => rename H into Parsed
      end.
      - apply observe_rand_inv in Parsed.
        destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
        apply observe_app_box_inv in Parsed.
        destruct Parsed as [f [bes [body [child [Bt [Body E]]]]]].
        apply observe_map_inv in Bt. destruct Bt as [bt [Bt F]].
        subst f be.
        pose proof (parse_block_type_image _ _ _ _ _ Bt) as TypeValid.
        pose proof (parse_block_type_print_size _ _ _ _ _ Bt) as TypeSize.
        unfold rec in Body. cbn [Induction.map call language_rec] in Body.
        pose proof (observe_consumes _ _ _ _ _ Body) as BodyConsumes.
        apply (proj1 (proj2 (IH _ _))) in Body.
        destruct Body as [BodyValid BodySize].
        pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
        apply observe_consumes in Bt.
        split; [now apply instruction_prefix_codec_block |].
        change
          (List.length (x02 :: binary_of_block_type bt ++ binary_of_expr bes) <=
            List.length bs - List.length rest).
        cbn [List.length]. rewrite List.length_app. lia.
      - apply observe_rand_inv in Parsed.
        destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
        apply observe_app_box_inv in Parsed.
        destruct Parsed as [f [bes [body [child [Bt [Body E]]]]]].
        apply observe_map_inv in Bt. destruct Bt as [bt [Bt F]].
        subst f be.
        pose proof (parse_block_type_image _ _ _ _ _ Bt) as TypeValid.
        pose proof (parse_block_type_print_size _ _ _ _ _ Bt) as TypeSize.
        unfold rec in Body. cbn [Induction.map call language_rec] in Body.
        pose proof (observe_consumes _ _ _ _ _ Body) as BodyConsumes.
        apply (proj1 (proj2 (IH _ _))) in Body.
        destruct Body as [BodyValid BodySize].
        pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
        apply observe_consumes in Bt.
        split; [now apply instruction_prefix_codec_loop |].
        change
          (List.length (x03 :: binary_of_block_type bt ++ binary_of_expr bes) <=
            List.length bs - List.length rest).
        cbn [List.length]. rewrite List.length_app. lia.
      - apply observe_map_inv in Parsed.
        destruct Parsed as [[bt [yes no]] [Parsed E]]. simpl in E. subst be.
        apply observe_rand_inv in Parsed.
        destruct Parsed as [tag [tail [tb [Tag Parsed]]]].
        apply observe_app_box_inv in Parsed.
        destruct Parsed as [f [[yes' no'] [body [child [Bt [Body E]]]]]].
        apply observe_map_inv in Bt. destruct Bt as [bt' [Bt F]].
        subst f. inversion E; subst bt' yes' no'.
        pose proof (parse_block_type_image _ _ _ _ _ Bt) as TypeValid.
        pose proof (parse_block_type_print_size _ _ _ _ _ Bt) as TypeSize.
        unfold rec in Body. cbn [Induction.map call language_rec] in Body.
        pose proof (observe_consumes _ _ _ _ _ Body) as BodyConsumes.
        apply (proj2 (proj2 (IH _ _))) in Body.
        destruct Body as [Yes [No BodySize]].
        pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
        apply observe_consumes in Bt.
        split; [now apply instruction_prefix_codec_if |].
        rewrite binary_of_be_if. cbn [List.length].
        rewrite List.length_app. lia. }
    assert (Bes :
      forall bs (bound : List.length bs <= n) bes rest,
        observe_leb
          (runParser (_bes_end_with_x0b n (language_step n rec))
            bound (mkSizedList bs)) = Some (bes, rest) ->
        List.Forall instruction_prefix_codec bes /\
        List.length (binary_of_expr bes) <= List.length bs - List.length rest).
    { intros bs bound bes rest Parsed.
      change (observe_leb
        (runParser
          ((exact_byte x0b $> nil) <|>
            ((cons <$> _be n (language_step n rec)) <*>
              Induction.map _bes_end_with_x0b n rec))
          bound (mkSizedList bs)) = Some (bes, rest)) in Parsed.
      apply observe_alt_inv in Parsed. destruct Parsed as [End|Parsed].
      - apply observe_map_inv in End. destruct End as [tag [End E]].
        subst bes. split; [constructor |].
        apply observe_consumes in End.
        change (1 <= List.length bs - List.length rest). lia.
      - apply observe_app_box_inv in Parsed.
        destruct Parsed as [f [tailbes [tail [child [Head [Tail E]]]]]].
        apply observe_map_inv in Head. destruct Head as [be [Head F]].
        subst f bes.
        pose proof (Be _ _ _ _ Head) as [HeadValid HeadSize].
        pose proof (observe_consumes _ _ _ _ _ Head) as HeadConsumes.
        unfold rec in Tail. cbn [Induction.map call language_rec] in Tail.
        pose proof (observe_consumes _ _ _ _ _ Tail) as TailConsumes.
        apply (proj1 (proj2 (IH _ _))) in Tail.
        destruct Tail as [TailValid TailSize].
        split; [now constructor |].
        rewrite binary_of_expr_cons, List.length_app. lia. }
    split; [exact Be |]. split; [exact Bes |].
    intros bs bound yes no rest Parsed.
    change (observe_leb
      (runParser
        (((nil, nil) <$ exact_byte x0b) <|>
          (((fun x => (nil, x)) <$ exact_byte x05) <*>
            _bes_end_with_x0b n (language_step n rec)) <|>
          (((fun x '(y, z) => (x :: y, z)) <$>
            _be n (language_step n rec)) <*>
            Induction.map _bes_end_with_x0b_or_x05_ctd n rec))
        bound (mkSizedList bs)) = Some ((yes, no), rest)) in Parsed.
    apply observe_alt_inv in Parsed. destruct Parsed as [End|Parsed].
    - unfold Combinators.cmap in End. apply observe_map_inv in End.
      destruct End as [tag [End E]]. inversion E; subst yes no.
      split; [constructor |]. split; [constructor |].
      apply observe_consumes in End.
      change (1 <= List.length bs - List.length rest). lia.
    - apply observe_alt_inv in Parsed. destruct Parsed as [Else|Parsed].
      + apply observe_app_inv in Else.
      destruct Else as [f [bes [tail [tb [Tag [Body E]]]]]].
      unfold Combinators.cmap in Tag. apply observe_map_inv in Tag.
      destruct Tag as [tag [Tag F]]. subst f.
      inversion E; subst yes no.
      pose proof (observe_consumes _ _ _ _ _ Tag) as TagSize.
      pose proof (observe_consumes _ _ _ _ _ Body) as BodyConsumes.
      apply Bes in Body. destruct Body as [Valid Size].
      split; [constructor |]. split; [exact Valid |].
      destruct bes as [|be bes].
      * change (1 <= List.length bs - List.length rest). lia.
      * change
          (List.length (x05 :: binary_of_expr (be :: bes)) <=
            List.length bs - List.length rest).
        cbn [List.length]. lia.
      + apply observe_app_box_inv in Parsed.
      destruct Parsed as [f [[yes' no'] [tail [child [Head [Tail E]]]]]].
      apply observe_map_inv in Head. destruct Head as [be [Head F]].
      subst f. inversion E; subst yes no'.
      pose proof (Be _ _ _ _ Head) as [HeadValid HeadSize].
      pose proof (observe_consumes _ _ _ _ _ Head) as HeadConsumes.
      unfold rec in Tail. cbn [Induction.map call language_rec] in Tail.
      pose proof (observe_consumes _ _ _ _ _ Tail) as TailConsumes.
      apply (proj2 (proj2 (IH _ _))) in Tail.
      destruct Tail as [Yes [No Size]].
      split; [now constructor |]. split; [exact No |].
      rewrite binary_of_if_body_cons, List.length_app. lia.
  Qed.
End RecursiveInstructionImages.

Definition remaining_instruction_images : Prop :=
  instruction_image_property
    (fun n => @parse_numeric_instruction (SizedList byte) _ option _ _ _ _ _ _ n).

Lemma remaining_instruction_images_proved : remaining_instruction_images.
Proof. exact parse_numeric_instruction_image. Qed.

Lemma primitive_instruction_images :
  remaining_instruction_images ->
  forall n p, List.In p (primitive_instruction_parsers n) ->
  forall bs (bound : List.length bs <= n) be rest,
    observe_leb (runParser p bound (mkSizedList bs)) = Some (be, rest) ->
    instruction_prefix_codec be /\
    List.length (binary_of_be be) <= List.length bs - List.length rest.
Proof.
  intros Numeric n p Member bs bound be rest Parsed.
  cbn [primitive_instruction_parsers List.In] in Member.
  destruct Member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|
    [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|Impossible]]]]]]]]]]]]]]]].
  - exact (parse_unreachable_image _ _ _ _ _ Parsed).
  - exact (parse_nop_image _ _ _ _ _ Parsed).
  - exact (direct_index_parser_image DBr _ _ _ _ _ Parsed).
  - exact (direct_index_parser_image DBrIf _ _ _ _ _ Parsed).
  - exact (parse_br_table_image _ _ _ _ _ Parsed).
  - exact (parse_return_image _ _ _ _ _ Parsed).
  - exact (direct_index_parser_image DCall _ _ _ _ _ Parsed).
  - exact (indirect_parser_image ICall _ _ _ _ _ Parsed).
  - exact (direct_index_parser_image DReturnCall _ _ _ _ _ Parsed).
  - exact (indirect_parser_image IReturnCall _ _ _ _ _ Parsed).
  - exact (parse_reference_instruction_image _ _ _ _ _ Parsed).
  - exact (parse_parametric_instruction_image _ _ _ _ _ Parsed).
  - exact (parse_variable_instruction_image _ _ _ _ _ Parsed).
  - exact (parse_table_instruction_image _ _ _ _ _ Parsed).
  - exact (parse_memory_instruction_image_from_vector
      parse_vector_memory_instruction_image _ _ _ _ _ Parsed).
  - exact (Numeric _ _ _ _ _ Parsed).
  - contradiction.
Qed.

Lemma parse_be_image_from_primitive_families :
  remaining_instruction_images ->
  forall n bs (bound : List.length bs <= n) be rest,
    observe_leb
      (runParser
        (@parse_be (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList bs)) = Some (be, rest) ->
    instruction_prefix_codec be /\
    List.length (binary_of_be be) <= List.length bs - List.length rest.
Proof.
  intros Families n bs bound be rest Parsed.
  change (observe_leb
    (runParser (_be n (language_fuel (S n) n (le_n _)))
      bound (mkSizedList bs)) = Some (be, rest)) in Parsed.
  exact (proj1
    (language_fuel_image (primitive_instruction_images Families)
      (S n) n (le_n _)) _ _ _ _ Parsed).
Qed.

Lemma parse_expr_image_from_primitive_families :
  remaining_instruction_images ->
  forall n bs (bound : List.length bs <= n) bes rest,
    observe_leb
      (runParser
        (@parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
        bound (mkSizedList bs)) = Some (bes, rest) ->
    List.Forall instruction_prefix_codec bes /\
    List.length (binary_of_expr bes) <= List.length bs - List.length rest.
Proof.
  intros Families n bs bound bes rest Parsed.
  change (observe_leb
    (runParser (_bes_end_with_x0b n (language_fuel (S n) n (le_n _)))
      bound (mkSizedList bs)) = Some (bes, rest)) in Parsed.
  exact (proj1 (proj2
    (language_fuel_image (primitive_instruction_images Families)
      (S n) n (le_n _))) _ _ _ _ Parsed).
Qed.

Lemma parse_be_image n bs (bound : List.length bs <= n) be rest :
  observe_leb
    (runParser
      (@parse_be (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (be, rest) ->
  instruction_prefix_codec be /\
  List.length (binary_of_be be) <= List.length bs - List.length rest.
Proof.
  apply parse_be_image_from_primitive_families.
  exact remaining_instruction_images_proved.
Qed.

Lemma parse_expr_image n bs (bound : List.length bs <= n) bes rest :
  observe_leb
    (runParser
      (@parse_expr (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (bes, rest) ->
  List.Forall instruction_prefix_codec bes /\
  List.length (binary_of_expr bes) <= List.length bs - List.length rest.
Proof.
  apply parse_expr_image_from_primitive_families.
  exact remaining_instruction_images_proved.
Qed.

Lemma parse_code_func_instruction_codecs_encode locals body rest n
    (bound : List.length (binary_of_code_func locals body ++ rest) <= n) :
  List.Forall (fun ty => ty <> T_bot) locals ->
  (N.of_nat (List.length locals) <= 4294967295)%N ->
  List.Forall instruction_prefix_codec body ->
  observe_leb
    (runParser
      (@parse_code_func (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_code_func locals body ++ rest))) =
  Some ((locals, body), rest).
Proof.
  intros Types Count Body. apply parse_code_func_encode; auto.
  intros suffix tb. now apply parse_expr_encode.
Qed.

Lemma parse_code_encode mf rest n
    (bound : List.length (binary_of_code mf ++ rest) <= n) :
  List.Forall (fun ty => ty <> T_bot) (modfunc_locals mf) ->
  (N.of_nat (List.length (modfunc_locals mf)) <= 4294967295)%N ->
  List.Forall instruction_prefix_codec (modfunc_body mf) ->
  (N.of_nat
    (List.length (binary_of_code_func (modfunc_locals mf) (modfunc_body mf))) <=
    4294967295)%N ->
  observe_leb
    (runParser
      (@parse_code (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_code mf ++ rest))) =
  Some ((modfunc_locals mf, modfunc_body mf), rest).
Proof.
  intros Types Count Body Width.
  unfold binary_of_code in bound |- *.
  revert bound. rewrite bin_of_nat_eq, <- List.app_assoc. intro bound.
  unfold parse_code, Combinators.bind.
  eapply observe_map_andbind_success with
    (a := N.of_nat
      (List.length (binary_of_code_func (modfunc_locals mf) (modfunc_body mf))))
    (b := (modfunc_locals mf, modfunc_body mf))
    (tail := binary_of_code_func (modfunc_locals mf) (modfunc_body mf) ++ rest).
  - now apply parse_u32_encode.
  - intro tb. rewrite observe_assert_sized_option.
    erewrite parse_code_func_instruction_codecs_encode; [|exact Types |
      exact Count | exact Body].
    rewrite List.length_app, Nat.add_sub, N.eqb_refl. reflexivity.
Qed.

Theorem run_instruction_from_prefix_codec be :
  instruction_prefix_codec be ->
  run_parse_be (binary_of_be be) = Some be.
Proof.
  intro Codec. unfold run_parse_be. apply run_option_observe.
  pose proof (Codec
    (S (List.length (binary_of_be be ++ nil)))
    (List.length (binary_of_be be ++ nil)) (le_n _) nil
    (Nat.le_refl _)) as Result.
  rewrite List.app_nil_r in Result. exact Result.
Qed.

Theorem run_expression_from_instruction_codecs bes :
  List.Forall instruction_prefix_codec bes ->
  run_parse_expr (binary_of_expr bes) = Some bes.
Proof.
  intro Codecs. unfold run_parse_expr. apply run_option_observe.
  pose proof (parse_expr_encode bes nil
    (List.length (binary_of_expr bes ++ nil)) (Nat.le_refl _) Codecs) as Result.
  now rewrite List.app_nil_r in Result.
Qed.

Theorem run_parse_be_roundtrip bs be :
  run_parse_be bs = Some be ->
  run_parse_be (binary_of_be be) = Some be.
Proof.
  intro Parsed. unfold run_parse_be in Parsed.
  apply run_option_observe in Parsed. apply parse_be_image in Parsed.
  apply run_instruction_from_prefix_codec. exact (proj1 Parsed).
Qed.

Theorem run_parse_expr_roundtrip bs bes :
  run_parse_expr bs = Some bes ->
  run_parse_expr (binary_of_expr bes) = Some bes.
Proof.
  intro Parsed. unfold run_parse_expr in Parsed.
  apply run_option_observe in Parsed. apply parse_expr_image in Parsed.
  apply run_expression_from_instruction_codecs. exact (proj1 Parsed).
Qed.

Definition local_run_cost count :=
  S (List.length (leb128.encode_unsigned (N.of_nat count))).

Fixpoint local_groups_cost (groups : list (nat * value_type)) : nat :=
  match groups with
  | nil => 0
  | (count, _) :: groups => local_run_cost count + local_groups_cost groups
  end.

Lemma local_run_cost_add x y :
  local_run_cost (x + y) <= local_run_cost x + local_run_cost y.
Proof.
  unfold local_run_cost. rewrite Nat2N.inj_add.
  pose proof (encode_unsigned_length_add (N.of_nat x) (N.of_nat y)). lia.
Qed.

Lemma local_groups_cost_app left right :
  local_groups_cost (left ++ right) =
    local_groups_cost left + local_groups_cost right.
Proof.
  induction left as [|[count ty] left IH]; [reflexivity |].
  cbn [List.app local_groups_cost]. rewrite IH. lia.
Qed.

Lemma local_groups_cost_rev groups :
  local_groups_cost (List.rev groups) = local_groups_cost groups.
Proof.
  induction groups as [|[count ty] groups IH]; [reflexivity |].
  cbn [List.rev]. rewrite local_groups_cost_app, IH.
  cbn [local_groups_cost]. lia.
Qed.

Lemma local_groups_cost_bytes groups :
  List.length (encoded_list binary_of_local groups) = local_groups_cost groups.
Proof.
  induction groups as [|[count ty] groups IH]; [reflexivity |].
  rewrite encoded_list_cons, List.length_app, IH.
  unfold binary_of_local. rewrite bin_of_nat_eq, List.length_app.
  cbn [local_groups_cost List.length]. unfold local_run_cost. lia.
Qed.

Lemma bunch_locals_aux_cost_acc ty count acc locals :
  local_groups_cost (bunch_locals_aux ty count acc locals) =
    local_groups_cost acc +
      local_groups_cost (bunch_locals_aux ty count nil locals).
Proof.
  revert ty count acc.
  induction locals as [|head locals IH]; intros ty count acc.
  - cbn [bunch_locals_aux]. rewrite !local_groups_cost_rev.
    cbn [local_groups_cost]. lia.
  - cbn [bunch_locals_aux]. destruct (eqtype.eq_op ty head).
    + apply IH.
    + rewrite (IH head 1 ((count, ty) :: acc)),
        (IH head 1 ((count, ty) :: nil)).
      cbn [local_groups_cost]. lia.
Qed.

Lemma bunch_locals_aux_length_acc ty count acc locals :
  List.length (bunch_locals_aux ty count acc locals) =
    List.length acc + List.length (bunch_locals_aux ty count nil locals).
Proof.
  revert ty count acc.
  induction locals as [|head locals IH]; intros ty count acc.
  - cbn [bunch_locals_aux]. rewrite !List.length_rev.
    cbn [List.length]. lia.
  - cbn [bunch_locals_aux]. destruct (eqtype.eq_op ty head).
    + apply IH.
    + rewrite (IH head 1 ((count, ty) :: acc)),
        (IH head 1 ((count, ty) :: nil)).
      cbn [List.length]. lia.
Qed.

Lemma bunch_locals_aux_repeat_same ty count acc copies tail :
  bunch_locals_aux ty count acc (List.repeat ty copies ++ tail) =
    bunch_locals_aux ty (count + copies) acc tail.
Proof.
  revert count.
  induction copies as [|copies IH]; intro count.
  - cbn [List.repeat List.app]. now rewrite Nat.add_0_r.
  - cbn [List.repeat List.app bunch_locals_aux].
    assert (Same : eqtype.eq_op ty ty = true) by apply eqtype.eq_refl.
    rewrite Same, IH.
    replace (ssrnat.addn count 1 + copies) with (count + S copies)
      by (rewrite ssrnat.addnE; lia).
    reflexivity.
Qed.

Lemma bunch_locals_aux_repeat_different ty count acc other copies tail :
  ty <> other ->
  bunch_locals_aux ty count acc (List.repeat other (S copies) ++ tail) =
    bunch_locals_aux other (S copies) ((count, ty) :: acc) tail.
Proof.
  intro Different.
  assert (NotSame : eqtype.eq_op ty other = false).
  { destruct (eqtype.eq_op ty other) eqn:Equal; [|reflexivity].
    exfalso. apply Different.
    exact (ssrbool.elimT (@eqtype.eqP _ ty other) Equal). }
  cbn [List.repeat List.app bunch_locals_aux]. rewrite NotSame.
  rewrite bunch_locals_aux_repeat_same. reflexivity.
Qed.

Lemma bunch_expanded_locals_cost groups ty count :
  local_groups_cost (bunch_locals_aux ty count nil (expand_nat_locals groups)) <=
    local_run_cost count + local_groups_cost groups.
Proof.
  revert ty count.
  induction groups as [|[copies other] groups IH]; intros ty count.
  - cbn [expand_nat_locals List.map List.concat bunch_locals_aux List.rev
      List.app local_groups_cost]. lia.
  - change
      (local_groups_cost
        (bunch_locals_aux ty count nil
          (List.repeat other copies ++ expand_nat_locals groups)) <=
       local_run_cost count +
         (local_run_cost copies + local_groups_cost groups)).
    destruct copies as [|copies].
    + cbn [List.repeat List.app].
      specialize (IH ty count). lia.
    + destruct (@eqtype.eqP _ ty other) as [Same|Different].
      * subst other. rewrite bunch_locals_aux_repeat_same.
        specialize (IH ty (count + S copies)).
        pose proof (local_run_cost_add count (S copies)). lia.
      * rewrite bunch_locals_aux_repeat_different by exact Different.
        rewrite bunch_locals_aux_cost_acc.
        cbn [local_groups_cost].
        specialize (IH other (S copies)). lia.
Qed.

Lemma bunch_expanded_locals_length groups ty count :
  List.length (bunch_locals_aux ty count nil (expand_nat_locals groups)) <=
    S (List.length groups).
Proof.
  revert ty count.
  induction groups as [|[copies other] groups IH]; intros ty count.
  - reflexivity.
  - change
      (List.length
        (bunch_locals_aux ty count nil
          (List.repeat other copies ++ expand_nat_locals groups)) <=
       S (S (List.length groups))).
    destruct copies as [|copies].
    + cbn [List.repeat List.app]. specialize (IH ty count). lia.
    + destruct (@eqtype.eqP _ ty other) as [Same|Different].
      * subst other. rewrite bunch_locals_aux_repeat_same.
        specialize (IH ty (count + S copies)). lia.
      * rewrite bunch_locals_aux_repeat_different by exact Different.
        rewrite bunch_locals_aux_length_acc. cbn [List.length].
        specialize (IH other (S copies)). lia.
Qed.

Lemma bunch_expanded_locals_cost_bound groups :
  local_groups_cost (bunch_locals (expand_nat_locals groups)) <=
    local_groups_cost groups.
Proof.
  induction groups as [|[copies ty] groups IH]; [reflexivity |].
  destruct copies as [|copies].
  - change (local_groups_cost (bunch_locals (expand_nat_locals groups)) <=
      local_run_cost 0 + local_groups_cost groups). lia.
  - change
      (local_groups_cost
        (bunch_locals_aux ty 1 nil
          (List.repeat ty copies ++ expand_nat_locals groups)) <=
       local_run_cost (S copies) + local_groups_cost groups).
    rewrite bunch_locals_aux_repeat_same.
    apply bunch_expanded_locals_cost.
Qed.

Lemma bunch_expanded_locals_length_bound groups :
  List.length (bunch_locals (expand_nat_locals groups)) <= List.length groups.
Proof.
  induction groups as [|[copies ty] groups IH]; [reflexivity |].
  destruct copies as [|copies].
  - change (List.length (bunch_locals (expand_nat_locals groups)) <=
      S (List.length groups)). lia.
  - change
      (List.length
        (bunch_locals_aux ty 1 nil
          (List.repeat ty copies ++ expand_nat_locals groups)) <=
       S (List.length groups)).
    rewrite bunch_locals_aux_repeat_same.
    apply bunch_expanded_locals_length.
Qed.

Lemma bunch_expanded_locals_bytes_bound groups :
  List.length
    (binary_of_vec binary_of_local (bunch_locals (expand_nat_locals groups))) <=
  List.length (binary_of_vec binary_of_local groups).
Proof.
  pose proof (bunch_expanded_locals_cost_bound groups) as Cost.
  pose proof (bunch_expanded_locals_length_bound groups) as Count.
  pose proof (encode_unsigned_length_monotone
    (N.of_nat (List.length (bunch_locals (expand_nat_locals groups))))
    (N.of_nat (List.length groups)) ltac:(lia)) as Header.
  unfold binary_of_vec, binary_of_u32_nat.
  rewrite !List.length_app.
  change
    (List.length (leb128.encode_unsigned
       (N.of_nat (List.length (bunch_locals (expand_nat_locals groups))))) +
       List.length
         (encoded_list binary_of_local (bunch_locals (expand_nat_locals groups))) <=
     List.length (leb128.encode_unsigned (N.of_nat (List.length groups))) +
       List.length (encoded_list binary_of_local groups)).
  rewrite !local_groups_cost_bytes. lia.
Qed.

Definition nat_local_groups (groups : list (N * value_type)) :=
  List.map (fun '(count, ty) => (N.to_nat count, ty)) groups.

Lemma binary_nat_local_groups groups :
  binary_local_groups (nat_local_groups groups) = groups.
Proof.
  induction groups as [|[count ty] groups IH]; [reflexivity |].
  change
    ((N.of_nat (N.to_nat count), ty) ::
      binary_local_groups (nat_local_groups groups) = (count, ty) :: groups).
  now rewrite N2Nat.id, IH.
Qed.

Lemma nat_local_groups_bytes groups :
  binary_of_vec binary_of_local (nat_local_groups groups) =
  binary_of_vec binary_of_binary_local groups.
Proof.
  rewrite <- binary_local_groups_bytes, binary_nat_local_groups. reflexivity.
Qed.

Lemma nat_local_groups_expands groups :
  expand_nat_locals (nat_local_groups groups) =
  List.concat
    (List.map (fun '(count, ty) => List.repeat ty (N.to_nat count)) groups).
Proof.
  induction groups as [|[count ty] groups IH]; [reflexivity |].
  change
    (List.repeat ty (N.to_nat count) ++
      expand_nat_locals (nat_local_groups groups) =
     List.repeat ty (N.to_nat count) ++
      List.concat
        (List.map (fun '(count, ty) => List.repeat ty (N.to_nat count)) groups)).
  now rewrite IH.
Qed.

Lemma verify_locals_groups_expands groups locals :
  verify_locals groups = Some locals ->
  locals = expand_nat_locals (nat_local_groups groups).
Proof.
  unfold verify_locals. destruct (N.ltb _ _); [|discriminate].
  intro E. inversion E; subst locals.
  now rewrite nat_local_groups_expands.
Qed.

Lemma canonical_locals_bytes_from_groups groups locals :
  verify_locals groups = Some locals ->
  List.length (binary_of_vec binary_of_local (bunch_locals locals)) <=
    List.length (binary_of_vec binary_of_binary_local groups).
Proof.
  intro Verified.
  rewrite (verify_locals_groups_expands _ _ Verified).
  pose proof (bunch_expanded_locals_bytes_bound (nat_local_groups groups)) as Bound.
  now rewrite nat_local_groups_bytes in Bound.
Qed.

Lemma parse_code_func_print_size n bs (bound : List.length bs <= n)
    locals body rest :
  observe_leb
    (runParser
      (@parse_code_func (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some ((locals, body), rest) ->
  List.length (binary_of_code_func locals body) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_code_func. rewrite observe_guardM_option.
  destruct (observe_leb
    (runParser (parse_vec parse_locals <&> parse_expr) bound (mkSizedList bs)))
    as [[[groups expr] suffix]|] eqn:Parsed; [|discriminate].
  destruct (verify_locals groups) as [types|] eqn:Verified; [|discriminate].
  intro E. inversion E; subst types expr suffix.
  unfold Combinators.and in Parsed. apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [Groups Body]]].
  pose proof (canonical_locals_bytes_from_groups _ _ Verified) as Compressed.
  pose proof (parse_vec_print_size parse_locals binary_of_binary_local
    ltac:(intros; eapply parse_locals_print_size; eauto)
    _ _ _ _ Groups) as GroupsSize.
  pose proof (parse_expr_image _ _ _ _ _ Body) as [_ BodySize].
  apply observe_consumes in Groups, Body.
  unfold binary_of_code_func. rewrite List.length_app. lia.
Qed.

Lemma parse_code_func_image n bs (bound : List.length bs <= n)
    locals body rest :
  observe_leb
    (runParser
      (@parse_code_func (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some ((locals, body), rest) ->
  List.Forall (fun ty => ty <> T_bot) locals /\
  (N.of_nat (List.length locals) <= 4294967295)%N /\
  List.Forall instruction_prefix_codec body.
Proof.
  intro Parsed.
  pose proof (parse_code_func_locals_image _ _ _ _ _ _ Parsed) as [Types Count].
  split; [exact Types |]. split; [exact Count |].
  unfold parse_code_func in Parsed. rewrite observe_guardM_option in Parsed.
  destruct (observe_leb
    (runParser (parse_vec parse_locals <&> parse_expr) bound (mkSizedList bs)))
    as [[[groups expr] suffix]|] eqn:Components; [|discriminate].
  destruct (verify_locals groups); [|discriminate].
  inversion Parsed; subst expr suffix.
  unfold Combinators.and in Components. apply observe_andbind_inv in Components.
  destruct Components as [tail [tb [_ Body]]].
  apply parse_expr_image in Body. exact (proj1 Body).
Qed.

Definition binary_of_parsed_code (code : module_func_without_type) : list byte :=
  let '(locals, body) := code in with_length (binary_of_code_func locals body).

Definition parsed_code_representable (code : module_func_without_type) : Prop :=
  let '(locals, body) := code in
  List.Forall (fun ty => ty <> T_bot) locals /\
  (N.of_nat (List.length locals) <= 4294967295)%N /\
  List.Forall instruction_prefix_codec body /\
  (N.of_nat (List.length (binary_of_code_func locals body)) <= 4294967295)%N.

Lemma binary_of_code_as_parsed mf :
  binary_of_code mf =
  binary_of_parsed_code (modfunc_locals mf, modfunc_body mf).
Proof.
  unfold binary_of_code, binary_of_parsed_code, with_length.
  now rewrite bin_of_nat_eq.
Qed.

Lemma parse_parsed_code_encode code rest n
    (bound : List.length (binary_of_parsed_code code ++ rest) <= n) :
  parsed_code_representable code ->
  observe_leb
    (runParser
      (@parse_code (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_parsed_code code ++ rest))) = Some (code, rest).
Proof.
  destruct code as [locals body]. intros [Types [Count [Body Width]]].
  unfold binary_of_parsed_code, with_length in bound |- *.
  revert bound. rewrite bin_of_nat_eq, <- List.app_assoc. intro bound.
  unfold parse_code, Combinators.bind.
  eapply observe_map_andbind_success with
    (a := N.of_nat (List.length (binary_of_code_func locals body)))
    (b := (locals, body)) (tail := binary_of_code_func locals body ++ rest).
  - now apply parse_u32_encode.
  - intro tb. rewrite observe_assert_sized_option.
    erewrite parse_code_func_instruction_codecs_encode; [|exact Types |
      exact Count |exact Body].
    rewrite List.length_app, Nat.add_sub, N.eqb_refl. reflexivity.
Qed.

Lemma parse_code_image n bs (bound : List.length bs <= n) code rest :
  observe_leb
    (runParser
      (@parse_code (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (code, rest) ->
  parsed_code_representable code /\
  List.length (binary_of_parsed_code code) <=
    List.length bs - List.length rest.
Proof.
  unfold parse_code, Combinators.bind. intro Parsed.
  apply observe_map_inv in Parsed.
  destruct Parsed as [[size code'] [Parsed E]]. simpl in E. subst code'.
  apply observe_andbind_inv in Parsed.
  destruct Parsed as [tail [tb [Size Parsed]]].
  pose proof (parse_u32_image _ _ _ _ _ Size) as SizeRange.
  pose proof (parse_u32_print_size _ _ _ _ _ Size) as HeaderSize.
  pose proof (observe_consumes _ _ _ _ _ Size) as HeaderConsumes.
  rewrite observe_assert_sized_option in Parsed.
  destruct (observe_leb
    (runParser parse_code_func tb (mkSizedList tail)))
    as [[[locals body] suffix]|] eqn:Payload; [|discriminate].
  destruct (N.eqb size (N.of_nat (List.length tail - List.length suffix)))
    eqn:Width; [|discriminate].
  inversion Parsed; subst code suffix.
  pose proof (parse_code_func_image _ _ _ _ _ _ Payload) as [Types [Count Body]].
  pose proof (parse_code_func_print_size _ _ _ _ _ _ Payload) as PayloadSize.
  pose proof (observe_consumes _ _ _ _ _ Payload) as PayloadConsumes.
  apply N.eqb_eq in Width.
  assert (Fits : (N.of_nat (List.length (binary_of_code_func locals body)) <=
    4294967295)%N) by lia.
  split; [repeat split; assumption |].
  pose proof (encode_unsigned_length_monotone
    (N.of_nat (List.length (binary_of_code_func locals body))) size ltac:(lia))
    as ShorterHeader.
  unfold binary_of_parsed_code, with_length.
  rewrite bin_of_nat_eq, List.length_app. lia.
Qed.

Theorem run_code_roundtrip bs mf :
  @run option _ _ _ _ byte tokBytes module_func_without_type bs
    (fun _ => parse_code) = Some (modfunc_locals mf, modfunc_body mf) ->
  @run option _ _ _ _ byte tokBytes module_func_without_type (binary_of_code mf)
    (fun _ => parse_code) = Some (modfunc_locals mf, modfunc_body mf).
Proof.
  rewrite !run_option_observe. intro Parsed.
  apply parse_code_image in Parsed. destruct Parsed as [Valid _].
  pose proof (parse_parsed_code_encode (modfunc_locals mf, modfunc_body mf) nil
    (List.length
      (binary_of_parsed_code (modfunc_locals mf, modfunc_body mf) ++ nil))
    (Nat.le_refl _) Valid) as Encoded.
  rewrite List.app_nil_r, <- binary_of_code_as_parsed in Encoded.
  exact Encoded.
Qed.

Definition parsed_codes_representable (codes : list module_func_without_type) :
    Prop :=
  List.Forall parsed_code_representable codes /\
  (N.of_nat (List.length codes) <= 4294967295)%N.

Lemma parse_code_vector_encode codes rest n
    (bound : List.length (binary_of_vec binary_of_parsed_code codes ++ rest) <= n) :
  parsed_codes_representable codes ->
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ module_func_without_type n
        parse_code)
      bound (mkSizedList (binary_of_vec binary_of_parsed_code codes ++ rest))) =
  Some (codes, rest).
Proof.
  intros [Elements Count].
  unfold binary_of_vec, binary_of_u32_nat in bound |- *.
  revert bound. rewrite <- List.app_assoc. intro bound.
  eapply parse_vec_encode with (valid := parsed_code_representable).
  - intros. now apply parse_parsed_code_encode.
  - exact Elements.
  - exact Count.
Qed.

Lemma parse_code_vector_image n bs (bound : List.length bs <= n) codes rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ module_func_without_type n
        parse_code)
      bound (mkSizedList bs)) = Some (codes, rest) ->
  parsed_codes_representable codes.
Proof.
  apply parse_vec_image.
  intros input ib code suffix Parsed. apply parse_code_image in Parsed.
  exact (proj1 Parsed).
Qed.

Lemma parse_code_vector_print_size n bs (bound : List.length bs <= n) codes rest :
  observe_leb
    (runParser
      (@parse_vec (SizedList byte) _ option _ _ _ _ _ _ module_func_without_type n
        parse_code)
      bound (mkSizedList bs)) = Some (codes, rest) ->
  List.length (binary_of_vec binary_of_parsed_code codes) <=
    List.length bs - List.length rest.
Proof.
  apply parse_vec_print_size.
  intros input ib code suffix Parsed. apply parse_code_image in Parsed.
  exact (proj2 Parsed).
Qed.

Definition binary_of_parsed_codesec codes :=
  x0a :: with_length (binary_of_vec binary_of_parsed_code codes).

Lemma parse_codesec_encode codes rest n
    (bound : List.length (binary_of_parsed_codesec codes ++ rest) <= n) :
  parsed_codes_representable codes ->
  (N.of_nat (List.length (binary_of_vec binary_of_parsed_code codes)) <=
    4294967295)%N ->
  observe_leb
    (runParser
      (@parse_codesec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_parsed_codesec codes ++ rest))) =
  Some (codes, rest).
Proof.
  apply parse_section_encode with (valid := parsed_codes_representable).
  intros. now apply parse_code_vector_encode.
Qed.

Lemma parse_codesec_image n bs (bound : List.length bs <= n) codes rest :
  observe_leb
    (runParser
      (@parse_codesec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (codes, rest) ->
  parsed_codes_representable codes /\
  (N.of_nat (List.length (binary_of_vec binary_of_parsed_code codes)) <=
    4294967295)%N.
Proof.
  apply parse_section_image with (payload := parse_vec parse_code)
    (encode := binary_of_vec binary_of_parsed_code).
  - intros. eapply parse_code_vector_image; eauto.
  - intros. eapply parse_code_vector_print_size; eauto.
Qed.

Definition untyped_functions (functions : list module_func) :=
  List.map (fun mf => (modfunc_locals mf, modfunc_body mf)) functions.

Lemma binary_of_codesec_as_parsed functions :
  binary_of_codesec functions =
  binary_of_parsed_codesec (untyped_functions functions).
Proof.
  unfold binary_of_codesec, binary_of_parsed_codesec, binary_of_vec,
    untyped_functions.
  rewrite List.length_map, List.map_map.
  reflexivity.
Qed.

Theorem run_codesec_roundtrip bs functions :
  @run option _ _ _ _ byte tokBytes (list module_func_without_type) bs
    (fun _ => parse_codesec) = Some (untyped_functions functions) ->
  @run option _ _ _ _ byte tokBytes (list module_func_without_type)
    (binary_of_codesec functions) (fun _ => parse_codesec) =
    Some (untyped_functions functions).
Proof.
  rewrite !run_option_observe. intro Parsed.
  apply parse_codesec_image in Parsed. destruct Parsed as [Valid Width].
  pose proof (parse_codesec_encode (untyped_functions functions) nil
    (List.length (binary_of_parsed_codesec (untyped_functions functions) ++ nil))
    (Nat.le_refl _) Valid Width) as Encoded.
  rewrite List.app_nil_r, <- binary_of_codesec_as_parsed in Encoded.
  exact Encoded.
Qed.

(** Top-down module proof obligations.

    A section codec must preserve arbitrary trailing bytes.  This contract
    includes all representability and u32 payload-size obligations needed by
    the section printer; it does not assume that the module is well typed. *)
Definition printed_section_codec {A : Type}
    (parser : forall n, Parser (SizedList byte) byte option A n)
    (encoded : list byte) (value : A) : Prop :=
  forall rest n (bound : List.length (encoded ++ rest) <= n),
    observe_leb
      (runParser (parser n) bound (mkSizedList (encoded ++ rest))) =
    Some (value, rest).

(** These are the section-level goals for the module image proof below.
    Function declarations and code bodies are deliberately separate: their
    printer projections must subsequently be recombined by the module parser.
    Even omitted empty sections have a codec here; the module encoder chooses
    whether to emit them. *)
Record module_sections_encodable (m : module) : Prop := {
  module_types_codec :
    printed_section_codec (fun n => @parse_typesec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_typesec (mod_types m)) (mod_types m);
  module_imports_codec :
    printed_section_codec (fun n => @parse_importsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_importsec (mod_imports m)) (mod_imports m);
  module_function_types_codec :
    printed_section_codec (fun n => @parse_funcsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_funcsec (mod_funcs m))
      (List.map modfunc_type (mod_funcs m));
  module_tables_codec :
    printed_section_codec (fun n => @parse_tablesec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_tablesec (mod_tables m)) (mod_tables m);
  module_memories_codec :
    printed_section_codec (fun n => @parse_memsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_memsec (mod_mems m)) (mod_mems m);
  module_globals_codec :
    printed_section_codec (fun n => @parse_globalsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_globalsec (mod_globals m)) (mod_globals m);
  module_exports_codec :
    printed_section_codec (fun n => @parse_exportsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_exportssec (mod_exports m)) (mod_exports m);
  module_start_codec :
    forall start, mod_start m = Some start ->
      printed_section_codec (fun n => @parse_startsec
        (SizedList byte) _ option _ _ _ _ _ _ n)
        (binary_of_startsec start) start;
  module_elements_codec :
    printed_section_codec (fun n => @parse_elemsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_elemsec (mod_elems m)) (mod_elems m);
  module_datacount_codec :
    printed_section_codec (fun n => @parse_datacountsec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_datacountsec (mod_datas m))
      (N.of_nat (List.length (mod_datas m)));
  module_codes_codec :
    printed_section_codec (fun n => @parse_codesec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_codesec (mod_funcs m))
      (untyped_functions (mod_funcs m));
  module_data_codec :
    printed_section_codec (fun n => @parse_datasec
      (SizedList byte) _ option _ _ _ _ _ _ n)
      (binary_of_datasec (mod_datas m)) (mod_datas m)
}.

(** Canonical module output has no custom sections.  Before composing its
    optional sections, establish that a wrong section tag cannot consume the
    next section, and that the custom-section wrappers preserve that failure. *)
Lemma run_iterater_none {A n m} (bound : m <= n)
    (input : SizedList byte m)
    (op : Parser (SizedList byte) byte option (A -> A) n)
    (p : Parser (SizedList byte) byte option A n) :
  runParser op bound input = None ->
  runParser (iterater op p) bound input = runParser p bound input.
Proof.
  intro Op. unfold iterater, Fix, Induction.extract.
  cbn [FixBox call].
  unfold iterater_aux. rewrite run_alt_option.
  cbn [runParser]. rewrite Op. reflexivity.
Qed.

Definition not_starting (id : byte) (bs : list byte) : Prop :=
  match bs with nil => True | b :: _ => b <> id end.

Lemma exact_byte_wrong id n bs (bound : List.length bs <= n) :
  not_starting id bs ->
  observe_leb
    (runParser (@exact_byte (SizedList byte) _ option _ _ _ _ _ _ id n)
      bound (mkSizedList bs)) = None.
Proof.
  destruct bs as [|b tail]; [reflexivity |].
  intro Different. unfold not_starting in Different.
  unfold exact_byte. rewrite observe_guardM_option.
  change (option_map (fun v : byte => (v, tail))
    (if datatypes_properties.byte_eqb b id then Some b else None) = None).
  unfold datatypes_properties.byte_eqb. destruct (Byte.byte_eq_dec b id);
    [contradiction |reflexivity].
Qed.

Lemma section_wrong {A n} id bs (bound : List.length bs <= n)
    (payload : Parser (SizedList byte) byte option A n) :
  not_starting id bs ->
  observe_leb
    (runParser (parse_section id payload) bound (mkSizedList bs)) = None.
Proof.
  intro Different. unfold parse_section.
  apply observe_rand_none_left. now apply exact_byte_wrong.
Qed.

Lemma custom_wrong n bs (bound : List.length bs <= n) :
  not_starting x00 bs ->
  observe_leb
    (runParser (@parse_customsec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = None.
Proof.
  intro Different. unfold parse_customsec.
  apply observe_rand_none_left. now apply exact_byte_wrong.
Qed.

Lemma observe_custom_before_none {A n} bs (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n) :
  observe_leb
    (runParser
      (@parse_customsec (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = None ->
  observe_leb
    (runParser (parse_with_customsec_star_before p) bound (mkSizedList bs)) =
  observe_leb (runParser p bound (mkSizedList bs)).
Proof.
  intro Custom. unfold parse_with_customsec_star_before.
  rewrite run_iterater_none; [reflexivity |].
  apply observe_leb_none.
  unfold parse_customsec_forget. now apply observe_map_none.
Qed.

Lemma observe_andm_success {A B n} bs (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n)
    (q : Parser (SizedList byte) byte option B n)
    a tail (b : option B) rest :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, tail) ->
  (forall tb : List.length tail <= n,
    match observe_leb (runParser q tb (mkSizedList tail)) with
    | Some (v, suffix) => Some (Some v, suffix)
    | None => Some (None, tail)
    end = Some (b, rest)) ->
  observe_leb (runParser (Combinators.andm p q) bound (mkSizedList bs)) =
    Some ((a, b), rest).
Proof.
  intros P Q. apply observe_leb_success in P.
  destruct P as [[v k Hk [tail' Length]] [P [V Left]]].
  cbn [Success.value Success.leftovers Sized.value] in V, Left.
  subst v tail'. subst k.
  unfold Combinators.andm, Combinators.andmbind.
  cbn [runParser]. rewrite P. simpl.
  assert (Eta : forall equality : List.length tail = List.length tail,
    @Sized.MkSizedType (list byte) (@List.length byte)
      (List.length tail) tail equality = mkSizedList tail).
  { intro equality. unfold mkSizedList. f_equal. apply UIP_nat. }
  rewrite !Eta.
  match goal with
  | |- context [runParser q ?tb (mkSizedList tail)] =>
      pose proof (Q tb) as R;
      destruct (runParser q tb (mkSizedList tail)) as [s|] eqn:S
  end.
  - destruct s as [v k Hsmall left].
    unfold observe_leb in R |- *. simpl in R |- *.
    inversion R; subst. reflexivity.
  - inversion R; subst. reflexivity.
Qed.

Lemma observe_custom_after_empty {A n} bs (bound : List.length bs <= n)
    (p : Parser (SizedList byte) byte option A n) a :
  observe_leb (runParser p bound (mkSizedList bs)) = Some (a, nil) ->
  observe_leb
    (runParser (parse_with_customsec_star_after p) bound (mkSizedList bs)) =
    Some (a, nil).
Proof.
  intro P. apply observe_leb_success in P.
  destruct P as [[v k Hk [tail Length]] [P [V Left]]].
  cbn [Success.value Success.leftovers Sized.value] in V, Left.
  subst v tail k. unfold parse_with_customsec_star_after, iteratel.
  cbn [runParser]. rewrite P. reflexivity.
Qed.

Definition section_option {A} (xs : list A) :=
  match xs with nil => None | _ :: _ => Some xs end.

Lemma section_option_list {A} (xs : list A) :
  option_to_list (section_option xs) = xs.
Proof. destruct xs; reflexivity. Qed.

Lemma section_option_map_list {A B} (f : A -> B) xs :
  option_to_list
    (match xs with nil => None | _ :: _ => Some (List.map f xs) end) =
  List.map f xs.
Proof. destruct xs; reflexivity. Qed.

Lemma recombine_module_functions fs :
  List.map
    (fun '(a, (b, c)) =>
      {| modfunc_type := a; modfunc_locals := b; modfunc_body := c |})
    (List.combine (List.map modfunc_type fs) (untyped_functions fs)) = fs.
Proof.
  induction fs as [|[ty locals body] fs IH]; [reflexivity |].
  cbn [untyped_functions List.map List.combine]. f_equal. exact IH.
Qed.

Lemma optional_section_encode {A B n}
    (xs : list A) (encode : list A -> list byte)
    (p : Parser (SizedList byte) byte option B n) (value : B)
    rest (bound : List.length (only_if_non_nil encode xs ++ rest) <= n) :
  (forall suffix (tb : List.length (encode xs ++ suffix) <= n),
    observe_leb (runParser p tb (mkSizedList (encode xs ++ suffix))) =
      Some (value, suffix)) ->
  (xs = nil ->
    forall tb : List.length rest <= n,
      observe_leb (runParser p tb (mkSizedList rest)) = None) ->
  match observe_leb
    (runParser p bound (mkSizedList (only_if_non_nil encode xs ++ rest))) with
  | Some (v, suffix) => Some (Some v, suffix)
  | None => Some (None, only_if_non_nil encode xs ++ rest)
  end =
  Some ((match xs with nil => None | _ :: _ => Some value end), rest).
Proof.
  intros Codec Missing. destruct xs as [|x xs].
  - cbn [only_if_non_nil List.app] in *. rewrite Missing by reflexivity.
    reflexivity.
  - cbn [only_if_non_nil] in *. rewrite Codec. reflexivity.
Qed.

Lemma optional_wrapped_section_encode {A B n}
    (xs : list A) (encode : list A -> list byte) id
    (payload : Parser (SizedList byte) byte option B n) (value : B)
    rest (bound : List.length (only_if_non_nil encode xs ++ rest) <= n) :
  (forall suffix (tb : List.length (encode xs ++ suffix) <= n),
    observe_leb
      (runParser (parse_section id payload) tb
        (mkSizedList (encode xs ++ suffix))) = Some (value, suffix)) ->
  (forall suffix, not_starting x00 (encode xs ++ suffix)) ->
  not_starting x00 rest ->
  not_starting id rest ->
  match observe_leb
    (runParser (parse_with_customsec_star_before (parse_section id payload))
      bound (mkSizedList (only_if_non_nil encode xs ++ rest))) with
  | Some (v, suffix) => Some (Some v, suffix)
  | None => Some (None, only_if_non_nil encode xs ++ rest)
  end =
  Some ((match xs with nil => None | _ :: _ => Some value end), rest).
Proof.
  intros Codec Head NoCustom NoSection.
  eapply optional_section_encode.
  - intros suffix tb. rewrite observe_custom_before_none.
    + apply Codec.
    + apply custom_wrong. apply Head.
  - intros Empty tb. rewrite observe_custom_before_none.
    + apply section_wrong. exact NoSection.
    + apply custom_wrong. exact NoCustom.
Qed.

Lemma optional_startsec_encode n start rest
    (bound : List.length (only_if_non_none binary_of_startsec start ++ rest) <= n) :
  (forall s, start = Some s ->
    printed_section_codec (fun k => @parse_startsec
      (SizedList byte) _ option _ _ _ _ _ _ k) (binary_of_startsec s) s) ->
  not_starting x00 rest ->
  not_starting x08 rest ->
  match observe_leb
    (runParser (@parse_startsec_wrapper
      (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (only_if_non_none binary_of_startsec start ++ rest))) with
  | Some (v, suffix) => Some (Some v, suffix)
  | None => Some (None, only_if_non_none binary_of_startsec start ++ rest)
  end = Some (start, rest).
Proof.
  intros Codec NoCustom NoStart.
  destruct start as [s|]; cbn [only_if_non_none List.app] in *.
  - unfold parse_startsec_wrapper.
    rewrite observe_custom_before_none.
    + rewrite (Codec s eq_refl rest n bound). reflexivity.
    + apply custom_wrong. cbn [binary_of_startsec not_starting].
      discriminate.
  - unfold parse_startsec_wrapper.
    rewrite observe_custom_before_none by (apply custom_wrong; exact NoCustom).
    unfold parse_startsec. rewrite section_wrong by exact NoStart.
    reflexivity.
Qed.

Local Ltac module_tail_head :=
  lazymatch goal with
  | |- not_starting _ nil => exact I
  | |- not_starting _ (only_if_non_nil _ ?xs ++ _) =>
      destruct xs; cbn [only_if_non_nil List.app]; module_tail_head
  | |- not_starting _ (only_if_non_none _ ?xo ++ _) =>
      destruct xo; cbn [only_if_non_none List.app]; module_tail_head
  | |- _ =>
      cbn [binary_of_typesec binary_of_importsec binary_of_funcsec
        binary_of_tablesec binary_of_memsec binary_of_globalsec
        binary_of_exportssec binary_of_startsec binary_of_elemsec
        binary_of_datacountsec binary_of_codesec binary_of_datasec
        List.app not_starting]; discriminate
  end.

(** TODO: invert the optional/custom-section wrappers and the module guard.
    For each present section, derive its codec from its parser image and
    printed-size bound; supply canonical codecs for absent empty sections.
    Reuse [parse_typesec_image]/[parse_typesec_encode] and
    [parse_codesec_image]/[parse_codesec_encode] for the completed sections.
    The remaining section image/encode lemmas are still to be proved. *)
Lemma parse_module_sections_image n bs (bound : List.length bs <= n) m rest :
  observe_leb
    (runParser
      (@parse_module (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList bs)) = Some (m, rest) ->
  module_sections_encodable m.
Admitted.

(** Compose the section codecs in printer order, reconstruct functions from
    their type/code projections, and discharge the cross-section guards.

    Unlike an individual section, a whole module is only encoded on complete
    input: an arbitrary suffix could itself be another optional section. *)
Lemma parse_module_sections_encode m n
    (bound : List.length (binary_of_module m) <= n) :
  module_sections_encodable m ->
  observe_leb
    (runParser
      (@parse_module (SizedList byte) _ option _ _ _ _ _ _ n)
      bound (mkSizedList (binary_of_module m))) = Some (m, nil).
Proof.
  intro Codecs.
  destruct Codecs as [Types Imports Functions Tables Memories Globals Exports
    Start Elements DataCount Codes Data].
  revert bound. rewrite <- (List.app_nil_r (binary_of_module m)).
  unfold binary_of_module. rewrite <- !List.app_assoc. intro bound.
  set (tdata := only_if_non_nil binary_of_datasec (mod_datas m) ++ nil).
  set (tcode := only_if_non_nil binary_of_codesec (mod_funcs m) ++ tdata).
  set (tcount := only_if_non_nil
    (fun _ => binary_of_datacountsec (mod_datas m)) (mod_funcs m) ++ tcode).
  set (telem := only_if_non_nil binary_of_elemsec (mod_elems m) ++ tcount).
  set (tstart := only_if_non_none binary_of_startsec (mod_start m) ++ telem).
  set (texport := only_if_non_nil binary_of_exportssec (mod_exports m) ++ tstart).
  set (tglobal := only_if_non_nil binary_of_globalsec (mod_globals m) ++ texport).
  set (tmem := only_if_non_nil binary_of_memsec (mod_mems m) ++ tglobal).
  set (ttable := only_if_non_nil binary_of_tablesec (mod_tables m) ++ tmem).
  set (tfunc := only_if_non_nil binary_of_funcsec (mod_funcs m) ++ ttable).
  set (timport := only_if_non_nil binary_of_importsec (mod_imports m) ++ tfunc).
  set (ttype := only_if_non_nil binary_of_typesec (mod_types m) ++ timport).
  unfold parse_module, parse_module_sections_after.
  rewrite observe_guardM_option.
  match goal with
  | |- context [observe_leb (runParser ?p bound ?input)] =>
    assert (Sections : observe_leb (runParser p bound input) =
      Some ((tt, section_option (mod_types m),
        section_option (mod_imports m),
        (match mod_funcs m with nil => None | _ :: _ =>
          Some (List.map modfunc_type (mod_funcs m)) end),
        section_option (mod_tables m), section_option (mod_mems m),
        section_option (mod_globals m), section_option (mod_exports m),
        mod_start m, section_option (mod_elems m),
        (match mod_funcs m with nil => None | _ :: _ =>
          Some (N.of_nat (List.length (mod_datas m))) end),
        (match mod_funcs m with nil => None | _ :: _ =>
          Some (untyped_functions (mod_funcs m)) end),
        section_option (mod_datas m)), nil))
  end.
  {
    apply observe_custom_after_empty.
    eapply observe_andm_success with (tail := tdata).
    2: { intro tb. unfold tdata.
      eapply optional_wrapped_section_encode with
        (xs := mod_datas m) (encode := binary_of_datasec).
      - intros suffix sb. exact (Data suffix n sb).
      - intro suffix. module_tail_head.
      - exact I.
      - exact I. }
    eapply observe_andm_success with (tail := tcode).
    2: { intro tb. unfold tcode.
      eapply optional_wrapped_section_encode with
        (xs := mod_funcs m) (encode := binary_of_codesec).
      - intros suffix sb. exact (Codes suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tdata. module_tail_head.
      - unfold tdata. module_tail_head. }
    eapply observe_andm_success with (tail := tcount).
    2: { intro tb. unfold tcount.
      eapply optional_wrapped_section_encode with
        (xs := mod_funcs m)
        (encode := fun _ => binary_of_datacountsec (mod_datas m)).
      - intros suffix sb. exact (DataCount suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tcode, tdata. module_tail_head.
      - unfold tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := telem).
    2: { intro tb. unfold telem.
      eapply optional_wrapped_section_encode with
        (xs := mod_elems m) (encode := binary_of_elemsec).
      - intros suffix sb. exact (Elements suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tcount, tcode, tdata. module_tail_head.
      - unfold tcount, tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := tstart).
    2: { intro tb. unfold tstart.
      apply optional_startsec_encode; [exact Start | |].
      - unfold telem, tcount, tcode, tdata. module_tail_head.
      - unfold telem, tcount, tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := texport).
    2: { intro tb. unfold texport.
      eapply optional_wrapped_section_encode with
        (xs := mod_exports m) (encode := binary_of_exportssec).
      - intros suffix sb. exact (Exports suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tstart, telem, tcount, tcode, tdata. module_tail_head.
      - unfold tstart, telem, tcount, tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := tglobal).
    2: { intro tb. unfold tglobal.
      eapply optional_wrapped_section_encode with
        (xs := mod_globals m) (encode := binary_of_globalsec).
      - intros suffix sb. exact (Globals suffix n sb).
      - intro suffix. module_tail_head.
      - unfold texport, tstart, telem, tcount, tcode, tdata. module_tail_head.
      - unfold texport, tstart, telem, tcount, tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := tmem).
    2: { intro tb. unfold tmem.
      eapply optional_wrapped_section_encode with
        (xs := mod_mems m) (encode := binary_of_memsec).
      - intros suffix sb. exact (Memories suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head.
      - unfold tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head. }
    eapply observe_andm_success with (tail := ttable).
    2: { intro tb. unfold ttable.
      eapply optional_wrapped_section_encode with
        (xs := mod_tables m) (encode := binary_of_tablesec).
      - intros suffix sb. exact (Tables suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tmem, tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head.
      - unfold tmem, tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head. }
    eapply observe_andm_success with (tail := tfunc).
    2: { intro tb. unfold tfunc.
      eapply optional_wrapped_section_encode with
        (xs := mod_funcs m) (encode := binary_of_funcsec).
      - intros suffix sb. exact (Functions suffix n sb).
      - intro suffix. module_tail_head.
      - unfold ttable, tmem, tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head.
      - unfold ttable, tmem, tglobal, texport, tstart, telem, tcount, tcode, tdata.
        module_tail_head. }
    eapply observe_andm_success with (tail := timport).
    2: { intro tb. unfold timport.
      eapply optional_wrapped_section_encode with
        (xs := mod_imports m) (encode := binary_of_importsec).
      - intros suffix sb. exact (Imports suffix n sb).
      - intro suffix. module_tail_head.
      - unfold tfunc, ttable, tmem, tglobal, texport, tstart, telem, tcount,
          tcode, tdata. module_tail_head.
      - unfold tfunc, ttable, tmem, tglobal, texport, tstart, telem, tcount,
          tcode, tdata. module_tail_head. }
    eapply observe_andm_success with (tail := ttype).
    2: { intro tb. unfold ttype.
      eapply optional_wrapped_section_encode with
        (xs := mod_types m) (encode := binary_of_typesec).
      - intros suffix sb. exact (Types suffix n sb).
      - intro suffix. module_tail_head.
      - unfold timport, tfunc, ttable, tmem, tglobal, texport, tstart, telem,
          tcount, tcode, tdata. module_tail_head.
      - unfold timport, tfunc, ttable, tmem, tglobal, texport, tstart, telem,
          tcount, tcode, tdata. module_tail_head. }
    reflexivity.
  }
  fold tdata tcode tcount telem tstart texport tglobal tmem ttable tfunc
    timport ttype in Sections.
  rewrite Sections. cbn [option_map].
  rewrite !section_option_list, !section_option_map_list.
  destruct m as [types funcs tables mems globals elems datas start imports exports].
  cbn [mod_types mod_funcs mod_tables mod_mems mod_globals mod_elems mod_datas
    mod_start mod_imports mod_exports].
  destruct funcs as [|f fs].
  - reflexivity.
  - cbn [option_to_list datacount_agree datacount_presence_agree].
    rewrite recombine_module_functions.
    unfold untyped_functions. rewrite !List.length_map.
    rewrite Nat.eqb_refl, N.eqb_refl. reflexivity.
Qed.

(** Printing a successfully parsed module and parsing it again preserves the
    module, not necessarily the original bytes (encodings need not be canonical).
    The composition and module encoder are proved, but the module image lemma
    remains admitted: this is not yet an established end-to-end guarantee. *)
Theorem run_parse_module_roundtrip bs m :
  run_parse_module bs = Some m ->
  run_parse_module (binary_of_module m) = Some m.
Proof.
  intro Parsed. unfold run_parse_module in *.
  apply run_option_observe in Parsed.
  apply parse_module_sections_image in Parsed.
  apply run_option_observe.
  now apply parse_module_sections_encode.
Qed.

(** Every lane byte produced by parsing can be printed and parsed again,
    including bytes with the high bit set.  Lane bounds for a particular SIMD
    instruction are a separate validation concern. *)
Lemma run_laneidx_byte_roundtrip b :
  @run option _ _ _ _ Byte.byte tokBytes laneidx
    (binary_of_laneidx (Byte.to_N b)) (fun _ => parse_laneidx) =
  Some (Byte.to_N b).
Proof.
  unfold binary_of_laneidx. rewrite Byte.of_to_N. reflexivity.
Qed.

Lemma run_number_type_roundtrip t :
  @run option _ _ _ _ Byte.byte tokBytes number_type
    (binary_of_number_type t :: nil) (fun _ => parse_number_type) = Some t.
Proof. destruct t; vm_compute; reflexivity. Qed.

Lemma run_vector_type_roundtrip t :
  @run option _ _ _ _ Byte.byte tokBytes vector_type
    (binary_of_vector_type t :: nil) (fun _ => parse_vector_type) = Some t.
Proof. destruct t; vm_compute; reflexivity. Qed.

Lemma run_reference_type_roundtrip t :
  @run option _ _ _ _ Byte.byte tokBytes reference_type
    (binary_of_reference_type t :: nil) (fun _ => parse_reference_type) = Some t.
Proof. destruct t; vm_compute; reflexivity. Qed.

Lemma run_splat_roundtrip sh :
  run_parse_be (binary_of_be (BI_splat_vec sh)) = Some (BI_splat_vec sh).
Proof.
  destruct sh as [i | f]; [destruct i | destruct f]; vm_compute; reflexivity.
Qed.

(** This covers all successfully parsed single-byte instructions, not just a
    hand-selected list of arithmetic opcodes. *)
Lemma run_single_byte_instruction_roundtrip b be :
  run_parse_be (b :: nil) = Some be ->
  run_parse_be (binary_of_be be) = Some be.
Proof.
  destruct b; intro H; vm_compute in H; try discriminate;
    inversion H; subst; vm_compute; reflexivity.
Qed.

Local Open Scope list_scope.
