(** LEB128 integer encoding and parsing.
    [leb128_properties] proves roundtrips for these encoders and the
    option/Parseque parsers, including preservation of an arbitrary suffix. *)
(* https://en.wikipedia.org/wiki/LEB128 *)
From Stdlib Require Import ZArith Init.Byte.
From parseque Require Import Parseque.

Definition make_msb_one (b : byte) : byte :=
  let '(b1, (b2, (b3, (b4, (b5, (b6, (b7, _))))))) := Byte.to_bits b in
  Byte.of_bits (b1, (b2, (b3, (b4, (b5, (b6, (b7, true))))))).

Definition make_msb_zero (b : byte) : byte :=
  let '(b1, (b2, (b3, (b4, (b5, (b6, (b7, _))))))) := Byte.to_bits b in
  Byte.of_bits (b1, (b2, (b3, (b4, (b5, (b6, (b7, false))))))).

(** A payload byte and a structurally recursive base-128 writer.  The bit-size
    fuel is a conservative bound on the number of groups, not on the value;
    encoding large indices therefore does not construct unary integers. *)
Definition payload_byte (n : N) : byte :=
  match Byte.of_N (N.modulo n 128) with
  | Some b => b
  | None => x00 (* the remainder is always in range *)
  end.

Fixpoint write_unsigned (fuel : nat) (n : N) : list byte :=
  match fuel with
  | O => payload_byte n :: nil
  | S fuel' =>
      if N.ltb n 128 then payload_byte n :: nil
      else make_msb_one (payload_byte n) :: write_unsigned fuel' (N.div n 128)
  end.

Definition encode_unsigned (n : N) : list byte :=
  write_unsigned (N.to_nat (N.size n)) n.

Fixpoint write_signed (fuel : nat) (z : Z) : list byte :=
  let b := payload_byte (Z.to_N (Z.modulo z 128)) in
  match fuel with
  | O => b :: nil
  | S fuel' =>
      if andb (Z.leb (-64) z) (Z.ltb z 64) then b :: nil
      else make_msb_one b :: write_signed fuel' (Z.div z 128)
  end.

Definition encode_signed (z : Z) : list byte :=
  write_signed (N.to_nat (N.size (Z.to_N (Z.abs z)))) z.

Section Language.

  Context
    {Toks : nat -> Type} `{Sized Toks byte}
    {M : Type -> Type} `{RawMonad M} `{RawAlternative M}.
  
  Definition byte_parser A n := Parser Toks byte M A n.

  Definition byte_as_N {n} : byte_parser N n :=
    Stdlib.Strings.Byte.to_N <$> anyTok.

  (* parse a final byte *)
  Definition parse_unsigned_end {n} : byte_parser N n :=
    guardM
      (fun b =>
        let '(_, (_, (_, (_, (_, (_, (_, msb))))))) := Byte.to_bits b in
        if msb then None else Some (Stdlib.Strings.Byte.to_N b))
      anyTok.

  (* parse a non-final byte *)
  Definition parse_unsigned_ctd {n} : byte_parser N n :=
    guardM
      (fun b =>
       let '(b1, (b2, (b3, (b4, (b5, (b6, (b7, msb))))))) := Byte.to_bits b in
       if msb then Some (Stdlib.Strings.Byte.to_N (make_msb_zero b))
       else None)
      anyTok.

  Section Unsigned_sec.

    Record Unsigned (n : nat) : Type := MkUnsigned
    { _unsigned : byte_parser N n;
    }.
    
    Arguments MkUnsigned {_}.
    
    Context
      {Tok : Type} {A B : Type} {n : nat}.

    Definition unsigned_step : [ Box Unsigned :-> Unsigned ] := fun _ rec =>
      let aux := Induction.map _unsigned _ rec in
      let unsigned_ :=
        parse_unsigned_end <|>
        (((fun lsb rest => N.add lsb (N.mul 128%N rest)) <$> parse_unsigned_ctd) <*> aux) in
      MkUnsigned unsigned_.

    Definition parse_unsigned_aux : [ Unsigned ] := Fix Unsigned unsigned_step.
    
    (** top-level function *)
    Definition parse_unsigned : [ byte_parser N ] :=
      fun n => _unsigned n (parse_unsigned_aux n).

  End Unsigned_sec.

Definition sub_2_7 (k : N) :=
  Z.sub (Z_of_N k) 128%Z.

(* parse a non-final byte *)
Definition parse_signed_end {n} : byte_parser Z n :=
guardM
  (fun b =>
    let '(_, (_, (_, (_, (_, (_, (b7, b8))))))) := Byte.to_bits b in
    if b8 then None
    else if b7 then  Some (sub_2_7 (Stdlib.Strings.Byte.to_N b))
    else Some (Z_of_N (Stdlib.Strings.Byte.to_N b)))
  anyTok.

(* parse a final byte *)
Definition parse_signed_ctd {n} : byte_parser Z n :=
  guardM
    (fun b =>
      let '(_, (_, (_, (_, (_, (_, (_, msb))))))) := Byte.to_bits b in
      if msb then Some (sub_2_7 (Stdlib.Strings.Byte.to_N b))
      else None)
    anyTok.

Section Signed_sec.

  Record Signed (n : nat) : Type := MkSigned
  { _signed : byte_parser Z n;
  }.
    
  Arguments MkUnsigned {_}.
    
  Context
    {Tok : Type} {A B : Type} {n : nat}.
    
    Definition signed_step : [ Box Signed :-> Signed ] := fun _ rec =>
      let aux := Induction.map _signed _ rec in
      let signed_ :=
        parse_signed_end <|>
        (((fun lsb rest => Zplus lsb (Zmult 128%Z rest)) <$> parse_signed_ctd) <*> aux) in
      MkSigned _ signed_.

    Definition signed_aux : [ Signed ] := Fix Signed signed_step.
    
    Definition parse_signed : [ byte_parser Z ] := fun n => _signed n (signed_aux n).
    
  End Signed_sec.

End Language.
