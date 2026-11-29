(** Address-width operations used by validation, reduction and the interpreter. *)
From Wasm Require Import datatypes.
From Stdlib Require Import ZArith NArith.

Module Addressing.

Include AddressTypes.

Definition address_value_type (a: address_type) : value_type :=
  T_num (match a with AT_i32 => T_i32 | AT_i64 => T_i64 end).

(** Copy lengths use the smaller width; segment offsets and lengths stay i32. *)
Definition copy_address_type (dst src: address_type) : address_type :=
  match dst, src with
  | AT_i64, AT_i64 => AT_i64
  | _, _ => AT_i32
  end.

Definition address_of_value (a: address_type) (v: value_num) : option N :=
  match a, v with
  | AT_i32, VAL_int32 n => Some (Wasm_int.N_of_uint i32m n)
  | AT_i64, VAL_int64 n => Some (Wasm_int.N_of_uint i64m n)
  | _, _ => None
  end.

Definition value_of_address (a: address_type) (n: N) : value_num :=
  match a with
  | AT_i32 => VAL_int32 (Wasm_int.int_of_Z i32m (Z.of_N n))
  | AT_i64 => VAL_int64 (Wasm_int.int_of_Z i64m (Z.of_N n))
  end.

Definition grow_failure (a: address_type) : value_num :=
  value_of_address a (address_bound a - 1).

Definition offset_valid (a: address_type) (offset: N) : bool :=
  N.ltb offset (address_bound a).

Lemma offset_valid_zero a : is_true (offset_valid a 0).
Proof. destruct a; vm_compute; reflexivity. Qed.

#[global] Hint Resolve offset_valid_zero : core.

End Addressing.
