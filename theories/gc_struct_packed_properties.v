(** Concrete boundary regressions for the read/write payload operations.
    Main binary instruction enablement is a separate integration. *)
From Wasm Require Import datatypes operations.
From Stdlib Require Import List ZArith.
Import ListNotations.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Definition integer (z : Z) : value :=
  VAL_num (VAL_int32 (Wasm_int.Int32.repr z)).

Definition packed_roundtrip width signed input expected : Prop :=
  match pack_field_value (ST_packed width) (integer input) with
  | Some payload =>
      unpack_struct_field (ST_packed width) (Some signed) payload =
        Some (integer expected)
  | None => False
  end.

Example packed_i8_signed_boundaries :
  Forall (fun '(input, expected) => packed_roundtrip PT_i8 SX_S input expected)
    [(-2147483648, 0); (-65537, -1); (-129, 127); (-128, -128);
     (-1, -1); (0, 0); (127, 127); (128, -128); (255, -1);
     (256, 0); (65535, -1); (65536, 0)]%Z.
Proof.
  repeat (apply Forall_cons; [vm_compute; reflexivity|]). constructor.
Qed.

Example packed_i8_unsigned_boundaries :
  Forall (fun '(input, expected) => packed_roundtrip PT_i8 SX_U input expected)
    [(-2147483648, 0); (-65537, 255); (-1, 255); (0, 0);
     (127, 127); (128, 128); (255, 255); (256, 0); (65535, 255)]%Z.
Proof.
  repeat (apply Forall_cons; [vm_compute; reflexivity|]). constructor.
Qed.

Example packed_i16_signed_boundaries :
  Forall (fun '(input, expected) => packed_roundtrip PT_i16 SX_S input expected)
    [(-2147483648, 0); (-65537, -1); (-32769, 32767); (-32768, -32768);
     (-1, -1); (0, 0); (32767, 32767); (32768, -32768);
     (65535, -1); (65536, 0); (2147483647, -1)]%Z.
Proof.
  repeat (apply Forall_cons; [vm_compute; reflexivity|]). constructor.
Qed.

Example packed_i16_unsigned_boundaries :
  Forall (fun '(input, expected) => packed_roundtrip PT_i16 SX_U input expected)
    [(-2147483648, 0); (-65537, 65535); (-1, 65535); (0, 0);
     (32767, 32767); (32768, 32768); (65535, 65535); (65536, 0)]%Z.
Proof.
  repeat (apply Forall_cons; [vm_compute; reflexivity|]). constructor.
Qed.

Example packed_read_requires_signedness :
  unpack_struct_field (ST_packed PT_i8) None (integer 1) = None.
Proof. reflexivity. Qed.

Example unpacked_read_forbids_signedness :
  unpack_struct_field (ST_value (CV_num T_i32)) (Some SX_S) (integer 1) = None.
Proof. reflexivity. Qed.

End Host.
