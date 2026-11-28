(* Actual struct allocation binary opcode round trips and decoder boundaries.
   This is an instruction codec theorem, not whole-module codec correctness. *)
From Wasm Require Import datatypes binary_format_parser binary_format_printer.
From Stdlib Require Import List NArith Strings.Byte.
Import ListNotations.

Example struct_new_index_boundary_roundtrips :
  Forall (fun instruction =>
    run_parse_be (binary_of_be instruction) = Some instruction)
    (List.concat (List.map (fun index =>
      [BI_struct_new false index; BI_struct_new true index])
      [0%N; 63%N; 64%N; 127%N; 128%N; 4294967295%N])).
Proof.
  cbn [List.map List.concat List.app].
  repeat (apply Forall_cons; [vm_compute; reflexivity|]).
  constructor.
Qed.

Example struct_new_accepts_padded_index :
  run_parse_be [xfb; x00; x80; x00] = Some (BI_struct_new false 0%N).
Proof. vm_compute. reflexivity. Qed.

Example struct_new_default_accepts_padded_subopcode :
  run_parse_be [xfb; x81; x00; x00] = Some (BI_struct_new true 0%N).
Proof. vm_compute. reflexivity. Qed.

Example struct_new_rejects_truncated_index :
  run_parse_be [xfb; x00; x80] = None.
Proof. vm_compute. reflexivity. Qed.

Example struct_new_rejects_u32_overflow :
  run_parse_be [xfb; x00; x80; x80; x80; x80; x10] = None.
Proof. vm_compute. reflexivity. Qed.

Example struct_new_rejects_trailing_opcode :
  run_parse_be [xfb; x00; x00; x01] = None.
Proof. vm_compute. reflexivity. Qed.

Example struct_access_index_boundary_roundtrips :
  Forall (fun instruction =>
    run_parse_be (binary_of_be instruction) = Some instruction)
    (List.concat (List.map (fun index =>
      [BI_struct_get None index index;
       BI_struct_get (Some SX_S) index index;
       BI_struct_get (Some SX_U) index index;
       BI_struct_set index index])
      [0%N; 63%N; 64%N; 127%N; 128%N; 4294967295%N])).
Proof.
  cbn [List.map List.concat List.app].
  repeat (apply Forall_cons; [vm_compute; reflexivity|]).
  constructor.
Qed.

Example struct_get_accepts_padded_opcode_type_field :
  run_parse_be [xfb; x82; x00; x80; x00; x80; x00] =
    Some (BI_struct_get None 0%N 0%N).
Proof. vm_compute. reflexivity. Qed.

Example struct_set_rejects_truncated_field :
  run_parse_be [xfb; x05; x00; x80] = None.
Proof. vm_compute. reflexivity. Qed.

Example struct_get_rejects_field_overflow :
  run_parse_be [xfb; x04; x00; x80; x80; x80; x80; x10] = None.
Proof. vm_compute. reflexivity. Qed.
