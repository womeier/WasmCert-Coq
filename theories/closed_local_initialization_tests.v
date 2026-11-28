(** Regression cases for canonical optional local-slot allocation. *)
From Stdlib Require Import List NArith.
From Wasm Require Import operations local_initialization closed_local_initialization_properties.
Import ListNotations.

Example closed_nonnullable_local_starts_uninitialized :
  runtime_local_slots nil nil [T_ref (Ref_type false HT_func)] = Some [None].
Proof. vm_compute. reflexivity. Qed.

Example unresolved_local_index_is_not_an_uninitialized_slot :
  runtime_local_slots nil nil [T_ref (Ref_type false (HT_type 0%N))] = None.
Proof. vm_compute. reflexivity. Qed.

Example source_bottom_has_no_local_slot :
  runtime_local_slots nil nil [T_bot] = None.
Proof. vm_compute. reflexivity. Qed.

Example nonnullable_local_cannot_be_read_before_write :
  check_local_init_sequence [BI_local_get 0%N] [false] = None.
Proof. vm_compute. reflexivity. Qed.

Example nonnullable_local_can_be_read_after_write :
  check_local_init_sequence [BI_local_set 0%N; BI_local_get 0%N] [false] =
    Some [true].
Proof. vm_compute. reflexivity. Qed.

Example block_join_does_not_export_local_initialization :
  check_local_init_sequence
    [BI_block (BT_valtype None) [BI_local_set 0%N]; BI_local_get 0%N] [false] =
    None.
Proof. vm_compute. reflexivity. Qed.
