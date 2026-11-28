(** Final element wire types and directional value covariance. These tests do
    not make table declarations variant or interpret source indices as IDs. *)
From Stdlib Require Import List Strings.Byte NArith ZArith.
From parseque Require Import Parseque.
From Wasm Require Import datatypes binary_format_parser binary_format_printer
  instantiation_func operations type_checker.

Definition element_bytes_run bs :=
  binary_format_parser.run bs (fun n =>
    (parse_module_element :
      Parser (SizedList Byte.byte) Byte.byte option module_element n)).
Definition element_zero_offset :=
  BI_const_num (VAL_int32 (Wasm_int.Int32.repr 0%Z)) :: nil.
Definition nonnull_function_ref := Ref_type false HT_func.

Example legacy_element_flag0_nonnull :
  element_bytes_run (x00 :: x41 :: x00 :: x0b :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil
    (ME_active 0%N element_zero_offset)).
Proof. vm_compute. reflexivity. Qed.

Example legacy_element_flag1_nonnull :
  element_bytes_run (x01 :: x00 :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil ME_passive).
Proof. vm_compute. reflexivity. Qed.

Example legacy_element_flag2_nonnull :
  element_bytes_run (x02 :: x00 :: x41 :: x00 :: x0b :: x00 :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil
    (ME_active 0%N element_zero_offset)).
Proof. vm_compute. reflexivity. Qed.

Example legacy_element_flag3_nonnull :
  element_bytes_run (x03 :: x00 :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil ME_declarative).
Proof. vm_compute. reflexivity. Qed.

Example expression_element_flag4_stays_nullable :
  element_bytes_run (x04 :: x41 :: x00 :: x0b :: x00 :: nil) =
  Some (Build_module_element T_funcref nil (ME_active 0%N element_zero_offset)).
Proof. vm_compute. reflexivity. Qed.

Example explicit_element_flag5_stays_nullable :
  element_bytes_run (x05 :: x70 :: x00 :: nil) =
  Some (Build_module_element T_funcref nil ME_passive).
Proof. vm_compute. reflexivity. Qed.

Example explicit_element_flag6_nonnull :
  element_bytes_run (x06 :: x00 :: x41 :: x00 :: x0b :: x64 :: x70 :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil
    (ME_active 0%N element_zero_offset)).
Proof. vm_compute. reflexivity. Qed.

Example explicit_element_flag7_stays_nullable :
  element_bytes_run (x07 :: x63 :: x70 :: x00 :: nil) =
  Some (Build_module_element T_funcref nil ME_declarative).
Proof. vm_compute. reflexivity. Qed.

Example padded_legacy_flag_preserves_nonnull_type :
  element_bytes_run (x80 :: x00 :: x41 :: x00 :: x0b :: x00 :: nil) =
  Some (Build_module_element nonnull_function_ref nil
    (ME_active 0%N element_zero_offset)).
Proof. vm_compute. reflexivity. Qed.

Definition one_function_element rt :=
  Build_module_element rt ((BI_ref_func 0%N :: nil) :: nil)
    (ME_active 0%N element_zero_offset).

Example nonnull_function_element_uses_legacy_printer :
  binary_of_module_elem (one_function_element nonnull_function_ref) =
    x00 :: x41 :: x00 :: x0b :: x01 :: x00 :: nil.
Proof. vm_compute. reflexivity. Qed.

Example nullable_function_element_does_not_narrow_in_printer :
  binary_of_module_elem (one_function_element T_funcref) =
    x06 :: x00 :: x41 :: x00 :: x0b :: x70 :: x01 :: xd2 :: x00 :: x0b :: nil.
Proof. vm_compute. reflexivity. Qed.

Example both_element_printer_nullabilities_roundtrip rt :
  rt = nonnull_function_ref \/ rt = T_funcref ->
  element_bytes_run (binary_of_module_elem (one_function_element rt)) =
    Some (one_function_element rt).
Proof. intros [Equal|Equal]; subst rt; vm_compute; reflexivity. Qed.

Definition element_test_table (rt : reference_type) : table_type :=
  Build_table_type (Build_limits 1%N None) rt.
Definition element_test_context actual expected : t_context :=
  Build_t_context nil nil (element_test_table expected :: nil) nil nil
    (actual :: nil) nil nil nil None nil nil nil.
Definition element_init_check actual expected :=
  b_e_type_checker (element_test_context actual expected)
    (BI_table_init 0%N 0%N :: nil)
    (Tf (T_num T_i32 :: T_num T_i32 :: T_num T_i32 :: nil) nil).

Example nonnull_segment_to_nullable_table_valid :
  element_init_check nonnull_function_ref T_funcref = true.
Proof. vm_compute. reflexivity. Qed.

Example nullable_segment_to_nonnull_table_invalid :
  element_init_check T_funcref nonnull_function_ref = false.
Proof. vm_compute. reflexivity. Qed.

Example unrelated_segment_heap_invalid :
  element_init_check (Ref_type false HT_extern) T_funcref = false.
Proof. vm_compute. reflexivity. Qed.

Example declared_nonnull_segment_rejects_null_initializer :
  module_elem_type_checker
    (element_test_context nonnull_function_ref nonnull_function_ref)
    (Build_module_element nonnull_function_ref
      ((BI_ref_null HT_func :: nil) :: nil)
      (ME_active 0%N element_zero_offset)) = false.
Proof. vm_compute. reflexivity. Qed.

Example table_import_declarations_remain_invariant :
  import_subtyping (ET_table (element_test_table nonnull_function_ref))
    (ET_table (element_test_table T_funcref)) = false.
Proof. vm_compute. reflexivity. Qed.
