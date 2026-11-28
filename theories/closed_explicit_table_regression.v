(** Explicit non-null table initializers are values, not implicit nulls. *)
From Stdlib Require Import List NArith.
From Wasm Require Import typing instantiation_spec.
Import ListNotations.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.
Variable s : store_record.

Definition nonnull_extern_table : closed_table_type :=
  Build_table_type (Build_limits 1%N None)
    (Closed_ref false (CH_abstract HT_extern)).

Example explicit_nonnull_table_is_typed :
  tableinst_typing s
    (gen_table_instance nonnull_extern_table (VAL_ref_extern 0%N)) =
  Some nonnull_extern_table.
Proof. reflexivity. Qed.

Example null_is_not_a_nonnull_table_initializer :
  tableinst_typing s
    (gen_table_instance nonnull_extern_table (VAL_ref_null HT_extern)) = None.
Proof. reflexivity. Qed.

Example absent_explicit_nonnull_initializer_has_no_default :
  close_table_initial s.(s_types) []
    (Build_table_type (Build_limits 1%N None) (Ref_type false HT_extern)) = None.
Proof. reflexivity. Qed.

Example unresolved_empty_table_descriptor_is_not_valid :
  tableinst_typing s
    (Build_tableinst
      (Build_table_type (Build_limits 0%N None)
        (Closed_ref false (CH_defined (CT_rec 0%N)))) []) = None.
Proof. reflexivity. Qed.
End Host.
