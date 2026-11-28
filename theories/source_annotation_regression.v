(** Unreachable stack polymorphism does not validate an unknown source type. *)
From Stdlib Require Import List NArith String.
From Wasm Require Import instantiation_func module_validation_complete
  source_annotation_validity binary_format_module_roundtrip
  binary_format_module_complete binary_format_printer binary_format_parser.
Import ListNotations.
Open Scope N_scope.

Definition annotation_test_module body :=
  Build_module [[Sub_type true [] (Comp_func (Tf [] []))]]
    [Build_module_func 0 [] body] [] [] [] [] [] None [] [].

Definition annotation_bad_type := T_ref (Ref_type true (HT_type 99)).
Definition annotation_good_type := T_ref (Ref_type true (HT_type 0)).

Definition annotation_bad_block :=
  annotation_test_module
    [BI_block (BT_valtype (Some annotation_bad_type)) [BI_unreachable]; BI_drop].

Example annotation_bad_block_rejected :
  module_type_checker annotation_bad_block =
    (None, "inconsistent closed module type signatures"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_bad_block_is_not_source_valid :
  ~ module_annotations_valid annotation_bad_block.
Proof.
  intro Valid; apply module_annotations_validb_correct in Valid.
  vm_compute in Valid; discriminate.
Qed.

Example annotation_bad_block_has_no_module_typing imports exports :
  ~ module_typing annotation_bad_block imports exports.
Proof.
  intro Typed; apply module_type_checker_complete in Typed.
  rewrite annotation_bad_block_rejected in Typed; discriminate.
Qed.

Example annotation_bad_select_rejected :
  module_type_checker (annotation_test_module
    [BI_unreachable; BI_select (Some [annotation_bad_type]); BI_drop]) =
      (None, "inconsistent closed module type signatures"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_bad_loop_rejected :
  module_type_checker (annotation_test_module
    [BI_loop (BT_valtype (Some annotation_bad_type)) [BI_unreachable]; BI_drop]) =
      (None, "inconsistent closed module type signatures"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_bad_if_rejected :
  module_type_checker (annotation_test_module
    [BI_unreachable;
     BI_if (BT_valtype (Some annotation_bad_type)) [BI_unreachable] [BI_unreachable];
     BI_drop]) =
      (None, "inconsistent closed module type signatures"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_nested_bad_select_rejected :
  module_type_checker (annotation_test_module
    [BI_block (BT_valtype None)
      [BI_unreachable; BI_select (Some [annotation_bad_type]); BI_drop]]) =
      (None, "inconsistent closed module type signatures"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_internal_bottom_not_source_valid :
  ~ source_annotation_valid [] T_bot.
Proof. simpl; tauto. Qed.

Example annotation_known_index_accepted :
  module_type_checker (annotation_test_module
    [BI_block (BT_valtype (Some annotation_good_type)) [BI_unreachable]; BI_drop]) =
      (Some ([], []), "ok"%string).
Proof. vm_compute; reflexivity. Qed.

Example annotation_known_select_accepted :
  module_type_checker (annotation_test_module
    [BI_unreachable; BI_select (Some [annotation_good_type]); BI_drop]) =
      (Some ([], []), "ok"%string).
Proof. vm_compute; reflexivity. Qed.

(** This is valid binary syntax and must fail validation, not decoding. *)
Example annotation_bad_block_binary_decodes :
  run_parse_module (binary_of_module annotation_bad_block) = Some annotation_bad_block.
Proof. vm_compute; reflexivity. Qed.
