(** Boundary regressions for production Memory64 validation and codecs. *)
From Wasm Require Import datatypes addressing
  binary_format_parser binary_format_printer check_toks.
From Stdlib Require Import Strings.Byte NArith List.
Import ListNotations.
Import Addressing.
Open Scope N_scope.

Definition lim (minimum: N) (maximum: option N) : limits :=
  {| lim_min := minimum; lim_max := maximum |}.

Example memory64_maximum :
  memtype_valid (Build_memory_type
    (lim 281474976710656 (Some 281474976710656)) AT_i64) = true.
Proof. vm_compute. reflexivity. Qed.

Example memory64_excess :
  memtype_valid (Build_memory_type (lim 281474976710657 None) AT_i64) = false.
Proof. vm_compute. reflexivity. Qed.

Example memory32_rejects_wide_limits :
  memtype_valid (Build_memory_type (lim 65537 None) AT_i32) = false.
Proof. vm_compute. reflexivity. Qed.

Example address64_above_4GiB :
  address_of_value AT_i64 (value_of_address AT_i64 4294967296) =
    Some 4294967296%N.
Proof. vm_compute. reflexivity. Qed.

Example address_width_mismatch :
  address_of_value AT_i32 (value_of_address AT_i64 1) = None.
Proof. vm_compute. reflexivity. Qed.

Example grow_failure64 :
  address_of_value AT_i64 (grow_failure AT_i64) =
    Some 18446744073709551615%N.
Proof. vm_compute. reflexivity. Qed.

Example offset64 :
  offset_valid AT_i64 4294967296 = true /\
  offset_valid AT_i32 4294967296 = false.
Proof. vm_compute. split; reflexivity. Qed.

Example copy_mixed_widths :
  copy_address_type AT_i32 AT_i64 = AT_i32 /\
  copy_address_type AT_i64 AT_i32 = AT_i32 /\
  copy_address_type AT_i64 AT_i64 = AT_i64.
Proof. repeat split. Qed.

Example parser_u64_maximum :
  check_toks [xff; xff; xff; xff; xff; xff; xff; xff; xff; x01]
    (fun n => parse_u64_as_N (n := n)) = Running.Singleton 18446744073709551615%N.
Proof. vm_compute. reflexivity. Qed.

Example parser_memory64_no_maximum :
  check_toks [x04; x81; x80; x04]
    (fun n => parse_memory_type (n := n)) =
  Running.Singleton (Build_memory_type (lim 65537 None) AT_i64).
Proof. vm_compute. reflexivity. Qed.

Example parser_memory64_with_maximum :
  check_toks [x05; x81; x80; x04; x82; x80; x04]
    (fun n => parse_memory_type (n := n)) =
  Running.Singleton (Build_memory_type (lim 65537 (Some 65538)) AT_i64).
Proof. vm_compute. reflexivity. Qed.

Example production_memory64_codec_round_trip :
  let mt := Build_memory_type
    (lim 281474976710656 (Some 281474976710656)) AT_i64 in
  check_toks (binary_of_memory_type mt)
    (fun n => parse_memory_type (n := n)) = Running.Singleton mt.
Proof. vm_compute. reflexivity. Qed.

Example table64_is_not_enabled :
  check_toks [x70; x04; x00]
    (fun n => parse_table_type (n := n)) = False.
Proof. vm_compute. reflexivity. Qed.

Example production_wide_memarg_codec_round_trip :
  let marg := Build_memarg 18446744073709551615 0 1 in
  check_toks (binary_of_memarg marg)
    (fun n => parse_memarg (n := n)) = Running.Singleton marg.
Proof. vm_compute. reflexivity. Qed.

Example parser_u64_rejects_overflow :
  check_toks [x80; x80; x80; x80; x80; x80; x80; x80; x80; x02]
    (fun n => parse_u64_as_N (n := n)) = False.
Proof. vm_compute. reflexivity. Qed.

Example parser_u64_rejects_excess_length :
  check_toks [x80; x80; x80; x80; x80; x80; x80; x80; x80; x80; x00]
    (fun n => parse_u64_as_N (n := n)) = False.
Proof. vm_compute. reflexivity. Qed.

Example parser_u64_allows_noncanonical_zero :
  check_toks [x80; x80; x80; x80; x80; x80; x80; x80; x80; x00]
    (fun n => parse_u64_as_N (n := n)) = Running.Singleton 0%N.
Proof. vm_compute. reflexivity. Qed.
