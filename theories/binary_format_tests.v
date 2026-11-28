(** Tests for the binary parser. **)
From Stdlib Require Import Strings.Byte ZArith.
From parseque Require Import Parseque.
From Wasm Require Import binary_format_parser binary_format_printer
                         binary_format_parser_properties
                         datatypes_properties check_toks.

Local Open Scope list_scope.

(** A vector's u32 length may have a non-minimal LEB128 representation.
    In particular, a padded zero length must not require an element parser
    to consume a token.  These tests use the actual whole-module parser. *)
Definition empty_module_header : list Byte.byte :=
  x00 :: x61 :: x73 :: x6d :: x01 :: x00 :: x00 :: x00 :: nil.

(** Unlike a collection of concrete [vm_compute] examples, this checks the
    recursive codec for every nesting depth and every representable index.
    Both omitted and explicit else branches occur at every successor depth. *)
Fixpoint nested_control_codec_case (depth : nat) (index : N) :
    basic_instruction :=
  match depth with
  | O => BI_local_get index
  | S depth =>
      BI_block (BT_id index)
        (BI_if (BT_valtype None)
          (BI_if (BT_valtype None)
            (nested_control_codec_case depth index :: nil) nil :: nil)
          (BI_loop (BT_id index) (BI_local_get index :: nil) :: nil) :: nil)
  end.

Lemma nested_control_case_prefix_codec depth index :
  (index <= 4294967295)%N ->
  instruction_prefix_codec (nested_control_codec_case depth index).
Proof.
  intro Range. induction depth as [|depth IH].
  - exact (instruction_prefix_codec_variable VLocalGet index Range).
  - cbn [nested_control_codec_case].
    apply instruction_prefix_codec_block; [exact Range |].
    constructor; [|constructor].
    apply instruction_prefix_codec_if; [exact I | |].
    + constructor; [|constructor].
      apply instruction_prefix_codec_if; [exact I | |constructor].
      constructor; [exact IH |constructor].
    + constructor; [|constructor].
      apply instruction_prefix_codec_loop; [exact Range |].
      constructor; [|constructor].
      exact (instruction_prefix_codec_variable VLocalGet index Range).
Qed.

Lemma nested_control_cases_roundtrip depth index :
  (index <= 4294967295)%N ->
  run_parse_be (binary_of_be (nested_control_codec_case depth index)) =
    Some (nested_control_codec_case depth index).
Proof.
  intro Range. apply run_instruction_from_prefix_codec.
  now apply nested_control_case_prefix_codec.
Qed.

Lemma scalar_memory_cases_roundtrip opcode alignment offset :
  scalar_memory_opcode_valid opcode ->
  (alignment <= 4294967295)%N ->
  (offset <= 4294967295)%N ->
  let arg := {| memarg_align := alignment; memarg_offset := offset |} in
  run_parse_be (binary_of_be (scalar_memory_instruction opcode arg)) =
    Some (scalar_memory_instruction opcode arg).
Proof.
  intros Opcode Align Offset arg.
  apply run_instruction_from_prefix_codec.
  apply instruction_prefix_codec_scalar_memory; [exact Opcode |].
  split; assumption.
Qed.

Lemma bulk_memory_cases_roundtrip kind index :
  (index <= 4294967295)%N ->
  run_parse_be (binary_of_be (bulk_memory_instruction kind index)) =
    Some (bulk_memory_instruction kind index).
Proof.
  intro Index. apply run_instruction_from_prefix_codec.
  now apply instruction_prefix_codec_bulk_memory.
Qed.

Lemma vector_memory_cases_roundtrip opcode alignment offset :
  vector_memory_opcode_valid opcode ->
  (alignment <= 4294967295)%N ->
  (offset <= 4294967295)%N ->
  let arg := {| memarg_align := alignment; memarg_offset := offset |} in
  run_parse_be (binary_of_be (vector_memory_instruction opcode arg)) =
    Some (vector_memory_instruction opcode arg).
Proof.
  intros Opcode Align Offset arg.
  apply run_instruction_from_prefix_codec.
  apply instruction_prefix_codec_vector_memory; [exact Opcode |].
  split; assumption.
Qed.

Lemma vector_lane_cases_roundtrip opcode alignment offset lane :
  vector_lane_opcode_valid opcode ->
  (alignment <= 4294967295)%N ->
  (offset <= 4294967295)%N ->
  let arg := {| memarg_align := alignment; memarg_offset := offset |} in
  let be := vector_lane_instruction opcode arg (Byte.to_N lane) in
  run_parse_be (binary_of_be be) = Some be.
Proof.
  intros Opcode Align Offset arg be.
  apply run_instruction_from_prefix_codec.
  apply instruction_prefix_codec_vector_lane; [exact Opcode |].
  split; assumption.
Qed.

Lemma simd_opcode_cases_roundtrip kind opcode :
  simd_opcode_flag kind opcode = true ->
  run_parse_be (binary_of_be (simd_opcode_instruction kind opcode)) =
    Some (simd_opcode_instruction kind opcode).
Proof.
  intro Opcode. apply run_instruction_from_prefix_codec.
  now apply instruction_prefix_codec_simd_opcode.
Qed.

Lemma simd_lane_cases_roundtrip opcode lane :
  simd_lane_opcode_valid opcode ->
  let be := simd_lane_instruction opcode (Byte.to_N lane) in
  run_parse_be (binary_of_be be) = Some be.
Proof.
  intros Opcode be. apply run_instruction_from_prefix_codec.
  now apply instruction_prefix_codec_simd_lane.
Qed.

Lemma shuffle_cases_roundtrip bytes :
  List.length bytes = 16 ->
  let be := BI_vbinop (13%N, List.map Byte.to_N bytes) in
  run_parse_be (binary_of_be be) = Some be.
Proof.
  intros Count be. apply run_instruction_from_prefix_codec.
  now apply instruction_prefix_codec_shuffle.
Qed.

Lemma saturating_cases_roundtrip opcode :
  saturating_opcode_valid opcode ->
  run_parse_be (binary_of_be (saturating_instruction opcode)) =
    Some (saturating_instruction opcode).
Proof.
  intro Opcode. apply run_instruction_from_prefix_codec.
  now apply instruction_prefix_codec_saturating.
Qed.

(** Regrouping crosses a LEB128 width boundary and removes a zero-count group
    of another type.  The reparsing step uses the general code theorem. *)
Definition split_locals_code : list Byte.byte :=
  with_length
    (binary_of_vec binary_of_local
      ((127%nat, T_num T_i32) :: (0%nat, T_num T_i64) ::
        (1%nat, T_num T_i32) :: nil) ++
      binary_of_expr (BI_nop :: nil)).

Definition regrouped_locals_function (index : typeidx) : module_func :=
  {| modfunc_type := index;
     modfunc_locals := List.repeat (T_num T_i32) 128;
     modfunc_body := BI_nop :: nil |}.

Lemma split_locals_code_roundtrip index :
  let mf := regrouped_locals_function index in
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes module_func_without_type
    split_locals_code (fun _ => parse_code) =
    Some (modfunc_locals mf, modfunc_body mf) /\
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes module_func_without_type
    (binary_of_code mf) (fun _ => parse_code) =
    Some (modfunc_locals mf, modfunc_body mf).
Proof.
  intro mf.
  assert (Original :
    @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes module_func_without_type
      split_locals_code (fun _ => parse_code) =
      Some (modfunc_locals mf, modfunc_body mf)) by (vm_compute; reflexivity).
  split; [exact Original |].
  now apply run_code_roundtrip with (bs := split_locals_code).
Qed.

Lemma split_locals_code_section_roundtrip index :
  let functions := regrouped_locals_function index :: nil in
  let original := x0a :: with_length (x01 :: split_locals_code) in
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes (list module_func_without_type)
    original (fun _ => parse_codesec) = Some (untyped_functions functions) /\
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes (list module_func_without_type)
    (binary_of_codesec functions) (fun _ => parse_codesec) =
    Some (untyped_functions functions).
Proof.
  intros functions original.
  assert (Original :
    @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes (list module_func_without_type)
      original (fun _ => parse_codesec) = Some (untyped_functions functions))
    by (vm_compute; reflexivity).
  split; [exact Original |].
  now apply run_codesec_roundtrip with (bs := original).
Qed.

Lemma padded_empty_type_vector :
  run_parse_module
    (empty_module_header ++ (x01 :: x02 :: x80 :: x00 :: nil)) =
  run_parse_module empty_module_header.
Proof. vm_compute. reflexivity. Qed.

Lemma maximally_padded_empty_type_vector :
  run_parse_module
    (empty_module_header ++
      (x01 :: x05 :: x80 :: x80 :: x80 :: x80 :: x00 :: nil)) =
  run_parse_module empty_module_header.
Proof. vm_compute. reflexivity. Qed.

Lemma overlong_empty_type_vector_rejected :
  run_parse_module
    (empty_module_header ++
      (x01 :: x06 :: x80 :: x80 :: x80 :: x80 :: x80 :: x00 :: nil)) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma overflowing_type_vector_length_rejected :
  run_parse_module
    (empty_module_header ++
      (x01 :: x05 :: x80 :: x80 :: x80 :: x80 :: x10 :: nil)) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma undersized_type_section_rejected :
  run_parse_module
    (empty_module_header ++ (x01 :: x00 :: x00 :: nil)) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma oversized_type_section_rejected :
  run_parse_module
    (empty_module_header ++ (x01 :: x02 :: x00 :: nil)) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma type_section_cannot_consume_next_section :
  run_parse_module
    (empty_module_header ++
     (x01 :: x02 :: x00 :: x03 :: x01 :: x00 :: nil)) = None.
Proof. vm_compute. reflexivity. Qed.

(** Heap indices are unsigned indices encoded with signed LEB128. *)
Lemma heap_index_64 :
  run_parse_heap_typeidx (xc0 :: x00 :: nil) = Some 64%N.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_64_requires_positive_sign :
  run_parse_heap_typeidx (x40 :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_u32_max :
  run_parse_heap_typeidx (xff :: xff :: xff :: xff :: x0f :: nil) =
  Some 4294967295%N.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_padded_zero :
  run_parse_heap_typeidx (x80 :: x80 :: x80 :: x80 :: x00 :: nil) = Some 0%N.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_overlong_zero_rejected :
  run_parse_heap_typeidx (x80 :: x80 :: x80 :: x80 :: x80 :: x00 :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_overflow_rejected :
  run_parse_heap_typeidx (x80 :: x80 :: x80 :: x80 :: x10 :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_abstract_type_rejected :
  run_parse_heap_typeidx (x70 :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma heap_index_leftovers_rejected :
  run_parse_heap_typeidx (x00 :: x00 :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Open Scope list_scope.

(** Block type indices are nonnegative s33 values, not unsigned LEB128. *)
Lemma negative_block_type_index_rejected :
  run_parse_be (x02 :: x41 :: x0b :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma block_type_index_64_encoding :
  binary_of_block_type (BT_id 64%N) = (xc0 :: x00 :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma block_type_index_64_roundtrip :
  let be := BI_block (BT_id 64%N) nil in
  run_parse_be (binary_of_be be) = Some be.
Proof. vm_compute. reflexivity. Qed.

(** A lane immediate is one byte, even when its high bit is set. *)
Lemma lane_index_high_bit :
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes laneidx
    (x80 :: nil) (fun _ => parse_laneidx) = Some 128%N.
Proof. vm_compute. reflexivity. Qed.

Lemma lane_index_does_not_consume_leb_padding :
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes laneidx
    (x80 :: x00 :: nil) (fun _ => parse_laneidx) = None.
Proof. vm_compute. reflexivity. Qed.

Lemma extract_lane_byte_roundtrip :
  let be := BI_extract_vec (VS_i VSI_8_16) (Some SX_U) 128%N in
  run_parse_be (binary_of_be be) = Some be.
Proof. vm_compute. reflexivity. Qed.

Lemma signed_positive_sign_boundary :
  leb128.encode_signed 64%Z = (xc0 :: x00 :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma i32_positive_sign_boundary_roundtrip :
  let be := BI_const_num (VAL_int32 (Wasm_int.Int32.repr 64)) in
  run_parse_be (binary_of_be be) = Some be.
Proof. vm_compute. reflexivity. Qed.

Lemma signed_positive_boundaries :
  List.map leb128.encode_signed
    (63%Z :: 64%Z :: 127%Z :: 128%Z :: 8191%Z :: 8192%Z :: nil) =
  ((x3f :: nil) :: (xc0 :: x00 :: nil) :: (xff :: x00 :: nil) ::
   (x80 :: x01 :: nil) :: (xff :: x3f :: nil) ::
   (x80 :: xc0 :: x00 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma unsigned_group_boundaries_are_minimal :
  List.map leb128.encode_unsigned
    (127%N :: 128%N :: 16383%N :: 16384%N :: nil) =
  ((x7f :: nil) :: (x80 :: x01 :: nil) ::
   (xff :: x7f :: nil) :: (x80 :: x80 :: x01 :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma signed_negative_boundaries :
  List.map leb128.encode_signed
    ((-64)%Z :: (-65)%Z :: (-128)%Z :: (-8192)%Z :: (-8193)%Z :: nil) =
  ((x40 :: nil) :: (xbf :: x7f :: nil) :: (x80 :: x7f :: nil) ::
   (x80 :: x40 :: nil) :: (xff :: xbf :: x7f :: nil) :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma block_type_index_u32_max_roundtrip :
  let be := BI_block (BT_id 4294967295%N) nil in
  run_parse_be (binary_of_be be) = Some be.
Proof. vm_compute. reflexivity. Qed.

Lemma overflowing_block_type_index_rejected :
  run_parse_be
    (x02 :: x80 :: x80 :: x80 :: x80 :: x10 :: x0b :: nil) = None.
Proof. vm_compute. reflexivity. Qed.

Open Scope string_scope.
Import Stdlib.Strings.String.StringSyntax.
Open Scope list_scope.

Lemma test_unreachable : check_toks (x00 :: nil) parse_be = Running.Singleton BI_unreachable.
Proof. vm_compute. reflexivity. Qed.

Lemma test_nop : check_toks (x01 :: nil) parse_be = Running.Singleton BI_nop.
Proof. vm_compute. reflexivity. Qed.

(** An example program. **)
Definition test :=
  BI_if (BT_valtype None) (BI_testop T_i64 TO_eqz :: nil) (BI_testop T_i64 TO_eqz :: nil).

(** Its byte representation. **)
Definition test_bytes : list Byte.byte :=
  x04 :: x40
  :: x50
  :: x05
  :: x50
  :: x0b
  :: x0b
  :: nil.

(** It is possible to display lists of bytes in a nice way using the following command:
[[
Compute hex_small_no_prefix_of_bytes test_bytes.
]]
**)

Lemma text_binary_correct : binary_of_expr (test :: nil) = test_bytes.
Proof. vm_compute. reflexivity. Qed.

Lemma text_parse_correct : run_parse_expr test_bytes = Some (test :: nil).
Proof. vm_compute. reflexivity. Qed.

(** It is possible to display programs in a nice way using the following command:
[[
Compute option_map pp_basic_instructions (run_parse_expr test_bytes).
]]
**)

(** Example from Wikipedia: https://en.wikipedia.org/wiki/WebAssembly#Code_representation
  This is the representation of a factorial function. **)
Definition test_wikipedia_byte : list Byte.byte :=
  x20 :: x00
  :: x50
  :: x04 :: x7e
  :: x42 :: x01
  :: x05
  :: x20 :: x00
  :: x20 :: x00
  :: x42 :: x01
  :: x7d
  :: x10 :: x00
  :: x7e
  :: x0b
  :: nil.

Definition test_wikipedia :=
  (BI_local_get 0%N
   :: BI_testop T_i64 TO_eqz
   :: BI_if (BT_valtype (Some (T_num T_i64)))
        (BI_const_num (VAL_int64 Wasm_int.Int64.one) :: nil)
        (BI_local_get 0%N
         :: BI_local_get 0%N
         :: BI_const_num (VAL_int64 Wasm_int.Int64.one)
         :: BI_binop T_i64 (Binop_i BOI_sub)
         :: BI_call 0%N
         :: BI_binop T_i64 (Binop_i BOI_mul) :: nil) :: nil).

Lemma test_wikipedia_correct : run_parse_bes test_wikipedia_byte = Some test_wikipedia.
Proof. vm_compute. reflexivity. Qed.

Definition empty_module := {|
  mod_types := nil;
  mod_funcs := nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := nil;
|}.

Lemma empty_module_round_trip : run_parse_module (binary_of_module empty_module) = Some empty_module.
Proof. vm_compute. reflexivity. Qed.

Definition module_type := {|
  mod_types := cons (Tf nil (cons (T_num T_i32) nil)) nil;
  mod_funcs := nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := nil;
|}.

Lemma module_type_round_trip :
  run_parse_module (binary_of_module module_type) = Some module_type.
Proof. vm_compute. reflexivity. Qed.

Definition module_type_fun := {|
  mod_types := cons (Tf nil (cons (T_num T_i32) nil)) nil;
  mod_funcs :=
    cons {| modfunc_type := 0%N; modfunc_locals := nil; modfunc_body := nil |} nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := nil;
|}.

Lemma module_type_fun_round_trip :
  run_parse_module (binary_of_module module_type_fun) = Some module_type_fun.
Proof. vm_compute. reflexivity. Qed.

Definition module_42 := {|
  mod_types := cons (Tf nil (cons (T_num T_i32) nil)) nil;
  mod_funcs :=
    let e := BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat 42))) in
    cons {| modfunc_type := 0%N; modfunc_locals := nil; modfunc_body := cons e nil |} nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := nil;
|}.

Lemma module_42_round_trip :
  run_parse_module (binary_of_module module_42) = Some module_42.
Proof. vm_compute. reflexivity. Qed.

Definition module_42_exported := {|
  mod_types := cons (Tf nil (cons (T_num T_i32) nil)) nil;
  mod_funcs :=
    let e := BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat 42))) in
    cons {| modfunc_type := 0%N; modfunc_locals := nil; modfunc_body := cons e nil |} nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := cons {| modexp_name := String.list_byte_of_string "hello"; modexp_desc := MED_func 0%N; |} nil;
|}.

Lemma module_42_exported_round_trip :
  run_parse_module (binary_of_module module_42_exported) = Some module_42_exported.
Proof. vm_compute. reflexivity. Qed.

Definition module_tableops := {|
  mod_types := cons (Tf nil (cons (T_num T_i32) nil)) nil;
  mod_funcs :=
    let e := BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat 1))) in
    cons {| modfunc_type := 0%N; modfunc_locals := nil; modfunc_body := cons e nil |} nil;
  mod_tables := (cons (Build_module_table (Build_table_type (Build_limits 0%N (Some 4%N)) T_funcref)) nil);
  mod_mems := nil;
                               mod_globals := nil;
  mod_elems := (cons (Build_module_element T_funcref (cons (cons (BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat 1)))) nil) nil) (ME_active 0%N (cons (BI_const_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat 1)))) nil))) nil);
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := cons {| modexp_name := String.list_byte_of_string "hello"; modexp_desc := MED_func 0%N; |} nil;
|}.

Lemma module_tableops_exported_round_trip :
  run_parse_module (binary_of_module module_tableops) = Some module_tableops.
Proof. vm_compute. reflexivity. Qed.

(** Whole-module witnesses exercise both the premise and the conclusion of the
    module roundtrip target.  In particular, bulk-memory code needs a data-count
    section even though that section is forgotten by the module AST. *)
Definition raw_single_function_module (body : list Byte.byte) : list Byte.byte :=
  empty_module_header ++
  (x03 :: x02 :: x01 :: x00 :: nil) ++
  (x0c :: x01 :: x00 :: nil) ++
  (x0a :: with_length (x01 :: with_length (x00 :: body))).

Definition single_function_module (body : expr) : module := {|
  mod_types := nil;
  mod_funcs := {| modfunc_type := 0%N;
                  modfunc_locals := nil;
                  modfunc_body := body |} :: nil;
  mod_tables := nil;
  mod_mems := nil;
  mod_globals := nil;
  mod_elems := nil;
  mod_datas := nil;
  mod_start := None;
  mod_imports := nil;
  mod_exports := nil;
|}.

Lemma data_drop_module_parses :
  run_parse_module
    (raw_single_function_module (xfc :: x09 :: x00 :: x0b :: nil)) =
  Some (single_function_module (BI_data_drop 0%N :: nil)).
Proof. vm_compute. reflexivity. Qed.

Lemma data_drop_module_roundtrip :
  let m := single_function_module (BI_data_drop 0%N :: nil) in
  run_parse_module (binary_of_module m) = Some m.
Proof. vm_compute. reflexivity. Qed.

Lemma nested_memory_init_module_roundtrip :
  let body := BI_block (BT_valtype None)
    (BI_memory_init 0%N :: nil) :: nil in
  let m := single_function_module body in
  run_parse_module (raw_single_function_module
    (x02 :: x40 :: xfc :: x08 :: x00 :: x00 :: x0b :: x0b :: nil)) =
    Some m /\
  run_parse_module (binary_of_module m) = Some m.
Proof. vm_compute. split; reflexivity. Qed.

Definition vector_load_test_cases : list load_vec_arg :=
  LVA_none ::
  LVA_extend (8%N, 8%N) SX_S :: LVA_extend (8%N, 8%N) SX_U ::
  LVA_extend (16%N, 4%N) SX_S :: LVA_extend (16%N, 4%N) SX_U ::
  LVA_extend (32%N, 2%N) SX_S :: LVA_extend (32%N, 2%N) SX_U ::
  LVA_splat 8%N :: LVA_splat 16%N ::
  LVA_splat 32%N :: LVA_splat 64%N ::
  LVA_zero 32%N :: LVA_zero 64%N :: nil.

Lemma vector_load_opcodes :
  List.map
    (fun arg => binary_of_load_vec arg
      {| memarg_align := 0%N; memarg_offset := 0%N |})
    vector_load_test_cases =
  List.map (fun op => xfd :: op :: x00 :: x00 :: nil)
    (x00 :: x01 :: x02 :: x03 :: x04 :: x05 :: x06 ::
     x07 :: x08 :: x09 :: x0a :: x5c :: x5d :: nil).
Proof. vm_compute. reflexivity. Qed.

Lemma vector_load_modules_roundtrip :
  List.Forall
    (fun arg =>
      let m := single_function_module
        (BI_load_vec arg {| memarg_align := 4%N; memarg_offset := 128%N |}
           :: nil) in
      run_parse_module (binary_of_module m) = Some m)
    vector_load_test_cases.
Proof.
  unfold vector_load_test_cases.
  repeat (apply List.Forall_cons; [vm_compute; reflexivity |]).
  apply List.Forall_nil.
Qed.

Definition shuffle_test_bytes : list Byte.byte :=
  x00 :: x01 :: x02 :: x03 :: x04 :: x05 :: x06 :: x07 ::
  x08 :: x09 :: x0a :: x0b :: x0c :: x0d :: x0e :: xff :: nil.

Lemma shuffle_module_roundtrip :
  let m := single_function_module
    (BI_vbinop (13%N, List.map Byte.to_N shuffle_test_bytes) :: nil) in
  run_parse_module
    (raw_single_function_module
      (xfd :: x0d :: shuffle_test_bytes ++ (x0b :: nil))) = Some m /\
  run_parse_module (binary_of_module m) = Some m.
Proof. vm_compute. split; reflexivity. Qed.

(** Compact segment forms matter for size preservation: expanding function
    indices into expressions can overflow an otherwise u32-sized section. *)
Definition element_encoding_cases : list (module_element * list Byte.byte) :=
  let make mode init :=
    {| modelem_type := T_funcref;
       modelem_init := init;
       modelem_mode := mode |} in
  let refs := (BI_ref_func 127%N :: nil) :: nil in
  let exprs := nil :: nil in
  (make (ME_active 0%N nil) refs, x00 :: x0b :: x01 :: x7f :: nil) ::
  (make ME_passive refs, x01 :: x00 :: x01 :: x7f :: nil) ::
  (make (ME_active 1%N nil) refs, x02 :: x01 :: x0b :: x00 :: x01 :: x7f :: nil) ::
  (make ME_declarative refs, x03 :: x00 :: x01 :: x7f :: nil) ::
  (make (ME_active 0%N nil) exprs, x04 :: x0b :: x01 :: x0b :: nil) ::
  (make ME_passive exprs, x05 :: x70 :: x01 :: x0b :: nil) ::
  (make (ME_active 1%N nil) exprs, x06 :: x01 :: x0b :: x70 :: x01 :: x0b :: nil) ::
  (make ME_declarative exprs, x07 :: x70 :: x01 :: x0b :: nil) :: nil.

Lemma element_forms_roundtrip :
  List.Forall
    (fun '(e, expected) =>
      binary_of_module_elem e = expected /\
      @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes module_element
        expected (fun _ => parse_module_element) = Some e)
    element_encoding_cases.
Proof.
  unfold element_encoding_cases.
  repeat (apply List.Forall_cons; [split; vm_compute; reflexivity |]).
  apply List.Forall_nil.
Qed.

Lemma active_data_zero_uses_compact_form :
  let d := {| moddata_init := nil; moddata_mode := MD_active 0%N nil |} in
  binary_of_data d = (x00 :: x0b :: x00 :: nil) /\
  @binary_format_parser.run option _ _ _ _ Byte.byte tokBytes module_data
    (binary_of_data d) (fun _ => parse_module_data) = Some d.
Proof. vm_compute. split; reflexivity. Qed.
