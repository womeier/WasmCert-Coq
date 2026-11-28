"""Exercise actual extracted binary parsing, validation and execution.

Fixtures are encoded directly, not passed through the deferred text frontend.
The module has two () -> i32 functions, exports the second as main, and
declares the first for ref.func unless a table initializer declares it instead.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


def module(body, table=None, declare=True, imports=None, globals=None, locals=None,
           callee_body="412a", callee_locals="00"):
    prefix = bytes.fromhex(
        "0061736d01000000 0105016000017f"
    )
    if imports is not None:
        payload = bytes.fromhex(imports)
        assert len(payload) < 128
        prefix += b"\x02" + bytes([len(payload)]) + payload
    prefix += bytes.fromhex("0303020000")
    if table is not None:
        payload = bytes.fromhex(table)
        assert len(payload) < 128
        prefix += b"\x04" + bytes([len(payload)]) + payload
    if globals is not None:
        payload = bytes.fromhex(globals)
        assert len(payload) < 128
        prefix += b"\x06" + bytes([len(payload)]) + payload
    prefix += bytes.fromhex("070801046d61696e0001")
    if declare:
        prefix += bytes.fromhex("09050103000100")
    callee = bytes.fromhex(callee_locals + callee_body + "0b")
    first = bytes([len(callee)]) + callee
    declarations = b"\x00" if locals is None else bytes.fromhex(locals)
    second = bytes([len(body) + len(declarations) + 1]) + declarations + body + b"\x0b"
    code = b"\x02" + first + second
    assert len(code) < 128
    return prefix + b"\x0a" + bytes([len(code)]) + code


cases = [
    ("function", "d200d4d1", 0, "i32.const 0"),
    ("function_identity", "d200d4d4d1", 0, "i32.const 0"),
    ("null_function", "d070d4d1", 0, "Execution returned a trap"),
    ("null_external", "d06fd4d1", 0, "Execution returned a trap"),
    ("numeric_operand", "4100d4", 123, "instantiation error:"),
    ("missing_operand", "d4", 123, "instantiation error:"),
    ("unreachable", "00d41a4107", 0, "Execution returned a trap"),
    # Genuine invalid operands: these must reach validation, not fail decoding.
    # Calls accept a nullable indexed operand; a null validates and then traps.
    ("indexed_null_call_ref", "d0001400", 0, "Execution returned a trap"),
    ("indexed_null_return_call_ref", "d0001500", 0, "Execution returned a trap"),
    ("indexed_nonnull_assertion_traps_before_call", "d000d41400",
     0, "Execution returned a trap"),
    ("abstract_null_call_ref_rejected", "d0701400", 123, "Module type checking failure:"),
    ("abstract_null_return_call_ref_rejected", "d0701500", 123, "Module type checking failure:"),
    ("out_of_bounds_call_ref_type", "d0001401", 123, "Module type checking failure:"),
    ("out_of_bounds_return_call_ref_type", "d0001501", 123, "Module type checking failure:"),
    ("unreachable_indexed_call_ref", "001400", 0, "Execution returned a trap"),
    ("numeric_call_ref", "41001400", 123, "instantiation error:"),
    ("numeric_return_call_ref", "41001500", 123, "instantiation error:"),
    ("missing_call_ref_operand", "1400", 123, "instantiation error:"),
    ("truncated_call_ref_index", "1480", 123, "error in parsing module"),
    ("overflow_call_ref_index", "148080808010", 123, "error in parsing module"),
    ("branch_function", "0270d200d600d0700bd1", 0, "i32.const 0"),
    ("branch_null_fallthrough", "0270d070d600d0700bd1", 0, "i32.const 1"),
    ("branch_external_null", "026fd06fd600d06f0bd1", 0, "i32.const 1"),
    ("branch_missing_ref_result", "0240d070d6000b4107", 123, "instantiation error:"),
    ("branch_numeric_result", "027fd070d60041070b", 123, "instantiation error:"),
    ("branch_numeric_operand", "02704100d600d0700bd1", 123, "instantiation error:"),
    ("branch_invalid_label", "d070d6014107", 123, "instantiation error:"),
    ("nonnull_ref_func_block", "026470d2000bd1", 0, "i32.const 0"),
    ("nonnull_refinement_trap", "026470d070d40bd1", 0, "Execution returned a trap"),
    ("nullable_cannot_satisfy_nonnull", "026470d0700bd1",
     123, "Module type checking failure:"),
    ("ref_null_requires_heap_not_reference_type", "d06370d1",
     123, "error in parsing module"),
    ("null_branch_consumes_reference", "027f412ad070d5001a1a41070b",
     0, "i32.const 42"),
    ("nonnull_null_branch_retains_reference", "027f412ad200d5001a1a41070b",
     0, "i32.const 7"),
    ("external_null_branch", "027f412ad06fd5001a1a41070b",
     0, "i32.const 42"),
    ("null_branch_numeric_operand", "4100d500", 123, "Module type checking failure:"),
    ("null_branch_missing_operand", "d500", 123, "Module type checking failure:"),
    ("null_branch_invalid_label", "d070d501", 123, "Module type checking failure:"),
    ("null_branch_missing_label_argument", "d070d500", 123, "Module type checking failure:"),
    ("null_branch_truncated_index", "d580", 123, "error in parsing module"),
    ("null_branch_overflow_index", "d58080808010", 123, "error in parsing module"),
]

table_cases = [
    ("table_function_initializer", "41002500d141012500d16a",
     "014000700002d2000b", 0, "i32.const 0"),
    ("table_null_initializer", "41002500d141012500d16a",
     "014000700002d0700b", 0, "i32.const 2"),
    ("table_forward_function", "41002500d141012500d16a",
     "014000700002d2010b", 0, "i32.const 0"),
    ("table_initialized_call", "4100110000",
     "014000700002d2000b", 0, "i32.const 42"),
    ("table_null_initializer_call_traps", "4100110000",
     "014000700001d0700b", 0, "Execution returned a trap"),
    ("table_zero_initializer_declares_function", "d200d1",
     "014000700000d2000b", 0, "i32.const 0"),
    ("table_zero_stays_empty", "4100110000",
     "014000700000d2000b", 0, "Execution returned a trap"),
    ("table_zero_wrong_initializer_type", "4107",
     "01400070000041000b", 123, "Module type checking failure:"),
    ("table_zero_empty_initializer", "4107",
     "0140007000000b", 123, "Module type checking failure:"),
    ("table_zero_unknown_initializer_function", "4107",
     "014000700000d2020b", 123, "Module type checking failure:"),
    ("table_wrong_initializer_reference_kind", "4107",
     "014000700001d06f0b", 123, "Module type checking failure:"),
    ("table_nonconstant_initializer", "4107",
     "014000700000d200d40b", 123, "Module type checking failure:"),
    ("table_invalid_limits", "4107",
     "01400070010201d2000b", 123, "Module type checking failure:"),
    ("table_bad_reserved_byte", "4107",
     "014001700002d2000b", 123, "error in parsing module"),
    ("table_missing_reserved_byte", "4107",
     "0140700002d2000b", 123, "error in parsing module"),
    ("table_missing_initializer_end", "4107",
     "014000700002d200", 123, "error in parsing module"),
    ("table_legacy_default", "41002500d141012500d16a",
     "01700002", 0, "i32.const 2"),
    ("table_nonnull_function_initializer", "41002500d141012500d16a",
     "01400064700002d2000b", 0, "i32.const 0"),
    ("table_nonnull_indirect_call", "4100110000",
     "01400064700001d2000b", 0, "i32.const 42"),
    ("table_nonnull_indirect_tail_call", "4100130000",
     "01400064700001d2000b", 0, "i32.const 42"),
    ("table_nonnull_default_rejected", "4107",
     "0164700002", 123, "Module type checking failure:"),
    ("table_nonnull_null_initializer_rejected", "4107",
     "01400064700002d0700b", 123, "Module type checking failure:"),
    ("table_explicit_nullable_default", "41002500d1",
     "0163700001", 0, "i32.const 1"),
    ("table_nullable_refined_nonnull_result", "02647041002500d40bd1",
     "014000700001d2000b", 0, "i32.const 0"),
    ("table_nullable_without_refinement_rejected", "026470410025000bd1",
     "014000700001d2000b", 123, "Module type checking failure:"),
    ("table_nullable_branches_to_nonnull_label", "02647041002500d600000bd1",
     "014000700001d2000b", 0, "i32.const 0"),
    ("table_null_nonnull_branch_falls_through", "02647041002500d600000bd1",
     "014000700001d0700b", 0, "Execution returned a trap"),
    ("table_null_branch_refines_fallthrough_for_nonnull_store",
     "410041002500d500260141002501d1",
     "024000700001d2000b400064700001d2000b", 0, "i32.const 0"),
    ("table_null_branch_skips_nonnull_store",
     "410741002500d500260141002501d1",
     "024000700001d0700b400064700001d2000b", 0, "i32.const 7"),
]

exe = str(pathlib.Path(sys.argv[1]).resolve())


def check_case(directory, name, body, status, expected, *, table=None, declare=True, locals=None,
               callee_body="412a", callee_locals="00"):
    path = pathlib.Path(directory) / (name + ".wasm")
    path.write_bytes(module(bytes.fromhex(body), table, declare, locals=locals,
                            callee_body=callee_body, callee_locals=callee_locals))
    result = subprocess.run(
        [exe, str(path), "-r", "main"], capture_output=True, text=True
    )
    output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
    if result.returncode != status or expected not in output:
        raise AssertionError(
            f"{name}: exit {result.returncode}, expected {status}; {output!r}"
        )


def check_imported_initializer(directory):
    # Binary modules bypass the deferred WAT frontend.
    provider = bytes.fromhex(
        "0061736d01000000 0606016f00d06f0b 07050101670300"
    )
    consumer = module(
        bytes.fromhex("41002500d141012500d16a"),
        table="0140006f000223000b",
        declare=False,
        imports="0103656e760167036f00",
        globals="017f0041070b",
    )

    def binary_module(data):
        return '(module binary "' + "".join(f"\\{b:02x}" for b in data) + '")'

    path = pathlib.Path(directory) / "table_imported_immutable.wast"
    script = binary_module(provider) + '\n(register "env")\n'
    script += binary_module(consumer) + "\n"
    script += '(assert_return (invoke "main") (i32.const 2))\n'
    path.write_text(script)
    result = subprocess.run([exe, "--wast", str(path)], capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
    ok = result.returncode == 0 and "Result: 4/4 (100.00%)" in output
    if not ok:
        raise AssertionError(f"table_imported_immutable: exit {result.returncode}; {output!r}")


def check_exported_reference_argument(directory):
    data = bytes.fromhex(
        "0061736d01000000 010a026000017f60016f017f 0303020001 "
        "070801046d61696e0001 0a0c020400412a0b05002000d10b"
    )
    encoded = "".join(f"\\{b:02x}" for b in data)
    path = pathlib.Path(directory) / "exported_reference_argument.wast"
    path.write_text(
        f'(module binary "{encoded}")\n'
        '(assert_return (invoke "main" (ref.extern 23)) (i32.const 0))\n'
        '(assert_return (invoke "main" (ref.null extern)) (i32.const 1))\n'
    )
    result = subprocess.run([exe, "--wast", str(path)], capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
    if result.returncode != 0 or "Result: 3/3 (100.00%)" not in output:
        raise AssertionError(f"exported_reference_argument: exit {result.returncode}; {output!r}")


initialization_cases = [
    ("nonnull_unused_slot", "4107", 0, "i32.const 7"),
    ("nonnull_set_get", "d20021002000d1", 0, "i32.const 0"),
    ("nonnull_tee_get", "d2002200d11a2000d1", 0, "i32.const 0"),
    ("nonnull_read_before_write", "2000d1", 123, "Module type checking failure:"),
    ("nonnull_unreachable_read", "002000d1", 123, "Module type checking failure:"),
    ("nonnull_null_write", "d07021004107", 123, "Module type checking failure:"),
    ("nonnull_block_internal_write_read", "0240d200210020001a0b4107",
     0, "i32.const 7"),
    ("nonnull_block_forgets_write", "0240d20021000b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_parent_write_survives_block", "d2002100024020001a0b2000d1",
     0, "i32.const 0"),
    ("nonnull_loop_internal_write_read", "0340d200210020001a0b4107",
     0, "i32.const 7"),
    ("nonnull_loop_reads_before_write", "034020001ad20021000b4107",
     123, "Module type checking failure:"),
    ("nonnull_loop_forgets_write", "0340d20021000b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_if_arms_independent", "41010440d20021000520001a0b4107",
     123, "Module type checking failure:"),
    ("nonnull_if_forgets_both_writes", "41010440d200210005d20021000b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_parent_write_visible_in_if", "d20021004101044020001a0520001a0b2000d1",
     0, "i32.const 0"),
    ("nonnull_null_refinement_traps_before_write", "d070d421002000d1",
     0, "Execution returned a trap"),
    ("nonnull_branch_after_write", "0240d20021000c00000b4107",
     0, "i32.const 7"),
    ("nonnull_branch_does_not_export_write", "0240d20021000c000b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_branch_skips_write_no_leak", "02400c00d20021000b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_br_if_taken_after_write", "0240d200210041010d00000b4107",
     0, "i32.const 7"),
    ("nonnull_br_if_fallthrough_reads_write", "0240d200210041000d0020001a0b4107",
     0, "i32.const 7"),
    ("nonnull_br_table_after_write", "0240d200210041000e0000000b4107",
     0, "i32.const 7"),
    ("nonnull_nested_branch_after_write", "02400240d20021000c01000b000b4107",
     0, "i32.const 7"),
    ("nonnull_nested_branch_no_leak", "02400240d20021000c010b0b2000d1",
     123, "Module type checking failure:"),
    ("nonnull_return_after_write", "d200210041070f",
     0, "i32.const 7"),
    ("nonnull_return_does_not_excuse_dead_read", "41070f2000d1",
     123, "Module type checking failure:"),
    ("nonnull_branch_does_not_excuse_dead_read", "02400c0020001a0b4107",
     123, "Module type checking failure:"),
    ("nonnull_call_does_not_initialize_caller", "10001a2000d1",
     123, "Module type checking failure:"),
]

def check_tail_covariance(directory, indirect, name, callee_results, caller_results,
                          callee_body, status, expected):
    # Keep this independent of indexed-reference closing: these are abstract
    # function/extern heaps with genuine non-null -> nullable result covariance.
    def section(tag, payload):
        assert len(payload) < 128
        return bytes([tag, len(payload)]) + payload

    types = bytes.fromhex("036000" + callee_results + "6000" + caller_results + "6000017f")
    data = bytes.fromhex("0061736d01000000") + section(1, types)
    data += section(3, bytes.fromhex("03000102"))
    if indirect:
        data += section(4, bytes.fromhex("01700001"))
    data += section(7, bytes.fromhex("01046d61696e0002"))
    data += section(9, bytes.fromhex("010041000b0100") if indirect
                    else bytes.fromhex("0103000100"))
    bodies = [callee_body, "4100130000" if indirect else "1200", "1001d1"]
    code = b"\x03"
    for body in bodies:
        encoded = bytes.fromhex("00" + body + "0b")
        code += bytes([len(encoded)]) + encoded
    data += section(10, code)
    path = pathlib.Path(directory) / (("indirect_" if indirect else "direct_") + name + ".wasm")
    path.write_bytes(data)
    result = subprocess.run([exe, str(path), "-r", "main"], capture_output=True, text=True)
    output = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout + result.stderr)
    if result.returncode != status or expected not in output:
        raise AssertionError(f"{path.stem}: exit {result.returncode}; {output!r}")


tail_covariance_cases = [
    ("nonnull_to_nullable", "016470", "0170", "d200", 0, "i32.const 0"),
    ("nonnull_equal", "016470", "016470", "d200", 0, "i32.const 0"),
    ("nullable_equal", "0170", "0170", "d070", 0, "i32.const 1"),
    ("nullable_to_nonnull_rejected", "0170", "016470", "d070",
     123, "Module type checking failure:"),
    ("unrelated_heap_rejected", "016f", "0170", "d06f",
     123, "Module type checking failure:"),
    ("result_arity_rejected", "00", "0170", "",
     123, "Module type checking failure:"),
]


with tempfile.TemporaryDirectory() as directory:
    # Exact minimal nullable return_call_ref fixture: validation succeeds,
    # followed by a runtime null trap (not an instantiation rejection).
    nullable_tail = pathlib.Path(directory) / "minimal_nullable_return_call_ref.wasm"
    nullable_tail.write_bytes(bytes.fromhex(
        "0061736d01000000010401600000030201000707010372756e00000a08010600d00015000b"))
    result = subprocess.run([exe, str(nullable_tail), "-r", "run"],
                            capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "Execution returned a trap" in result.stdout + result.stderr
    for name, body, status, expected in cases:
        check_case(directory, name, body, status, expected)
    for name, body, table, status, expected in table_cases:
        check_case(directory, name, body, status, expected, table=table, declare=False)
    check_imported_initializer(directory)
    check_exported_reference_argument(directory)
    check_case(directory, "default_local_slot", "2000", 0, "i32.const 0",
               locals="01017f")
    check_case(directory, "set_local_slot", "410721002000", 0, "i32.const 7",
               locals="01017f")
    check_case(directory, "tee_local_slot", "4107220020006a", 0, "i32.const 14",
               locals="01017f")
    check_case(directory, "nullable_local_slot", "2000d1", 0, "i32.const 1",
               locals="010170")
    for name, body, status, expected in initialization_cases:
        check_case(directory, name, body, status, expected, locals="01016470")
    for opcode, name in [("10", "native"), ("12", "tail_native")]:
        check_case(directory, name + "_nonnull_callee_slots", opcode + "00",
                   0, "i32.const 42", callee_locals="01016470",
                   callee_body="d20021002000d11a412a")
    check_case(directory, "nonnull_loop_backedge_reinitializes",
               "0340d200210020001a200141016a22014102490d000b2001",
               0, "i32.const 2", locals="02016470017f")
    check_case(directory, "nonnull_native_call_frame_isolation",
               "d20121004107210110001a20001a2001",
               0, "i32.const 7", locals="02016470017f",
               callee_locals="02016470017f",
               callee_body="d20021004109210120001a412a")
    for indirect in [False, True]:
        for case in tail_covariance_cases:
            check_tail_covariance(directory, indirect, *case)

total = (len(cases) + len(table_cases) + len(initialization_cases)
         + 2 * len(tail_covariance_cases) + 11)
print(f"function-reference binary runtime regressions: {total}/{total}")
