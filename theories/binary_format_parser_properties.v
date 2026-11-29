(** Public parser-properties interface.

    Keep the established qualified names while separating core instruction and
    code proofs from the standard-section codecs and whole-module composition. *)
From Wasm Require Export binary_format_parser_core_properties
  binary_format_module_codecs binary_format_module_properties.

Include binary_format_parser_core_properties.
Include binary_format_module_codecs.
Include binary_format_module_properties.
