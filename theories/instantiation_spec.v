(** Relational instantiation in the spec **)
(* see https://webassembly.github.io/spec/core/exec/modules.html#exec-instantiation *)

From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Wasm Require Import list_extra datatypes datatypes_properties
                        binary_format_parser operations
                         typing opsem type_checker memory gc_declaration_typing.
From Stdlib Require Import ZArith.

(* see common.v *)
Set SsrOldRewriteGoalsOrder.

(* TODO: Documentation *)

Section Instantiation_spec.
  
Context `{ho: host}.

Definition module_type_groups (m : module) : list recursive_type :=
  m.(mod_types).

Definition alloc_Xs {A B} f (s : store_record) (xs : list A) : store_record * list B :=
  let '(s', fas) :=
    List.fold_left
      (fun '(s, ys) x =>
        let '(s', y) := f s x in
        (s', y :: ys))
        xs
        (s, nil) in
  (s', List.rev fas).

Definition funcs_of_externals (evs : list extern_value) : list funcaddr :=
  seq.pmap (fun ev => match ev with | EV_func fa => Some fa | _ => None end) evs.

Definition tables_of_externals (evs : list extern_value) : list tableaddr :=
  seq.pmap (fun ev => match ev with | EV_table ta => Some ta | _ => None end) evs.

Definition mems_of_externals (evs : list extern_value) : list memaddr :=
  seq.pmap (fun ev => match ev with | EV_mem ta => Some ta | _ => None end) evs.

Definition globals_of_externals (evs : list extern_value) : list globaladdr :=
  seq.pmap (fun ev => match ev with | EV_global ta => Some ta | _ => None end) evs.

Definition add_func (s : store_record) funcinst := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := cat s.(s_funcs) [::funcinst];
  s_tables := s.(s_tables);
  s_mems := s.(s_mems);
  s_globals := s.(s_globals);
  s_elems := s.(s_elems);
  s_datas := s.(s_datas);
|}.

Definition gen_func_instance mf inst : funcinst :=
  match lookup_function_type inst.(inst_types) mf.(modfunc_type) with
  | Some ft =>
      FC_func_native ft inst mf
  | None =>
      (* Will not happen for well-typed modules *)
      FC_func_native (Tf nil nil) inst mf
  end.
                
Definition alloc_func (s : store_record) (m_f : module_func) (mi : moduleinst) : store_record * funcaddr :=
  let funcaddr := N.of_nat (List.length s.(s_funcs)) in
  (* Spec didn't say what if this is out of bound; but it cannot happen to valid modules, and instantiate performs a type checking first *)
  let funcinst := gen_func_instance m_f mi in
  let S' := add_func s funcinst in
  (S', funcaddr).

Definition alloc_funcs (s : store_record) (m_fs : list module_func) (mi : moduleinst) : store_record * list funcaddr :=
  alloc_Xs (fun s m_f => alloc_func s m_f mi) s m_fs.

Definition add_table (s : store_record) (ti : tableinst) : store_record := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := s.(s_funcs);
  s_tables := cat s.(s_tables) [::ti];
  s_mems := s.(s_mems);
  s_globals := s.(s_globals);
  s_elems := s.(s_elems);
  s_datas := s.(s_datas);
|}.

Definition gen_table_instance (mt: closed_table_type) ref: tableinst :=
  let '{| tt_limits := {| lim_min := min; lim_max := maxo |} as lim; tt_elem_type := ety |} := mt in
  {| tableinst_elem := (List.repeat ref (N.to_nat min));
    tableinst_type := mt;
  |}.
  
Definition alloc_tab_ref (s : store_record) (tty : closed_table_type) (ref: value_ref) : store_record * tableaddr :=
  let '{| tt_limits := {| lim_min := min; lim_max := maxo |} as lim; tt_elem_type := ety |} := tty in
  let tableaddr := N.of_nat (List.length s.(s_tables)) in
  let tableinst := gen_table_instance tty ref in
  (add_table s tableinst, tableaddr).

Definition alloc_tab s (initial : closed_table_type * value_ref): store_record * tableaddr :=
  alloc_tab_ref s (fst initial) (snd initial).

Definition alloc_tabs (s : store_record) (ts : list (closed_table_type * value_ref)) : store_record * list tableaddr :=
  alloc_Xs alloc_tab s ts.

Definition close_table_initial registry names (source : table_type) :
    option (closed_table_type * value_ref) :=
  match close_table_type names source with
  | Some closed =>
      match lower_closed_null registry closed.(tt_elem_type).(closed_ref_heap) with
      | Some initial => Some (closed, initial)
      | None => None
      end
  | None => None
  end.

Definition gen_mem_instance (lim : limits) : meminst :=
  let len := N.mul page_size lim.(lim_min) in
  {| meminst_data := mem_make len;
    meminst_type := lim;
  |}.

Definition add_mem (s : store_record) (m_m : meminst) : store_record := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := s.(s_funcs);
  s_tables := s.(s_tables);
  s_mems := cat s.(s_mems) [::m_m];
  s_globals := s.(s_globals);
  s_elems := s.(s_elems);
  s_datas := s.(s_datas);
|}.

Definition alloc_mem (s : store_record) (m_mt : memory_type) : store_record * memaddr :=
  let '{| lim_min := min; lim_max := maxo |} := m_mt in
  let memaddr := N.of_nat (List.length s.(s_mems)) in
  let meminst := gen_mem_instance m_mt in
  (add_mem s meminst, memaddr).

Definition alloc_mems (s : store_record) (m_mts : list memory_type) : store_record * list memaddr :=
  alloc_Xs alloc_mem s m_mts.

Definition add_glob (s : store_record) (m_g : globalinst) : store_record := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := s.(s_funcs);
  s_tables := s.(s_tables);
  s_mems := s.(s_mems);
  s_globals := cat s.(s_globals) [::m_g];
  s_elems := s.(s_elems);
  s_datas := s.(s_datas);
|}.

Definition gen_global_instance (gt: closed_global_type) (v: value): globalinst :=
  {|
    g_type := gt;
    g_val := v
  |}.
    
Definition alloc_glob (s : store_record) (m_g_v : closed_global_type * value) : store_record * globaladdr :=
  let '(mg_type, v) := m_g_v in
  let globaddr := N.of_nat (List.length s.(s_globals)) in
  let globinst := gen_global_instance mg_type v in
  (add_glob s globinst, globaddr).

Definition alloc_globs s m_gs vs :=
  alloc_Xs alloc_glob s (List.combine m_gs vs).

Definition add_elem (s : store_record) (m_e : eleminst) : store_record := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := s.(s_funcs);
  s_tables := s.(s_tables);
  s_mems := s.(s_mems);
  s_globals := s.(s_globals);
  s_elems := cat s.(s_elems) [::m_e];
  s_datas := s.(s_datas);
|}.

Definition alloc_elem (s: store_record) (m_e_v: closed_reference_type * list value_ref) : store_record * elemaddr :=
  let '(m_e, refs) := m_e_v in
  let reftype := m_e in
  let elemaddr := N.of_nat (List.length s.(s_elems)) in
  let eleminst := Build_eleminst reftype refs in
  (add_elem s eleminst, elemaddr).

Definition alloc_elems (s : store_record) (m_es : list closed_reference_type) (elem_inits: list (list value_ref)) : store_record * list elemaddr :=
  alloc_Xs alloc_elem s (List.combine m_es elem_inits).

Definition add_data (s : store_record) (m_d : datainst) : store_record := {|
  s_tag_ids := s.(s_tag_ids);
  s_exns := s.(s_exns);
  s_tags := s.(s_tags);
  s_types := s.(s_types);
  s_funcs := s.(s_funcs);
  s_tables := s.(s_tables);
  s_mems := s.(s_mems);
  s_globals := s.(s_globals);
  s_elems := s.(s_elems);
  s_datas := cat s.(s_datas) [::m_d];
|}.

Definition alloc_data (s: store_record) (m_d: module_data) : store_record * dataaddr :=
  let dataaddr := N.of_nat (List.length s.(s_datas)) in
  let datainst := Build_datainst m_d.(moddata_init) in
  (add_data s datainst, dataaddr).

Definition alloc_datas (s : store_record) (m_d: list module_data) : store_record * list dataaddr :=
  alloc_Xs alloc_data s m_d.

Definition gen_tag_instance (types : type_context) (x : typeidx) : result_type :=
  match lookup_function_type types x with
  | Some (Tf ps nil) => ps
  | _ => nil (* unreachable after module validation, as for gen_func_instance *)
  end.

Definition alloc_tag (s : store_record) (ps : result_type) : store_record * tagaddr :=
  (upd_s_tags s (s.(s_tags) ++ [::ps]), N.of_nat (length s.(s_tags))).

Definition alloc_tags (s : store_record) (types : type_context)
    (tags : list typeidx) : store_record * list tagaddr :=
  alloc_Xs (fun s x => alloc_tag s (gen_tag_instance types x)) s tags.

Definition tag_defined_ids (names : list defined_type) (tags : list typeidx) :=
  map (fun x => List.nth (N.to_nat x) names (Def_type 0 0)) tags.

Definition export_get_v_ext (inst : moduleinst) (exp : module_export_desc) : extern_value :=
  (* we circumvent partiality by providing 0 as a default. This is fine as the module_typing
     relation will validate of the export indices *)
  match exp with
  | MED_func i => EV_func ( (List.nth i inst.(inst_funcs) N0))
  | MED_table i => EV_table ( (List.nth i inst.(inst_tables) N0))
  | MED_mem i => EV_mem ( (List.nth i inst.(inst_mems) N0))
  | MED_global i => EV_global ( (List.nth i inst.(inst_globals) N0))
  | MED_tag i => EV_tag (List.nth i inst.(inst_tags) N0)
  end.

Definition ext_funcs :=
  seq.pmap
    (fun x =>
      match x with
      | EV_func i => Some i
      | _ => None
      end).

Definition ext_tables :=
  seq.pmap
    (fun x =>
      match x with
      | EV_table i => Some i
      | _ => None
      end).

Definition ext_mems :=
  seq.pmap
    (fun x =>
      match x with
      | EV_mem i => Some i
      | _ => None
      end).

Definition ext_globals :=
  seq.pmap
    (fun x =>
      match x with
      | EV_global i => Some i
      | _ => None
      end).

Definition ext_t_funcs :=
  seq.pmap
    (fun x =>
      match x with
      | ET_func tf => Some tf
      | _ => None
      end).

Definition ext_t_tables :=
  seq.pmap
    (fun x =>
      match x with
      | ET_table i => Some i
      | _ => None
      end).

Definition ext_t_mems :=
  seq.pmap
    (fun x =>
      match x with
      | ET_mem i => Some i
      | _ => None
      end).

Definition ext_t_globals :=
  seq.pmap
    (fun x =>
      match x with
      | ET_global i => Some i
      | _ => None
      end).

Definition ext_tags :=
  seq.pmap (fun x => match x with EV_tag a => Some a | _ => None end).

Definition ext_t_tags :=
  seq.pmap (fun x => match x with ET_tag ps => Some ps | _ => None end).
Definition closed_ext_t_funcs :=
  seq.pmap (fun x => match x with CET_func t => Some t | _ => None end).
Definition closed_ext_t_tables :=
  seq.pmap (fun x => match x with CET_table t => Some t | _ => None end).
Definition closed_ext_t_mems :=
  seq.pmap (fun x => match x with CET_mem t => Some t | _ => None end).
Definition closed_ext_t_globals :=
  seq.pmap (fun x => match x with CET_global t => Some t | _ => None end).
Definition closed_ext_t_tags :=
  seq.pmap (fun x => match x with CET_tag t => Some t | _ => None end).

Definition get_exportinst (inst: moduleinst) (m_exp: module_export) : exportinst :=
  let extern_value := export_get_v_ext inst m_exp.(modexp_desc) in
  Build_exportinst m_exp.(modexp_name) extern_value.

Definition module_source_context (m : module) : option t_context :=
  let types := List.concat m.(mod_types) in
  let import_type imp :=
    match imp.(imp_desc) with
    | MID_func index => option_map ET_func (lookup_function_type types index)
    | MID_table t => Some (ET_table t)
    | MID_mem t => Some (ET_mem t)
    | MID_global t => Some (ET_global t)
    | MID_tag index =>
        match lookup_function_type types index with
        | Some (Tf parameters nil) => Some (ET_tag parameters)
        | _ => None
        end
    end in
  match those (map import_type m.(mod_imports)),
        those (map (fun f => lookup_function_type types f.(modfunc_type)) m.(mod_funcs)),
        those (map (fun index =>
          match lookup_function_type types index with
          | Some (Tf parameters nil) => Some parameters
          | _ => None
          end) m.(mod_tags)) with
  | Some imports, Some functions, Some tags =>
      Some (Build_t_context types (ext_t_funcs imports ++ functions)
        (ext_t_tables imports ++ map modtab_type m.(mod_tables))
        (ext_t_mems imports ++ map modmem_type m.(mod_mems))
        (ext_t_globals imports ++ map modglob_type m.(mod_globals))
        (map modelem_type m.(mod_elems)) (List.repeat tt (length m.(mod_datas)))
        nil nil None
        (iota_N 0 (length (ext_t_funcs imports ++ functions)))
        (ext_t_tags imports ++ tags) nil)
  | _, _, _ => None
  end.

Definition module_runtime_types_closedb registry names (m : module) : bool :=
  match module_source_context m with
  | Some source =>
      all (fun t => match close_table_type names t with
                    | Some closed => closed_value_validb registry
                        (closed_reference_value closed.(tt_elem_type))
                    | None => false end) source.(tc_tables) &&
      all (fun t => match close_global_type names t with
                    | Some closed => closed_value_validb registry closed.(tg_t)
                    | None => false end) source.(tc_globals) &&
      all (fun t => match close_reference_type names t with
                    | Some closed => closed_value_validb registry (closed_reference_value closed)
                    | None => false end) source.(tc_elems) &&
      all (fun f => runtime_default_vals registry names f.(modfunc_locals) != None) m.(mod_funcs)
  | None => false
  end.

Definition alloc_module (s : store_record) (m : module) (imps : list extern_value) (gvs : list value) (rvs: list (list value_ref))
    (s'_inst : store_record * moduleinst) : Prop :=
  let '(s'_goal, inst) := s'_inst in
  exists registry typeids source tables globals elements,
  close_and_validate_type_groups s.(s_types) (module_type_groups m) = Some (registry, typeids) /\
  source_type_identitiesb registry typeids (List.concat m.(mod_types)) typeids = true /\
  inst.(inst_defined_types) = typeids /\
  module_source_context m = Some source /\
  inst.(inst_context) = source /\
  those (map (close_table_initial registry typeids) (map modtab_type m.(mod_tables))) =
    Some tables /\
  those (map (close_global_type typeids) (map modglob_type m.(mod_globals))) =
    Some globals /\
  those (map (close_reference_type typeids) (map modelem_type m.(mod_elems))) =
    Some elements /\
  let '(s1, i_fs) := alloc_funcs s m.(mod_funcs) inst in
  let '(s2, i_ts) := alloc_tabs s1 tables in
  let '(s3, i_ms) := alloc_mems s2 (map modmem_type m.(mod_mems)) in
  let '(s4, i_gs) := alloc_globs s3 globals gvs in
  let '(s5, i_es) := alloc_elems s4 elements rvs in
   let '(s6, i_ds) := alloc_datas s5 m.(mod_datas) in
   let '(s', i_tags) := alloc_tags s6 (List.concat m.(mod_types)) m.(mod_tags) in
  (s'_goal = upd_s_types
    (upd_s_tag_ids s' (s.(s_tag_ids) ++ tag_defined_ids typeids m.(mod_tags))) registry) /\
  (inst.(inst_types) = List.concat m.(mod_types)) /\
  (inst.(inst_funcs) = ((ext_funcs imps) ++ i_fs)) /\
  (inst.(inst_tables) = ((ext_tables imps) ++ i_ts)) /\
  (inst.(inst_mems) = ((ext_mems imps) ++ i_ms)) /\
  (inst.(inst_globals) = ((ext_globals imps) ++ i_gs)) /\
  (inst.(inst_elems) = i_es) /\
  (inst.(inst_datas) = i_ds) /\
   (inst.(inst_exports) = (map (get_exportinst inst) m.(mod_exports))) /\
   (inst.(inst_tags) = ext_tags imps ++ i_tags).

Definition dummy_table : tableinst :=
  {| tableinst_elem := nil; tableinst_type :=
    Build_table_type (Build_limits N0 None) (Closed_ref true (CH_abstract HT_func)) |}.

Definition module_func_typing (c : t_context) (mf : module_func) (tf : function_type) : Prop :=
  let '{| modfunc_type := x; modfunc_locals := t_locs; modfunc_body := b_es |} := mf in
  let '(Tf tn tm) := tf in
  lookup_function_type c.(tc_types) x = Some (Tf tn tm) /\
  let c' := upd_local_label_return c (tn ++ t_locs) [::tm] (Some tm) in
  be_typing c' b_es (Tf [::] tm) /\
  (* Revise when non-defaultable types are added *)
  default_vals t_locs <> None.

Definition module_table_typing (c: t_context) (t : module_table) (tabt: table_type) : bool :=
  tabletype_valid t.(modtab_type) && (t.(modtab_type) == tabt).

Definition module_mem_typing (c: t_context) (m : module_mem) (mt: memory_type) : bool :=
  memtype_valid m.(modmem_type) && (m.(modmem_type) == mt).

Definition const_binop (t : number_type) (op : binop) : bool :=
  match t, op with
  | T_i32, Binop_i BOI_add | T_i32, Binop_i BOI_sub | T_i32, Binop_i BOI_mul
  | T_i64, Binop_i BOI_add | T_i64, Binop_i BOI_sub | T_i64, Binop_i BOI_mul => true
  | _, _ => false
  end.

Definition const_expr (c : t_context) (b_e : basic_instruction) : bool :=
  match b_e with
  | BI_const_num _ => true
  | BI_const_vec _ => true
  | BI_ref_null _ => true
  | BI_ref_func _ => true
  | BI_ref_i31 => true
  | BI_binop t op => const_binop t op
  | BI_global_get k =>
      match lookup_N c.(tc_globals) k with
      | None => false
      | Some t => t.(tg_mut) == MUT_const
      end
  | _ => false
  end.

Definition const_exprs (c : t_context) (es : list basic_instruction) : bool :=
  seq.all (const_expr c) es.

Definition extended_const_expr (c : t_context) (e : basic_instruction) : bool :=
  const_expr c e.

Definition extended_const_exprs (c : t_context) (es : list basic_instruction) : bool :=
  seq.all (extended_const_expr c) es.

Definition const_context_add_global (c : t_context) (gt : global_type) : t_context :=
  {| tc_types := c.(tc_types);
     tc_funcs := c.(tc_funcs);
     tc_tables := c.(tc_tables);
     tc_mems := c.(tc_mems);
     tc_globals := c.(tc_globals) ++ [::gt];
     tc_elems := c.(tc_elems);
     tc_datas := c.(tc_datas);
     tc_locals := c.(tc_locals);
     tc_labels := c.(tc_labels);
     tc_return := c.(tc_return);
     tc_refs := c.(tc_refs);
      tc_tags := c.(tc_tags);
      tc_defined_types := c.(tc_defined_types) |}.

Definition const_context_add_globals (c : t_context) (gts : list global_type) : t_context :=
  {| tc_types := c.(tc_types);
     tc_funcs := c.(tc_funcs);
     tc_tables := c.(tc_tables);
     tc_mems := c.(tc_mems);
     tc_globals := c.(tc_globals) ++ gts;
     tc_elems := c.(tc_elems);
     tc_datas := c.(tc_datas);
     tc_locals := c.(tc_locals);
     tc_labels := c.(tc_labels);
     tc_return := c.(tc_return);
     tc_refs := c.(tc_refs);
      tc_tags := c.(tc_tags);
      tc_defined_types := c.(tc_defined_types) |}.

Definition extended_global_typing (c : t_context) (g : module_global) : Prop :=
  extended_const_exprs c g.(modglob_init) /\
  be_typing c g.(modglob_init) (Tf nil [::g.(modglob_type).(tg_t)]).

(* Check each initializer before exposing its own type.  Thus immutable
   predecessors are visible, but self and forward references are not. *)
Fixpoint extended_globals_typing (c : t_context) (gs : list module_global) : Prop :=
  match gs with
  | nil => True
  | g :: gs' =>
      extended_global_typing c g /\
      extended_globals_typing (const_context_add_global c g.(modglob_type)) gs'
  end.

Definition module_global_typing (c : t_context) (g : module_global) (tg : global_type) : Prop :=
  let '{| modglob_type := tg'; modglob_init := es |} := g in
  const_exprs c es /\
  tg = tg' /\
    typing.be_typing c es (Tf nil [::tg.(tg_t)]).

Definition elemmode_valid (c: t_context) (emode: module_elemmode) (t: reference_type) : Prop :=
  match emode with
  | ME_passive => True
  | ME_active tidx es =>
      exists tabtype,
      lookup_N c.(tc_tables) tidx = Some tabtype /\
      let '{| tt_limits := t_lim; tt_elem_type := rt |} := tabtype in
      rt = t /\
      typing.be_typing c es (Tf nil [::T_num T_i32]) /\
      const_exprs c es
  | ME_declarative => True
  end.

Definition module_elem_typing (c : t_context) (e : module_element) (t: reference_type) : Prop :=
  let '{| modelem_type := t'; modelem_init := e_inits; modelem_mode := emode |} := e in
  t = t' /\
  List.Forall (fun es => const_exprs c es /\ typing.be_typing c es (Tf nil [::T_ref t])) e_inits /\
  elemmode_valid c emode t.  

Definition datamode_valid (c: t_context) (dmode: module_datamode) : Prop :=
  match dmode with
  | MD_passive => True
  | MD_active midx es =>
      exists memtype,
      lookup_N c.(tc_mems) midx = Some memtype /\
      typing.be_typing c es (Tf nil [::T_num T_i32]) /\
      const_exprs c es
  end.

Definition module_data_typing (c : t_context) (m_d : module_data) (t: ok): Prop :=
  let '{| moddata_init := bs; moddata_mode := dmode |} := m_d in
  datamode_valid c dmode /\
  t = tt.

Definition module_start_typing (c : t_context) (ms : module_start) : bool :=
  let x := ms.(modstart_func) in
  match lookup_N c.(tc_funcs) x with
  | None => false
  | Some tf => tf == (Tf nil nil)
  end.

Definition module_import_desc_typing (c : t_context) (imp_desc : module_import_desc) (e : extern_type) : bool := 
  match imp_desc with
  | MID_func i => (option_map ET_func (lookup_function_type c.(tc_types) i) == Some e)
  | MID_table t_t =>
      tabletype_valid t_t && (e == ET_table t_t)
  | MID_mem mt =>
      memtype_valid mt && (e == ET_mem mt)
  | MID_global gt => ET_global gt == e
  | MID_tag i =>
      match lookup_function_type c.(tc_types) i with
      | Some (Tf ps nil) => e == ET_tag ps
      | _ => false
      end
  end.

Definition module_import_typing (c: t_context) (imp: module_import) (e: extern_type) :=
  module_import_desc_typing c imp.(imp_desc) e.

Definition module_export_desc_typing (c : t_context) (d : module_export_desc) (e : extern_type) : bool :=
  match (d, e) with
  | (MED_func i, ET_func tf) =>
    match lookup_N c.(tc_funcs) i with
    | None => false
    | Some tf' => tf == tf'
    end
  | (MED_table i, ET_table t_t) =>
    match lookup_N c.(tc_tables) i with
    | None => false
    | Some lim' => t_t == lim'
    end
  | (MED_mem i, ET_mem t_m) =>
    match lookup_N c.(tc_mems) i with
    | None => false
    | Some lim' => t_m == lim' 
    end
  | (MED_global i, ET_global gt) =>
    match lookup_N c.(tc_globals) i with
    | None => false
    | Some gt' => gt == gt'
    end
  | (MED_tag i, ET_tag ps) =>
    match lookup_N c.(tc_tags) i with
    | None => false
    | Some ps' => ps == ps'
    end
  | (_, _) => false
  end.

Definition pred_option {A} (p : A -> bool) (a_opt : option A) : bool :=
  match a_opt with
  | None => true
  | Some a => p a
  end.

Definition module_export_typing (c: t_context) (exp: module_export) (e: extern_type) :=
  module_export_desc_typing c exp.(modexp_desc) e.

Definition nlist_nodup : list N -> list N := List.nodup N.eq_dec.

(* This filters duplicate using the most native method. The spec is ambiguous on how a 'set' should be implemented to be fair. *)
Fixpoint be_get_funcidx (be: basic_instruction) : list funcidx :=
  match be with
  | BI_ref_func x => [:: x]
  | BI_call x => [:: x]
  | BI_block _ bes => nlist_nodup (List.concat (List.map be_get_funcidx bes))
  | BI_try_table _ _ bes => nlist_nodup (List.concat (List.map be_get_funcidx bes))
  | BI_if _ bes1 bes2 => nlist_nodup (List.concat (List.map be_get_funcidx bes1) ++ List.concat (List.map be_get_funcidx bes2))
  | BI_loop _ bes => nlist_nodup (List.concat (List.map be_get_funcidx bes))
  | _ => nil
  end.

Definition expr_get_funcidx (bes: expr) : list funcidx :=
  nlist_nodup (List.concat (List.map be_get_funcidx bes)).

Definition module_globals_get_funcidx (gs: list module_global) :=
  nlist_nodup (List.concat (List.map (fun x => expr_get_funcidx x.(modglob_init)) gs)).

Definition module_elem_get_funcidx (el: module_element) :=
  nlist_nodup (List.concat (List.map expr_get_funcidx el.(modelem_init)) ++
    match el.(modelem_mode) with
    | ME_active _ es => expr_get_funcidx es
    | _ => nil
    end).

Definition module_elems_get_funcidx (els: list module_element) :=
  nlist_nodup (List.concat (List.map module_elem_get_funcidx els)).

Definition module_data_get_funcidx (d: module_data) :=
    match d.(moddata_mode) with
    | MD_active _ es => expr_get_funcidx es
    | _ => nil
    end.

Definition module_datas_get_funcidx (ds: list module_data) :=
  nlist_nodup (List.concat (List.map module_data_get_funcidx ds)).

Definition module_export_get_funcidx (exp: module_export) : list funcidx :=
  match exp.(modexp_desc) with
  | MED_func fid => [::fid]
  | _ => nil
  end.

Definition module_exports_get_funcidx (exps: list module_export) :=
  nlist_nodup (List.concat (List.map module_export_get_funcidx exps)).

(** std-doc: the set of function indices occurring in the module, except in its
  functions or start function.

  Used in generating the refs components.

  What this actually includes is quite difficult to find. In conclusion,
  funcrefs can only appear in globals/elems/datas/exports with the above excluded.

  The reference interpreter has an implementation that collects all 'free' variables:
  https://github.com/WebAssembly/spec/blob/main/interpreter/syntax/free.ml

  Check in particular all the entries that could produce the `funcs` field.
 **)
Definition module_filter_funcidx (m: module) : list funcidx :=
  nlist_nodup
    ((module_globals_get_funcidx m.(mod_globals)) ++
       (module_elems_get_funcidx m.(mod_elems)) ++
       (module_datas_get_funcidx m.(mod_datas)) ++
       (module_exports_get_funcidx m.(mod_exports))
    ).

Definition export_name_unique (exps: list module_export) : bool :=
  List.nodup name_eq_dec (map modexp_name exps) == (map modexp_name exps).

(* Artificial restriction in and prior to Wasm 2.0 that only one memory is allowed. Drop this condition when a future update allows this. *)
Definition wasm_2_memory_count_check (ms: list module_mem) (ims: list memory_type) : bool :=
  (List.length ms) + (List.length ims) <= 1.
                            
(* We deliberately omit the artificial restriction on the length of memory here. *)
Definition module_components_typing (m : module) (impts : list extern_type) (expts : list extern_type) : Prop :=
  exists fts tts mts gts rts dts,
  let '{|
    mod_types := groups;
    mod_funcs := fs;
    mod_tables := ts;
    mod_mems := ms;
    mod_globals := gs;
    mod_elems := els;
    mod_datas := ds;
    mod_start := i_opt;
    mod_imports := imps;
    mod_exports := exps;
    mod_tags := tags;
  |} := m in
  let tfs := List.concat groups in
  let ifts := ext_t_funcs impts in
  let its := ext_t_tables impts in
  let ims := ext_t_mems impts in
  let igs := ext_t_globals impts in
  let xs := module_filter_funcidx m in
  let c := {|
    tc_types := tfs;
    tc_funcs := ifts ++ fts;
    tc_tables := its ++ tts;
    tc_mems := ims ++ mts;
    tc_globals := igs ++ gts;
    tc_elems := rts;
    tc_datas := dts;
    tc_locals := nil;
    tc_labels := nil;
    tc_return := None;
    tc_refs := xs;
    tc_tags := ext_t_tags impts ++ map (gen_tag_instance tfs) tags;
    tc_defined_types := nil;
  |} in
  let c' := {|
    tc_types := tfs;
    tc_funcs := c.(tc_funcs);
    tc_tables := c.(tc_tables);
    tc_mems := c.(tc_mems);
    tc_globals := igs;
    tc_elems := nil;
    tc_datas := nil;
    tc_locals := nil;
    tc_labels := nil;
    tc_return := None;
    tc_refs := xs;
    tc_tags := nil;
    tc_defined_types := nil;
  |} in
  List.Forall source_subtype_valid tfs /\
  List.Forall2 (module_func_typing c) fs fts /\
  List.Forall2 (module_table_typing c') ts tts /\
  List.Forall2 (module_mem_typing c') ms mts /\
  wasm_2_memory_count_check ms ims /\
   (gts = map modglob_type gs /\ extended_globals_typing c' gs) /\
   List.Forall2 (module_elem_typing (const_context_add_globals c' gts)) els rts /\
   List.Forall2 (module_data_typing (const_context_add_globals c' gts)) ds dts /\
  pred_option (module_start_typing c) i_opt /\
  List.Forall2 (module_import_typing c) imps impts /\
  List.Forall2 (module_export_typing c) exps expts /\
   export_name_unique exps /\
   List.Forall (fun x => exists ps,
     lookup_function_type tfs x = Some (Tf ps nil)) tags.

(** Explicit source annotations have the value/heap grammar of the pinned
    final specification. Bottom is deliberately absent: it remains available
    in operand-stack typing, not in this annotation domain. *)
Inductive source_heap_wellformed (types : type_context) : heap_type -> Prop :=
| shwf_abstract : forall h,
    (forall index, h <> HT_type index) ->
    source_heap_wellformed types h
| shwf_index : forall index declaration,
    List.nth_error types (N.to_nat index) = Some declaration ->
    source_heap_wellformed types (HT_type index).

Inductive source_value_wellformed (types : type_context) : value_type -> Prop :=
| svwf_num : forall n, source_value_wellformed types (T_num n)
| svwf_vec : forall v, source_value_wellformed types (T_vec v)
| svwf_ref : forall nullable heap,
    source_heap_wellformed types heap ->
    source_value_wellformed types (T_ref (Ref_type nullable heap)).

Definition source_local_closesb registry names t :=
  match gc_type_context.close_value_type names 0 t with
  | Some closed => gc_declaration_typing.closed_value_validb registry closed
  | None => false
  end.

Definition module_locals_closingb registry names (m : module) :=
  List.forallb
    (fun f => List.forallb (source_local_closesb registry names) f.(modfunc_locals))
    m.(mod_funcs).

(** Collect SOURCE type occurrences, including unreachable instructions.
    The synthetic nullable reference for an ordinary type index checks scope
    through the existing closing map; it is never a runtime descriptor. *)
Definition source_type_index_occurrence x := T_ref (Ref_type true (HT_type x)).

Definition block_source_types bt :=
  match bt with
  | BT_id x => [:: source_type_index_occurrence x]
  | BT_valtype None => nil
  | BT_valtype (Some t) => [:: t]
  end.

(** Shape constraints are separate from the value-annotation domain. In
    particular a block index must denote a FUNCTION, not merely exist. *)
Definition source_block_annotation_shape (types : type_context) bt : Prop :=
  match bt with
  | BT_id index => exists signature, lookup_function_type types index = Some signature
  | BT_valtype _ => True
  end.

Fixpoint instruction_annotation_shape (types : type_context)
    (be : basic_instruction) {struct be} : Prop :=
  let nested bes := List.Forall (fun p : Prop => p)
    (List.map (fun b => instruction_annotation_shape types b) bes) in
  match be with
  | BI_select (Some ts) => exists t, ts = [::t]
  | BI_block bt es | BI_loop bt es | BI_try_table bt _ es =>
      source_block_annotation_shape types bt /\ nested es
  | BI_if bt es1 es2 =>
      source_block_annotation_shape types bt /\ nested es1 /\ nested es2
  | _ => True
  end.

Fixpoint instruction_source_types (be : basic_instruction) : list value_type :=
  let nested bes := List.concat (List.map instruction_source_types bes) in
  match be with
  | BI_ref_null h => [:: T_ref (Ref_type true h)]
  | BI_select (Some ts) => ts
  | BI_block bt bes | BI_loop bt bes | BI_try_table bt _ bes =>
      block_source_types bt ++ nested bes
  | BI_if bt bes1 bes2 => block_source_types bt ++ nested bes1 ++ nested bes2
  | BI_call_indirect _ x | BI_return_call_indirect _ x
  | BI_call_ref x | BI_return_call_ref x => [:: source_type_index_occurrence x]
  | _ => nil
  end.

Definition expression_source_types bes :=
  List.concat (List.map instruction_source_types bes).

Definition import_source_types (imp : module_import) :=
  match imp.(imp_desc) with
  | MID_func x | MID_tag x => [:: source_type_index_occurrence x]
  | MID_table tab => [:: T_ref tab.(tt_elem_type)]
  | MID_global gt => [:: gt.(tg_t)]
  | MID_mem _ => nil
  end.

Definition element_source_types (elem : module_element) :=
  T_ref elem.(modelem_type) ::
  (List.concat (List.map expression_source_types elem.(modelem_init)) ++
    match elem.(modelem_mode) with
    | ME_active _ es => expression_source_types es
    | _ => nil
    end).

Definition module_source_types (m : module) :=
  List.concat (List.map
    (fun f => source_type_index_occurrence f.(modfunc_type) ::
      f.(modfunc_locals) ++ expression_source_types f.(modfunc_body)) m.(mod_funcs)) ++
  List.map (fun t => T_ref t.(modtab_type).(tt_elem_type)) m.(mod_tables) ++
  List.concat (List.map (fun g => g.(modglob_type).(tg_t) ::
    expression_source_types g.(modglob_init)) m.(mod_globals)) ++
  List.concat (List.map import_source_types m.(mod_imports)) ++
  List.concat (List.map element_source_types m.(mod_elems)) ++
  List.concat (List.map (fun d =>
    match d.(moddata_mode) with
    | MD_active _ es => expression_source_types es
    | MD_passive => nil
    end) m.(mod_datas)).

Definition module_source_types_closingb registry names m :=
  List.forallb (source_local_closesb registry names) (module_source_types m).

Definition module_source_annotations_wellformed (m : module) : Prop :=
  List.Forall (source_value_wellformed (List.concat m.(mod_types)))
    (module_source_types m).

Definition module_typing (m : module) (impts expts : list extern_type) : Prop :=
  (exists registry ids,
    close_and_validate_type_groups nil (module_type_groups m) = Some (registry, ids) /\
    source_type_identitiesb registry ids (List.concat m.(mod_types)) ids = true /\
    module_runtime_types_closedb registry ids m = true /\
    module_source_annotations_wellformed m) /\
  module_components_typing m impts expts.

(** std-doc:
For the purpose of checking external values against imports, such values are classified by external types. The following auxiliary typing rules specify this typing relation relative to a store S in which the referenced instances live.
*)
Definition external_typing (s: store_record) (e: extern_value) (t: closed_extern_type) :=
  ext_typing s e = Some t.

Definition instantiate_globals f (hs : host_state) (s' : store_record) m (g_inits: list value) : Prop :=
  List.Forall2 (fun g v =>
      opsem.reduce_trans (hs, s', f, to_e_list g.(modglob_init))
                         (hs, s', f, [::v_to_e v]))
    m.(mod_globals) g_inits.

Definition const_frame_add_global (f : frame) (addr : globaladdr) (source : global_type) : frame :=
  let inst := f.(f_inst) in
  Build_frame f.(f_locs)
     {| inst_defined_types := inst.(inst_defined_types);
        inst_context := const_context_add_global inst.(inst_context) source;
       inst_types := inst.(inst_types);
       inst_funcs := inst.(inst_funcs);
       inst_tables := inst.(inst_tables);
       inst_mems := inst.(inst_mems);
       inst_globals := inst.(inst_globals) ++ [::addr];
       inst_elems := inst.(inst_elems);
        inst_datas := inst.(inst_datas);
        inst_tags := inst.(inst_tags);
        inst_exports := inst.(inst_exports) |}.

(* Sequential allocation makes precisely the already initialized globals
   available to the next initializer.  This relation is the execution-side
   counterpart of [extended_globals_typing]. *)
Inductive global_init_chain (hs : host_state) :
    store_record -> frame -> list module_global ->
    store_record -> frame -> list value -> Prop :=
| global_init_chain_nil : forall s f,
    global_init_chain hs s f nil s f nil
| global_init_chain_cons : forall s f g gs v closed s1 addr s2 f2 vs,
    reduce_trans (hs, s, f, to_e_list g.(modglob_init))
                 (hs, s, f, [::v_to_e v]) ->
    close_global_type f.(f_inst).(inst_defined_types) g.(modglob_type) = Some closed ->
    alloc_glob s (closed, v) = (s1, addr) ->
    global_init_chain hs s1 (const_frame_add_global f addr g.(modglob_type)) gs s2 f2 vs ->
    global_init_chain hs s f (g :: gs) s2 f2 (v :: vs).

Definition instantiate_elems f (hs : host_state) (s' : store_record) m (r_inits: list (list value_ref)) : Prop :=
  List.Forall2
    (fun e rs => List.Forall2
                   (fun bes r =>
                      opsem.reduce_trans
                        (hs, s', f, to_e_list bes)
                        (hs, s', f, [::v_to_e (VAL_ref r)]))
                   e.(modelem_init) rs)
    m.(mod_elems)
    r_inits.

Definition get_init_expr_elem (i: nat) (elem: module_element) : list basic_instruction :=
  match elem.(modelem_mode) with
  | ME_passive => nil
  | ME_active tidx bes =>
      bes ++
        [::BI_const_num (VAL_int32 (Wasm_int.int_of_Z i32m Z0));
         BI_const_num (VAL_int32 (Wasm_int.int_of_Z i32m (Z.of_nat (length elem.(modelem_init)))));
         BI_table_init tidx (N.of_nat i);
         BI_elem_drop (N.of_nat i)]
  | ME_declarative => [::BI_elem_drop (N.of_nat i)]
  end.

Definition get_init_expr_elems (elems: list module_element) : list basic_instruction :=
  List.concat (mapi (fun n => get_init_expr_elem n) elems).

Definition get_init_expr_data (i: nat) (data: module_data) : list basic_instruction :=
  match data.(moddata_mode) with
  | MD_passive => nil
  | MD_active midx bes =>
      bes ++ [::BI_const_num (VAL_int32 (Wasm_int.int_zero i32m)); BI_const_num (VAL_int32 (Wasm_int.int_of_Z i32m (Z.of_nat (length data.(moddata_init))))); BI_memory_init (N.of_nat i); BI_data_drop (N.of_nat i)]
  end.

Definition get_init_expr_datas (datas: list module_data) : list basic_instruction :=
  List.concat (mapi (fun n => get_init_expr_data n) datas).

Definition get_init_expr_start (mstart: option module_start) : list basic_instruction :=
  match mstart with
  | Some (Build_module_start n) => [::BI_call n]
  | _ => nil
  end.

(** Source-cache compatibility profile until the shared closed extern boundary
    is connected. Equality is never allowed to alias module-local type numbers:
    the function/table/global guards below require closing with no local names.
    Tag identity is checked separately by mandatory canonical tag matching. *)
Definition limits_subtyping (l1 l2: limits) : bool :=
  (N.leb l2.(lim_min) l1.(lim_min)) &&
    match l1.(lim_max), l2.(lim_max) with
    | _, None => true
    | Some max1, Some max2 => N.leb max1 max2
    | _, _ => false
    end.

Definition import_func_subtyping (t1 t2: function_type) : bool :=
  let portable t := let 'Tf ps rs := t in
    List.forallb (source_local_closesb nil nil) (ps ++ rs) in
  (t1 == t2) && portable t1 && portable t2.

Definition import_table_subtyping (t1 t2: table_type) : bool :=
  (t1.(tt_elem_type) == t2.(tt_elem_type)) &&
    limits_subtyping t1.(tt_limits) t2.(tt_limits) &&
    source_local_closesb nil nil (T_ref t1.(tt_elem_type)) &&
    source_local_closesb nil nil (T_ref t2.(tt_elem_type)).

Definition import_mem_subtyping (t1 t2: memory_type) : bool :=
  limits_subtyping t1 t2.

Definition import_global_subtyping (t1 t2: global_type) : bool :=
  (t1 == t2) &&
    source_local_closesb nil nil t1.(tg_t) &&
    source_local_closesb nil nil t2.(tg_t).

(** Compatibility of the current source-typed runtime's payload caches. This
    closes with NO module-local names and compares CLOSED types, so indexed
    payloads cannot pass by coincident source index numbers. It is not nominal
    tag identity; the mandatory check below supplies that independently. *)
Definition portable_tag_parameters (a b : result_type) : bool :=
  match gc_type_context.close_function_type nil 0 (Tf a nil),
        gc_type_context.close_function_type nil 0 (Tf b nil) with
  | Some x, Some y =>
      if gc_type_context.closed_function_type_eq_dec x y then true else false
  | _, _ => false
  end.

Definition portable_source_value (t : closed_value_type) : option value_type :=
  match t with
  | CV_num n => Some (T_num n)
  | CV_vec v => Some (T_vec v)
  | CV_ref n (CH_abstract h) => Some (T_ref (Ref_type n h))
  | _ => None
  end.

Lemma portable_source_value_inverse t ct :
  gc_type_context.close_value_type nil 0 t = Some ct ->
  portable_source_value ct = Some t.
Proof.
  destruct t as [n|v|[n h]|]; simpl.
  - by move => [<-].
  - by move => [<-].
  - destruct h; simpl; try (by move => E; injection E as <-).
    unfold gc_type_context.close_type_index => /=.
    by destruct t.
  - discriminate.
Qed.

Lemma portable_source_parameters_inverse ps cps :
  those0 (List.map (gc_type_context.close_value_type nil 0) ps) = Some cps ->
  those0 (List.map portable_source_value cps) = Some ps.
Proof.
  move: cps; induction ps as [|p ps IH]; move => cps => /=.
  - by move => [<-].
  - destruct (gc_type_context.close_value_type nil 0 p) as [cp|] eqn:Head => //.
    destruct (those0 (List.map (gc_type_context.close_value_type nil 0) ps))
      as [cps'|] eqn:Tail => //.
    move => [<-] => /=.
    by rewrite (portable_source_value_inverse p cp Head) (IH _ (Logic.eq_refl _)).
Qed.

Lemma portable_tag_parameters_equal a b :
  portable_tag_parameters a b -> a = b.
Proof.
  unfold portable_tag_parameters, gc_type_context.close_function_type => /=.
  destruct (those0 (List.map (gc_type_context.close_value_type nil 0) a))
    as [ca|] eqn:A => //.
  destruct (those0 (List.map (gc_type_context.close_value_type nil 0) b))
    as [cb|] eqn:B => //.
  destruct (gc_type_context.closed_function_type_eq_dec
    (Closed_ft ca nil) (Closed_ft cb nil)) as [E|] => //.
  injection E as Eps; subst cb.
  move => _.
  have IA := portable_source_parameters_inverse a ca A.
  have IB := portable_source_parameters_inverse b ca B.
  by rewrite IA in IB; injection IB.
Qed.

Definition tag_import_matching (s : store_record) registry names index value : bool :=
  match value with
  | EV_tag address =>
      match lookup_N s.(s_tag_ids) address, lookup_N names index,
            lookup_N s.(s_tags) address with
      | Some actual, Some expected, Some parameters =>
          match gc_type_context.expand_function_type s.(s_types) actual,
                gc_type_context.expand_function_type registry expected,
                gc_type_context.close_function_type nil 0 (Tf parameters nil) with
          | Some (Closed_ft actual_ps nil), Some (Closed_ft _ nil), Some cache =>
              (if gc_type_context.closed_function_type_eq_dec
                    cache (Closed_ft actual_ps nil) then true else false) &&
              gc_type_context.defined_type_equiv registry actual expected
          | _, _, _ => false
          end
      | _, _, _ => false
      end
  | _ => false
  end.

Definition tag_imports_matching (s : store_record) registry names imports values :=
  all2 (fun imp value =>
    match imp.(imp_desc) with
    | MID_tag index => tag_import_matching s registry names index value
    | _ => true
    end) imports values.

Definition module_tag_imports_matching (s : store_record) (m : module) values :=
  match close_and_validate_type_groups s.(s_types) (module_type_groups m) with
  | Some (registry, names) =>
      tag_imports_matching s registry names m.(mod_imports) values
  | None => false
  end.

Definition import_subtyping (t1 t2: extern_type) : bool :=
  match t1, t2 with
  | ET_func tf1, ET_func tf2 =>
      import_func_subtyping tf1 tf2
  | ET_table tt1, ET_table tt2 =>
      import_table_subtyping tt1 tt2
  | ET_mem tm1, ET_mem tm2 =>
      import_mem_subtyping tm1 tm2
  | ET_global tg1, ET_global tg2 =>
      import_global_subtyping tg1 tg2
  | ET_tag a, ET_tag b => portable_tag_parameters a b
  (* This cache-compatibility predicate is not a complete tag link check.
     instantiate additionally requires module_tag_imports_matching. *)
  | _, _ => false
  end.

Lemma import_subtyping_tag_parameters ts1 ts2 :
  List.Forall2 import_subtyping ts1 ts2 ->
  ext_t_tags ts1 = ext_t_tags ts2.
Proof.
  move => H; induction H => /=; first done.
  destruct x, y; simpl in * => //.
  by rewrite (portable_tag_parameters_equal r r0 H) IHForall2.
Qed.

Lemma external_typing_tag_parameters s vs ts :
  List.Forall2 (external_typing s) vs ts ->
  those (map (lookup_N s.(s_tag_ids)) (ext_tags vs)) = Some (closed_ext_t_tags ts).
Proof.
  move => H; induction H => /=; first done.
  destruct x, y; unfold external_typing, ext_typing in H; simpl in *;
    try by remove_bools_options.
  all: try exact IHForall2.
  all: remove_bools_options.
  all: rewrite -those_those0 in IHForall2.
  all: by rewrite -those_those0 /= IHForall2.
Qed.
(** Canonical import boundary. Both operands have already been closed in
    their respective instances; source indices are not compared here. *)
Definition close_import_desc registry names (source : module_import_desc) :
    option closed_extern_type :=
  match source with
  | MID_func index =>
      match lookup_N names index with
      | None => None
      | Some id =>
          match gc_type_context.expand_function_type registry id with
          | Some _ => Some (CET_func id)
          | None => None
          end
      end
  | MID_table t => option_map CET_table (close_table_type names t)
  | MID_mem t => Some (CET_mem t)
  | MID_global t => option_map CET_global (close_global_type names t)
  | MID_tag index =>
      match lookup_N names index with
      | Some id =>
          match gc_type_context.expand_function_type registry id with
          | Some (Closed_ft _ nil) => Some (CET_tag id)
          | _ => None
          end
      | None => None
      end
  end.

Definition closed_reference_equivb registry (a b : closed_reference_type) : bool :=
  closed_value_matchesb registry (closed_reference_value a) (closed_reference_value b) &&
  closed_value_matchesb registry (closed_reference_value b) (closed_reference_value a).

Definition closed_import_subtyping registry (actual expected : closed_extern_type) : bool :=
  match actual, expected with
  | CET_func a, CET_func b =>
      match gc_type_context.expand_function_type registry a,
            gc_type_context.expand_function_type registry b with
      | Some _, Some _ => gc_type_context.defined_type_matches registry a b
      | _, _ => false
      end
  | CET_table a, CET_table b =>
      closed_reference_equivb registry a.(tt_elem_type) b.(tt_elem_type) &&
      limits_subtyping a.(tt_limits) b.(tt_limits)
  | CET_mem a, CET_mem b => import_mem_subtyping a b
  | CET_global a, CET_global b =>
      (a.(tg_mut) == b.(tg_mut)) &&
      closed_value_matchesb registry a.(tg_t) b.(tg_t) &&
      match b.(tg_mut) with
      | MUT_const => true
      | MUT_var => closed_value_matchesb registry b.(tg_t) a.(tg_t)
      end
  | CET_tag a, CET_tag b =>
      match gc_type_context.expand_function_type registry a,
            gc_type_context.expand_function_type registry b with
      | Some (Closed_ft _ nil), Some (Closed_ft _ nil) =>
          gc_type_context.defined_type_equiv registry a b
      | _, _ => false
      end
  | _, _ => false
  end.

(* In Wasm 2.0, the module exports are now a part of the module instance. *)
Definition instantiate (s : store_record) (m : module) (v_imps : list extern_value)
                       (z : (store_record * frame * list basic_instruction)) : Prop :=
  let '(s_end, f, bes) := z in
  exists t_imps_mod t_imps t_exps hs' inst g_inits r_inits closed_expected,
    module_typing m t_imps_mod t_exps /\
    List.Forall2 (external_typing s) v_imps t_imps /\
    those (map (close_import_desc s_end.(s_types) inst.(inst_defined_types))
      (map imp_desc m.(mod_imports))) = Some closed_expected /\
    List.Forall2 (closed_import_subtyping s_end.(s_types)) t_imps closed_expected /\
    alloc_module s m v_imps g_inits r_inits (s_end, inst) /\
    let inst_init := inst in
    let f_init := Build_frame nil inst_init in
    (* Init values *)
    instantiate_globals f_init hs' s_end m g_inits /\
    instantiate_elems f_init hs' s_end m r_inits /\
    f = Build_frame nil inst /\
      bes = get_init_expr_elems m.(mod_elems) ++ get_init_expr_datas m.(mod_datas) ++ get_init_expr_start m.(mod_start).

End Instantiation_spec.
