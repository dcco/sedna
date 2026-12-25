open Commons.Try_log
open Commons.Tree_map
open Parser.Parse_commons
open Parser.Parse_exp
open Parser.Parse_hook
open Codegen.Fin_ast
open Builtin
open Resolve
open Resolve.Res_cont
open Resolve.Res_exp
open Tc_err
open Tc_exp

let tcFile (fname: string): ((string * gen_dec) list) try_log_res =
		(* parse data *)
	let*! tkList = loadTokenList fname in
	let*! sec = tryWithErrLog string_of_parse_err (parseMain tkList) in
		(* namespace resolution (w/ basic builtin env) *)
	let virtTree = Builtin_core.builtinTreeMap () in
	let resEnv = builtin_env virtTree in
	let*! canonAst = tryWithErrLog string_of_rs_err (resolve_section resEnv true sec) in
		(* builtins -> bindings *)
	let virtBindings = try (List.map (fun (path, vdl) ->
		(List.nth path 0, List.map (fun vd -> (path, vd)) vdl)
	) (flatten_tree virtTree))
	with Invalid_argument _ -> failwith "BUG: tc_hook.ml - Empty path for virtual binding." in
	let*! canonBindings = tryWithErrLog string_of_rs_err (
		let* resBindings = map_try_res (fun (l, subBindings) ->
			Res_type.resolve_virt_bindings resEnv l Lexing.dummy_pos subBindings
		) virtBindings in Valid (List.concat resBindings)
	) in
		(* type resolution *)
	let typeEnv = Tc_cont.builtin_tenv canonBindings in
	tryWithErrLog string_of_tc_err (tc_section typeEnv canonAst)
