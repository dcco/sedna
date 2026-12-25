open Commons.Try_log
open Tc.Tc_hook

	(*
		basic test framework
	*)

let case_files dirFlag case_dir =
	Sys.readdir case_dir
	|> Array.to_list
	|> List.map (Filename.concat case_dir)
	|> List.filter (fun f -> (Sys.is_directory f) = dirFlag)
	|> List.sort String.compare

let tc_hook_valid path () =
	hookLogRes (fun e ->
		Alcotest.failf "Type-checking failed for %s:\n%s" path e
	) (tcFile path)

let tc_hook_invalid path () =
	hookLogResFail (fun _ ->
		Alcotest.failf "Type-checking (incorrectly) passed for %s\n" path
	) (tcFile path)

let tc_tests dir hook =
  case_files true dir
  |> List.concat_map (fun subdir ->
    case_files false subdir
    |> List.map (fun path ->
      (*let name = Filename.basename path in*)
      Alcotest.test_case path `Quick (hook path)))

let () =
	Alcotest.run "Tc" [
		("valid tests", tc_tests "valid" tc_hook_valid);
		("invalid tests", tc_tests "invalid" tc_hook_invalid)
	];;
