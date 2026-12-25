open Parser.Lex_token
open Commons.Tree_map
open Parser.Dusk_type
open Parser.Dusk_ext_lib

	(*
		virtual declarations: special declarations to "compile" builtin functions / types
		* symbols: < builtin functions, and what they should compile to >
		-- binary expression ASM
		-- internal bindings
			< miscellaneous special function that executes at compile-time >
		-- external bindings
			< int list determines which parameters are "outside" >
		-- user-defined: < not a builtin function >
		* type definition: < builtin types w/ a concrete definition (mostly ADTs) >
	*)

type raw_bind =
	PrimBind of string
	| RawBind of string

let pb x = PrimBind x
let rb x = RawBind x

type sym =
	UnaryASMSym of string
	| BinaryASMSym of string
	| InternalSym of string
	| ExternalSym
		(* binding name, function ptr flag, argument modifiers *)
	| ExternalSym2 of string * bool * arg_mod list
	| UserDefSym

type 'm virt_dec =
	SymVD of sym * 'm fun_type
	| TDefVD of 'm raw_tdef

type ('b, 'm) virt_bind = 'b * 'm virt_dec * l_pos

type m_virt_bind = (raw_bind, qual_name) virt_bind

	(*
		builtins
	*)

let toVirtList (rawList: (string * sym * m_type list * m_type) list): m_virt_bind list =
	List.map (fun (x, v, tau_pl, tau_r) -> (rb x, SymVD(v, (tau_pl, tau_r)), Lexing.dummy_pos)) rawList

let cStringTy = CPtrTy u8Ty

let anyIntCoreList intTy = [
	("neg", UnaryASMSym "xneg", [intTy], intTy);
	("add", BinaryASMSym "xadd", [intTy; intTy], intTy);
	("sub", BinaryASMSym "xsub", [intTy; intTy], intTy);
	("mul", BinaryASMSym "xmul", [intTy; intTy], intTy);
	("eq", BinaryASMSym "xeq", [intTy; intTy], boolTy);
	("neq", BinaryASMSym "xneq", [intTy; intTy], boolTy);

	("bitNeg", UnaryASMSym "bit_neg", [intTy], intTy);
	("bitAnd", BinaryASMSym "bit_and", [intTy; intTy], intTy);
	("bitOr", BinaryASMSym "bit_or", [intTy; intTy], intTy);
	("bitXor", BinaryASMSym "bit_xor", [intTy; intTy], intTy);
	("bitShiftLeft", BinaryASMSym "bit_shl", [intTy; intTy], intTy);

	("toRawOffset", UnaryASMSym "xtoPtr", [intTy], CPtrTy u8Ty);
]

let signIntCoreList intTy = [
	("div", BinaryASMSym "idiv", [intTy; intTy], intTy);
	("mod", BinaryASMSym "imod", [intTy; intTy], intTy);
	("flDiv", BinaryASMSym "ifdiv", [intTy; intTy], floatTy);
	("leq", BinaryASMSym "ileq", [intTy; intTy], boolTy);
	("lt", BinaryASMSym "ilt", [intTy; intTy], boolTy);
	("geq", BinaryASMSym "igeq", [intTy; intTy], boolTy);
	("gt", BinaryASMSym "igt", [intTy; intTy], boolTy);

	("bitShiftRight", BinaryASMSym "bit_ashr", [intTy; intTy], intTy);

	("toFloat", UnaryASMSym "itof", [intTy], floatTy);
]

let unsignIntCoreList intTy = [
	("div", BinaryASMSym "udiv", [intTy; intTy], intTy);
	("mod", BinaryASMSym "umod", [intTy; intTy], intTy);
	("leq", BinaryASMSym "uleq", [intTy; intTy], boolTy);
	("lt", BinaryASMSym "ult", [intTy; intTy], boolTy);
	("geq", BinaryASMSym "ugeq", [intTy; intTy], boolTy);
	("gt", BinaryASMSym "ugt", [intTy; intTy], boolTy);

	("bitShiftRight", BinaryASMSym "bit_lshr", [intTy; intTy], intTy);

	("toFloat", UnaryASMSym "utof", [intTy], floatTy);
]

let varTy x = VarTy(HeapKind, x)
let avarTy x = VarTy(AnyKind, x)

let builtinList =
	anyIntCoreList i8Ty @
	anyIntCoreList i16Ty @
	anyIntCoreList i32Ty @
	anyIntCoreList i64Ty @
	anyIntCoreList u8Ty @
	anyIntCoreList u16Ty @
	anyIntCoreList u32Ty @
	anyIntCoreList u64Ty @
	signIntCoreList i8Ty @
	signIntCoreList i16Ty @
	signIntCoreList i32Ty @
	signIntCoreList i64Ty @
	unsignIntCoreList u8Ty @
	unsignIntCoreList u16Ty @
	unsignIntCoreList u32Ty @
	unsignIntCoreList u64Ty @
	[
		(* float point ops *)
	("neg", UnaryASMSym "fneg", [floatTy], floatTy);
	("add", BinaryASMSym "fadd", [floatTy; floatTy], floatTy);
	("sub", BinaryASMSym "fsub", [floatTy; floatTy], floatTy);
	("mul", BinaryASMSym "fmul", [floatTy; floatTy], floatTy);
	("mod", BinaryASMSym "fmod", [floatTy; floatTy], floatTy);
	("flDiv", BinaryASMSym "fdiv", [floatTy; floatTy], floatTy);

	("eq", BinaryASMSym "feq", [floatTy; floatTy], boolTy);
	("neq", BinaryASMSym "fneq", [floatTy; floatTy], boolTy);
	("leq", BinaryASMSym "fleq", [floatTy; floatTy], boolTy);
	("lt", BinaryASMSym "flt", [floatTy; floatTy], boolTy);
	("geq", BinaryASMSym "fgeq", [floatTy; floatTy], boolTy);
	("gt", BinaryASMSym "fgt", [floatTy; floatTy], boolTy);

		(* 
			int down-casting ops
			- unsigned/int downcast into anything the same way
		*)
	("toU8", UnaryASMSym "xtox8_d", [u16Ty], u8Ty);
	("toU8", UnaryASMSym "xtox8_d", [i16Ty], u8Ty);
	("toU8", UnaryASMSym "xtox8_d", [u32Ty], u8Ty);
	("toU8", UnaryASMSym "xtox8_d", [i32Ty], u8Ty);
	("toU8", UnaryASMSym "xtox8_d", [u64Ty], u8Ty);
	("toU8", UnaryASMSym "xtox8_d", [i64Ty], u8Ty);

	("toI8", UnaryASMSym "xtox8_d", [u16Ty], i8Ty);
	("toI8", UnaryASMSym "xtox8_d", [i16Ty], i8Ty);
	("toI8", UnaryASMSym "xtox8_d", [u32Ty], i8Ty);
	("toI8", UnaryASMSym "xtox8_d", [i32Ty], i8Ty);
	("toI8", UnaryASMSym "xtox8_d", [u64Ty], i8Ty);
	("toI8", UnaryASMSym "xtox8_d", [i64Ty], i8Ty);

	("toU16", UnaryASMSym "xtox16_d", [u32Ty], u16Ty);
	("toU16", UnaryASMSym "xtox16_d", [i32Ty], u16Ty);
	("toU16", UnaryASMSym "xtox16_d", [u64Ty], u16Ty);
	("toU16", UnaryASMSym "xtox16_d", [i64Ty], u16Ty);

	("toI16", UnaryASMSym "xtox16_d", [u32Ty], i16Ty);
	("toI16", UnaryASMSym "xtox16_d", [i32Ty], i16Ty);
	("toI16", UnaryASMSym "xtox16_d", [u64Ty], i16Ty);
	("toI16", UnaryASMSym "xtox16_d", [i64Ty], i16Ty);

	("toU32", UnaryASMSym "xtox32_d", [u64Ty], u32Ty);
	("toU32", UnaryASMSym "xtox32_d", [i64Ty], u32Ty);

	("toInt", UnaryASMSym "xtox32_d", [u64Ty], i32Ty);
	("toInt", UnaryASMSym "xtox32_d", [i64Ty], i32Ty);

		(*
			int up-casting ops
			- unsigned ints can upcast to either unsigned OR signed
			- signed ints can only upcast to signed
		*)
	("toU64", UnaryASMSym "utox64_u", [u8Ty], u64Ty);
	("toU64", UnaryASMSym "utox64_u", [u16Ty], u64Ty);
	("toU64", UnaryASMSym "utox64_u", [u32Ty], u64Ty);
	("toI64", UnaryASMSym "utox64_u", [u8Ty], i64Ty);
	("toI64", UnaryASMSym "utox64_u", [u16Ty], i64Ty);
	("toI64", UnaryASMSym "utox64_u", [u32Ty], i64Ty);

	("toU32", UnaryASMSym "utox32_u", [u8Ty], u32Ty);
	("toU32", UnaryASMSym "utox32_u", [u16Ty], u32Ty);
	("toInt", UnaryASMSym "utox32_u", [u8Ty], i32Ty);
	("toInt", UnaryASMSym "utox32_u", [u16Ty], i32Ty);

	("toU16", UnaryASMSym "utox16_u", [u8Ty], u16Ty);
	("toI16", UnaryASMSym "utox16_u", [u8Ty], i16Ty);

	("toI64", UnaryASMSym "itoi64_u", [i8Ty], i64Ty);
	("toI64", UnaryASMSym "itoi64_u", [i16Ty], i64Ty);
	("toI64", UnaryASMSym "itoi64_u", [i32Ty], i64Ty);

	("toInt", UnaryASMSym "itoi32_u", [i8Ty], i32Ty);
	("toInt", UnaryASMSym "itoi32_u", [i16Ty], i32Ty);

	("toI16", UnaryASMSym "itoi16_u", [i8Ty], i16Ty);

		(*
			int (same size) signed-unsigned conversion
		*)
	("toI8", UnaryASMSym "nop", [u8Ty], i8Ty);
	("toI16", UnaryASMSym "nop", [u16Ty], i16Ty);
	("toInt", UnaryASMSym "nop", [u32Ty], i32Ty);
	("toI64", UnaryASMSym "nop", [u64Ty], i64Ty);

	("toU8", UnaryASMSym "nop", [i8Ty], u8Ty);
	("toU16", UnaryASMSym "nop", [i16Ty], u16Ty);
	("toU32", UnaryASMSym "nop", [i32Ty], u32Ty);
	("toU64", UnaryASMSym "nop", [i64Ty], u64Ty);

		(* float casting ops *)
	("toInt", UnaryASMSym "ftoi", [floatTy], intTy);
	("toInt", UnaryASMSym "f64toi", [f64Ty], intTy);
	("toU32", UnaryASMSym "ftoi", [floatTy], u32Ty);
	("toU32", UnaryASMSym "f64toi", [f64Ty], u32Ty);

		(* boolean ops *)
	("not", UnaryASMSym "bnot", [boolTy], boolTy);
	("and", BinaryASMSym "band", [boolTy; boolTy], boolTy);
	("or", BinaryASMSym "bor", [boolTy; boolTy], boolTy);
	("eq", BinaryASMSym "beq", [boolTy; boolTy], boolTy);
	("neq", BinaryASMSym "bxor", [boolTy; boolTy], boolTy);

		(* reserved ops *)
	("update", ExternalSym, [BotTy], unitTy);

		(* string ops *)
	("lookup", ExternalSym, [stringTy; intTy], u8Ty);
	("add", ExternalSym, [stringTy; stringTy], stringTy);
	("toString", ExternalSym, [boolTy], stringTy);
	("toString", ExternalSym, [intTy], stringTy);
	("toString", ExternalSym, [u32Ty], stringTy);
	("toString", ExternalSym, [floatTy], stringTy);
	("toString", ExternalSym, [ArrayTy(1, u8Ty)], stringTy);
	("measure", ExternalSym, [stringTy], intTy);
	("eq", ExternalSym, [stringTy; stringTy], boolTy);

		(* math ops *)
	("floor", ExternalSym, [floatTy], intTy);
	("ceil", ExternalSym, [floatTy], intTy);
	("round", ExternalSym, [floatTy], intTy);

	("expo", ExternalSym, [floatTy; floatTy], floatTy);
	("sqrt", ExternalSym, [floatTy], floatTy);
	("ln", ExternalSym, [floatTy], floatTy);
	("abs", ExternalSym, [intTy], intTy);
	("abs", ExternalSym, [floatTy], floatTy);
	
	("sin", ExternalSym, [floatTy], floatTy);
	("cos", ExternalSym, [floatTy], floatTy);
	("toRadians", ExternalSym, [intTy], floatTy);

	("cLoad", InternalSym "cLoad", [stringTy], stringTy);

		(* misc *)
	("eq", BinaryASMSym "ptr_eq", [oidTy; oidTy], boolTy);
	("neq", BinaryASMSym "ptr_neq", [oidTy; oidTy], boolTy);
	("panic", ExternalSym, [stringTy], BotTy);

		(* polymorphic functions *)
	("insert", ExternalSym, [ArrayTy(1, avarTy "A"); avarTy "A"], unitTy);
	("remove", ExternalSym, [ArrayTy(1, avarTy "A"); intTy], unitTy);
	("flush", ExternalSym, [ArrayTy(1, avarTy "A")], unitTy);
	("clear", ExternalSym, [ArrayTy(1, avarTy "A")], unitTy);

		(* byte buffer functions *)
	("addFloat", ExternalSym, [ArrayTy(1, u8Ty); floatTy], unitTy);
	("addU32", ExternalSym, [ArrayTy(1, u8Ty); u32Ty], unitTy);
	("addInt", ExternalSym, [ArrayTy(1, u8Ty); intTy], unitTy);

		(* FFI functions *)
	("cString", ExternalSym, [stringTy], cStringTy);
	("toString", ExternalSym, [cStringTy], stringTy);

		(* FFI polymorphic functions *)
	("cBox", InternalSym "cBox", [avarTy "A"], CPtrTy (avarTy "A"));
	("cRead", InternalSym "cRead", [CPtrTy (avarTy "A")], avarTy "A");
	("cAlloc", ExternalSym, [TValTy (avarTy "A"); intTy], CPtrTy (avarTy "A"));
	("lookup", InternalSym "cLookup", [CPtrTy (avarTy "A"); intTy], avarTy "A");

	("coerce", InternalSym "coerce", [TValTy (avarTy "A"); CPtrTy (avarTy "B")], CPtrTy (avarTy "A"));
	("toCPtr", ExternalSym, [ArrayTy(1, avarTy "A")], CPtrTy (avarTy "A"));
	("toRawPtr", ExternalSym, [ArrayTy(1, avarTy "A")], CPtrTy u8Ty);

		(* amorphous pointer functions *)
	("fromAnonPtr", InternalSym "coerce", [TValTy (avarTy "A"); XPtrTy], avarTy "A");
	("toAnonPtr", UnaryASMSym "nop", [avarTy "A"], XPtrTy);

		(* gc debugger commands *)
	("gc_bad", ExternalSym, [avarTy "A"], boolTy)
]

let prngTy = primTy "PRNG"
let fcrTy = primTy "FileReader"
let fcwTy = primTy "FileWriter"

let osList = [
	("print", ExternalSym, [stringTy], unitTy);
	("print", ExternalSym, [cStringTy], unitTy);
	
	("randomInt", ExternalSym, [intTy], intTy);
	("randomFloat", ExternalSym, [], floatTy);

	("newPRNG", ExternalSym, [intTy], prngTy);
	("randomInt", ExternalSym, [prngTy; intTy], intTy);
	("randomFloat", ExternalSym, [prngTy], floatTy);
	
	("time", ExternalSym, [], u64Ty);
	("timeNS", ExternalSym, [], u64Ty);

		(* path operations *)
	("fileExists", ExternalSym, [stringTy], boolTy);
	("fileDelete", ExternalSym, [stringTy], boolTy);
	("fileRename", ExternalSym, [stringTy; stringTy], boolTy);

		(* file reader *)
	("newFileReader", ExternalSym, [stringTy], NullableTy fcrTy);
	("close", ExternalSym, [fcrTy], unitTy);
	("read", ExternalSym, [fcrTy; TValTy (varTy "A"); intTy], ArrayTy(1, varTy "A"));
	("readByte", ExternalSym, [fcrTy], u8Ty);
	("readInt", ExternalSym, [fcrTy], intTy);
		(* - positioning commands *)
	("seek", ExternalSym, [fcrTy; intTy], boolTy);
	("eof", ExternalSym, [fcrTy], boolTy);
	(*("read", ExternalSym, [fcrTy; ArrayTy(1, varTy "A"); intTy], intTy);*)

		(* file writer*)
	("newFileWriter", ExternalSym, [stringTy; boolTy], NullableTy fcwTy);
	("close", ExternalSym, [fcwTy], unitTy);
	("write", ExternalSym, [fcwTy; ArrayTy(1, varTy "A")], unitTy);
	("writeByte", ExternalSym, [fcwTy; u8Ty], u8Ty);
	("writeInt", ExternalSym, [fcwTy; intTy], unitTy);
	("writeString", ExternalSym, [fcwTy; stringTy], unitTy);
]

	(*
		builtin tree map
	*)

let builtinTreeMap (): (m_virt_bind list) tree_map =
	let m1 = single_tree ["builtin"] (toVirtList builtinList) in
	let m2 = add_tree m1 ["Sys"; "Os"] (toVirtList osList) in
	m2

let extractSymbols (symList: (raw_bind, qual_name) virt_bind list): raw_bind list =
	List.concat (List.map (fun (f, vd, _) -> match vd with
		TDefVD (EnumTD cl) -> f :: (List.map (fun (c, _, _) -> RawBind c) cl)
		| TDefVD (TupUnionTD cl) -> f :: (List.map (fun (c, _, _, _) -> RawBind c) cl)
		| TDefVD (StrUnionTD cl) -> f :: (List.map (fun (c, _, _, _) -> RawBind c) cl)
		| _ -> [f]
	) symList)