
# makefile commands

runtime: _runtime/runtime.o

web_runtime: _runtime/web_runtime.o

build: _build/install/default/bin/sedna

test: FORCE
	dune runtest

run: main.exe

run2: main_w.exe

help: _build/install/default/bin/sedna
	_build/install/default/bin/sedna -help

# build targets

main.exe: FORCE
	dune exec -- sedna "workspace/$(dir)" -l "workspace/_lib" -w -r _runtime

main_w.exe: FORCE
	dune exec -- sedna "../_wk/$(dir)" -l "workspace/_lib" -w -r _runtime -o main_w.exe

web: FORCE
	dune exec -- sedna "../_wk/$(dir)" -l "workspace/_lib" -t wasm32-unknown-wasip1 -o web/main.wasm -r _runtime

_build/install/default/bin/sedna: FORCE
	dune build

_runtime/runtime.o: FORCE
	cd _runtime; make

_runtime/web_runtime.o: FORCE
	cd _runtime; make web

FORCE: ;