
IFLAGS = -I./sys

runtime.o: FORCE
	x86_64-w64-mingw32-gcc -c runtime.c $(IFLAGS) -pthread

web: FORCE
	$(WASI_SDK_PATH)/bin/clang --target=wasm32-unknown-wasip1 -c runtime.c $(IFLAGS) -o web_runtime.o

FORCE: ;