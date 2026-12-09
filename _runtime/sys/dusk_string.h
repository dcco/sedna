#ifndef JAS_STRING_H
#define JAS_STRING_H

	/*
		dusk_string:
		- len: number of characters in the string
		- start: a single character representing the "start" of the string
			(this field exists so that we have a predictable offset for creating string constants in LLVM)
		~ followed by remainder of character data
	*/

typedef struct dusk_string {
	int32_t len;
	char start;
} dusk_string_t;

	// required to ensure that string literal generation is aligned correctly
_Static_assert(
	sizeof(gc_obj_t) % _Alignof(dusk_string_t) == 0,
	"GC header size is incompatible with string."
);

_Static_assert(offsetof(dusk_string_t, start) == 4, "String data offset mismatch");

	/*
		basic string functions
	*/

static dusk_string_t* _newString(int32_t len) {
	dusk_string_t* s = (dusk_string_t*) gc_alloc(sizeof(dusk_string_t) + sizeof(char) * len, NULL);
	s->len = len;
	return s;
}

extern int8_t _String_builtin_lookup(void* _s, int32_t i) {
	dusk_string_t* s = (dusk_string_t*) _s;
	return (&s->start)[i];
}

extern void* _String_builtin_add(void* _s1, void* _s2) {
	dusk_string_t* s1 = (dusk_string_t*) _s1;
	dusk_string_t* s2 = (dusk_string_t*) _s2;
	int len = s1->len + s2->len;
	dusk_string_t* sx = _newString(len);
	char* data = &sx->start;
	memcpy(data, &s1->start, sizeof(char) * s1->len);
	memcpy(data + s1->len, &s2->start, sizeof(char) * s2->len);
	data[len] = 0;
	return sx;
}

extern int32_t _String_builtin_measure(void* s) {
	return ((dusk_string_t*) s)->len;
}

extern int8_t _String_builtin_eq(void* _s1, void* _s2) {
	dusk_string_t* s1 = (dusk_string_t*) _s1;
	dusk_string_t* s2 = (dusk_string_t*) _s2;
	return strcmp(&s1->start, &s2->start) == 0;
}

	/*
		string conversion functions
	*/

extern void* _Bool_builtin_toString(int8_t b) {
	dusk_string_t* s;
	if (b) {
		s = _newString(4);
		snprintf(&s->start, 5, "TRUE");
	} else {
		s = _newString(5);
		snprintf(&s->start, 6, "FALSE");
	}
	return (void*) s;
}

extern void* _Int_builtin_toString(int32_t i) {
	int length = snprintf(NULL, 0, "%d", i);
	dusk_string_t* s = _newString(length);
	snprintf(&s->start, length + 1, "%d", i);
	return (void*) s;
}

extern void* _U32_builtin_toString(uint32_t i) {
	int length = snprintf(NULL, 0, "%u", i);
	dusk_string_t* s = _newString(length);
	snprintf(&s->start, length + 1, "%u", i);
	return (void*) s;
}

extern void* _Float_builtin_toString(float f) {
	int length = snprintf(NULL, 0, "%f", f);
	dusk_string_t* s = _newString(length);
	snprintf(&s->start, length + 1, "%f", f);
	return (void*) s;
}

extern void* _a1_builtin_toString(void* _a) {
	gc_array_t* a = (gc_array_t*) _a;
	dusk_string_t* dst = _newString(a->size + 1);
	memcpy(&dst->start, a->data, a->size);
	(&dst->start)[a->size] = 0;
	return (void*) dst;
}

extern char* _String_builtin_cString(void* s) {
	return &((dusk_string_t*) s)->start;
}

extern void* _ptr_builtin_toString(uint8_t* src) {
	int32_t length = strlen((char*) src);
	dusk_string_t* dst = _newString(length);
	memcpy(&dst->start, src, length + 1);
	return (void*) dst;
}

#endif