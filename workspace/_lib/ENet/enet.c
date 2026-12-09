#define ENET_IMPLEMENTATION
#include <stdio.h>
#include <string.h>
#include "enet.h"

typedef struct gc_type gc_type_t;

extern void* gc_alloc(int32_t size, gc_type_t* type);

	/*
		address commands
	*/

ENetAddress* zero_enet_address(uint16_t port) {
	ENetAddress* mem = (ENetAddress *) gc_alloc(sizeof(ENetAddress), NULL);
	memset(&mem->host, 0, sizeof(mem->host));
	mem->port = port;
	mem->sin6_scope_id = 0;
	return mem;
}

ENetAddress* new_enet_address(char *name, uint16_t port) {
	ENetAddress* mem = (ENetAddress *) gc_alloc(sizeof(ENetAddress), NULL);
	int res = enet_address_set_host_new(mem, name);
	mem->port = port;
	mem->sin6_scope_id = 0;
	return mem;
}

	/*
		event reader commands
	*/

ENetEvent* empty_enet_event() {
	ENetEvent* mem = (ENetEvent *) gc_alloc(sizeof(ENetEvent), NULL);
	mem->type = 0;
	mem->peer = NULL;
	mem->channelID = 0;
	mem->data = 0;
	mem->packet = NULL;
}

int32_t enet_event_type(ENetEvent* event) {
	return event->type;
}

ENetPeer* enet_event_peer(ENetEvent* event) {
	return event->peer;
}

ENetPacket* enet_event_packet(ENetEvent* event) {
	return event->packet;
}

	/*
		null arg wrappers
		(sedna does not like null arguments in the first parameter, although it can be worked around)
	*/

ENetHost * enet_host_create_null(size_t peerCount, size_t channelLimit, enet_uint32 incomingBandwidth, enet_uint32 outgoingBandwidth) {
	return enet_host_create(0, peerCount, channelLimit, incomingBandwidth, outgoingBandwidth);
}