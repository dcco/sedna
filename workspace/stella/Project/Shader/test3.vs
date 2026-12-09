#version 330
precision highp float;

layout (location = 0) in vec3 aPos;
layout (location = 1) in vec2 aTex;
layout (location = 2) in vec3 iPos;
layout (location = 3) in uint iColor;
layout (location = 4) in float iTexId;
layout (location = 5) in vec2 iUVPos;
layout (location = 6) in vec2 iUVSize;

uniform mat4 uPMat;
uniform mat4 uMVMat;

out vec2 vTex;
out float vTexId;
out vec4 vColor;

vec4 unpackRGB(uint c)
{
	float r = float((c >> 24) & 0xFFu) / 255.0;
	float g = float((c >> 16) & 0xFFu) / 255.0;
	float b = float((c >> 8) & 0xFFu) / 255.0;
	float a = float(c & 0xFFu) / 255.0;
	return vec4(r, g, b, a);
}

void main(void) {
	// set the vertex position
	vec4 objPos4 = vec4(aPos + iPos, 1.0);
	vec4 vPos4 = uMVMat * objPos4;
	gl_Position = uPMat * vPos4;

	// pass in the texture coordinate
	vTex = (aTex * iUVSize) + iUVPos;
	vTexId = iTexId;
	vColor = unpackRGB(iColor);
}