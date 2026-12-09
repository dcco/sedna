#version 330
precision mediump float;

in vec2 xTex;

uniform sampler2D gSampler;

out vec4 finalColor;

void main()
{
	finalColor = texture(gSampler, xTex);
}