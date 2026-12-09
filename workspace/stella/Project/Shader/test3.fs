#version 330
precision mediump float;
precision mediump sampler2DArray;

in vec2 vTex;
in float vTexId;
in vec4 vColor;

uniform sampler2DArray uSampler;

out vec4 gColor;

void main(void) {
	vec4 texColor = texture(uSampler, vec3(vTex, vTexId));
	texColor.a = texColor.a * vColor.a;
	float alpha = texColor.a;
	if (alpha == 0.0) discard;

	vec3 mColor = texColor.rgb * vColor.rgb;
	gColor = vec4(mColor, texColor.a);
}