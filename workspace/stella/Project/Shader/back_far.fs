#version 330
precision mediump float;

layout (location = 0) out vec4 finalColor;

in vec3 xPos;

void main()
{
	if (xPos.y < 0.0) {
		finalColor = vec4(0.05, 0.06, 0.13, 1.0);
		return;
	}
	float falloffR = 1.0 - (xPos.y + 1.0) / 2.6;
	float falloffG = 1.0 - (xPos.y + 1.0) / 3.0;
	finalColor = vec4(0.08 * falloffR, 0.10 * falloffG, 0.16, 1.0);
}