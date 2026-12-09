#version 330
precision highp float;

layout (location = 0) in vec3 aPos;

out vec3 xPos;

void main()
{
	xPos = aPos;
	gl_Position = vec4(aPos, 1.0);
}