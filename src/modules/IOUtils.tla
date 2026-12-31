---- MODULE IOUtils ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else. After the line, what only has its own name is in
\* src/files.rs, but for the variables of the environment and the number that a string is, which are in src/modules.rs.
EXTENDS Integers, TLC

IOSerialize(val, absoluteFilename, compress) == TRUE
IODeserialize(absoluteFilename, compressed) == CHOOSE val : TRUE
Serialize(value, dest, options) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
Deserialize(src, options) == CHOOSE val : TRUE
IOExec(command) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
IOEnvExec(env, command) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
IOExecTemplate(commandTemplate, parameters) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
IOEnvExecTemplate(env, commandTemplate, parameters) == CHOOSE r \in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE
IOEnv == CHOOSE r \in [STRING -> STRING] : TRUE
atoi(str) == CHOOSE i \in Int : ToString(i) = str
-----------------------------------------------------------------------------
\* The bytes are how TLC's Java classes lay out a value, with the numbers that its strings had in that run.
IOSerializeCode(val, absoluteFilename, compress) == Assert(FALSE, "IOSerialize writes a form of values that is TLC's own: that can't be checked. JsonSerialize and CBORSerialize write others")
IODeserializeCode(absoluteFilename, compressed) == Assert(FALSE, "IODeserialize reads a form of values that is TLC's own: that can't be checked. JsonDeserialize and CBORDeserialize read others")
SerializeCode(value, dest, options) == Serialize(value, dest, options)
DeserializeCode(src, options) == Deserialize(src, options)
IOExecCode(command) == IOExec(command)
IOEnvExecCode(env, command) == IOEnvExec(env, command)
IOExecTemplateCode(commandTemplate, parameters) == IOExecTemplate(commandTemplate, parameters)
IOEnvExecTemplateCode(env, commandTemplate, parameters) == IOEnvExecTemplate(env, commandTemplate, parameters)
IOEnvCode == IOEnv
atoiCode(str) == atoi(str)
====
