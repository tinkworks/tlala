---- MODULE IOUtils ----
\* As in Graphs.tla: what TLC has code of its own for, and after the line what tlala has. What reads or writes a file or runs
\* a program isn't done, and that is an error: the definition alone would say that it was.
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
IOSerializeCode(val, absoluteFilename, compress) == Assert(FALSE, "IOSerialize reads or writes a file: that can't be checked yet")
IODeserializeCode(absoluteFilename, compressed) == Assert(FALSE, "IODeserialize reads or writes a file: that can't be checked yet")
SerializeCode(value, dest, options) == Assert(FALSE, "Serialize reads or writes a file: that can't be checked yet")
DeserializeCode(src, options) == Assert(FALSE, "Deserialize reads or writes a file: that can't be checked yet")
IOExecCode(command) == Assert(FALSE, "IOExec runs a program: that can't be checked yet")
IOEnvExecCode(env, command) == Assert(FALSE, "IOEnvExec runs a program: that can't be checked yet")
IOExecTemplateCode(commandTemplate, parameters) == Assert(FALSE, "IOExecTemplate runs a program: that can't be checked yet")
IOEnvExecTemplateCode(env, commandTemplate, parameters) == Assert(FALSE, "IOEnvExecTemplate runs a program: that can't be checked yet")
\* These two are in src/modules.rs: the variables of the environment, and the number that a string is.
IOEnvCode == IOEnv
atoiCode(str) == atoi(str)
====
