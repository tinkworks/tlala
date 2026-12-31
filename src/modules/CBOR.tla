---- MODULE CBOR ----
\* As in Json.tla: what TLC has code of its own for, whose text only says that it does. All of it is in src/cbor.rs.
EXTENDS TLC

ToCBOR(value) == Assert(FALSE, "ToCBOR needs CommunityModules.jar on TLC's classpath.")
FromCBOR(bytes) == Assert(FALSE, "FromCBOR needs CommunityModules.jar on TLC's classpath.")
CBORSerialize(absoluteFilename, value) == Assert(FALSE, "CBORSerialize needs CommunityModules.jar on TLC's classpath.")
CBORDeserialize(absoluteFilename) == Assert(FALSE, "CBORDeserialize needs CommunityModules.jar on TLC's classpath.")
-----------------------------------------------------------------------------
ToCBORCode(value) == ToCBOR(value)
FromCBORCode(bytes) == FromCBOR(bytes)
CBORSerializeCode(absoluteFilename, value) == CBORSerialize(absoluteFilename, value)
CBORDeserializeCode(absoluteFilename) == CBORDeserialize(absoluteFilename)
====
