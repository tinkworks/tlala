---- MODULE CBOR ----
\* What tlala has code for in this one of the CommunityModules, with the same text as there.
LOCAL INSTANCE TLC
ToCBOR(value) ==
  Assert(FALSE, "ToCBOR needs CommunityModules.jar on TLC's classpath.")

FromCBOR(bytes) ==
  Assert(FALSE, "FromCBOR needs CommunityModules.jar on TLC's classpath.")

CBORSerialize(absoluteFilename, value) ==
  Assert(FALSE, "CBORSerialize needs CommunityModules.jar on TLC's classpath.")

CBORDeserialize(absoluteFilename) ==
  Assert(FALSE, "CBORDeserialize needs CommunityModules.jar on TLC's classpath.")
====
