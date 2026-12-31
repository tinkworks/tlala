---- MODULE CSV ----
\* What tlala has code for in this one of the CommunityModules, with the same text as there.
LOCAL INSTANCE Integers
CSVWrite(template, val, file) ==
   TRUE

CSVWriteRecord(record, delim, headers, file) ==
   TRUE

CSVRead(columns, delimiter, file) ==
   TRUE

CSVRecords(file) ==
   CHOOSE n : n \in Nat
====
