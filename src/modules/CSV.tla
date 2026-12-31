---- MODULE CSV ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else. All of it is in src/files.rs.
EXTENDS Integers, TLC

CSVWrite(template, val, file) == TRUE
CSVRecords(file) == CHOOSE n : n \in Nat
CSVRead(columns, delimiter, file) == TRUE
CSVWriteRecord(record, delim, headers, file) == TRUE
-----------------------------------------------------------------------------
CSVWriteCode(template, val, file) == CSVWrite(template, val, file)
CSVRecordsCode(file) == CSVRecords(file)
CSVReadCode(columns, delimiter, file) == CSVRead(columns, delimiter, file)
CSVWriteRecordCode(record, delim, headers, file) == CSVWriteRecord(record, delim, headers, file)
====
