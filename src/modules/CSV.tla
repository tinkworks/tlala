---- MODULE CSV ----
\* As in Graphs.tla: what TLC has code of its own for, and after the line what tlala has. What reads or writes a file or runs
\* a program isn't done, and that is an error: the definition alone would say that it was.
EXTENDS Integers, TLC

CSVWrite(template, val, file) == TRUE
CSVRecords(file) == CHOOSE n : n \in Nat
CSVRead(columns, delimiter, file) == TRUE
CSVWriteRecord(record, delim, headers, file) == TRUE
-----------------------------------------------------------------------------
CSVWriteCode(template, val, file) == Assert(FALSE, "CSVWrite reads or writes a file: that can't be checked yet")
CSVRecordsCode(file) == Assert(FALSE, "CSVRecords reads or writes a file: that can't be checked yet")
CSVReadCode(columns, delimiter, file) == Assert(FALSE, "CSVRead reads or writes a file: that can't be checked yet")
CSVWriteRecordCode(record, delim, headers, file) == Assert(FALSE, "CSVWriteRecord reads or writes a file: that can't be checked yet")
====
