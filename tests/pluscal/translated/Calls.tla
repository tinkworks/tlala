---- MODULE Calls ----
\* Procedures of an algorithm without processes: one that calls itself, one that ends with a call, and variables that
\* two of them share the name of.
EXTENDS Naturals, Sequences

CONSTANTS Most, defaultInitValue

(* --algorithm Calls
variables n \in 0..Most, product = 1, depth = 0, seen = <<>>;

macro note(what) begin
  seen := Append(seen, what);
end macro;

procedure factorial(i = 0)
  variables left = i, unset;
begin
Enter:
  depth := depth + 1;
  if left > 1 then
Deeper:
    call factorial(left - 1);
Multiply:
    product := product * left;
    unset := product;
  end if;
Leave:
  depth := depth - 1;
  note(left);
  return;
end procedure;

procedure countdown(i = 0, step = 1)
begin
Down:
  if i >= step then
    call countdown(i - step, step);
    return;
  end if;
Last:
  call finish(i + 10);
  return;
end procedure;

procedure finish(value = 0)
  variable left = value + 1;
begin
Note:
  note(left);
Leave:
  return;
end procedure;

begin
Start:
  either
    call factorial(n);
  or
    call countdown(n, 2);
    goto Again;
  end either;
Between:
  skip;
Again:
  if Len(seen) < 4 then
    call finish(depth);
    goto Again;
  end if;
End:
  call finish(product);
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "a2102c11" /\ chksum(tla) = "f010ad9c")
\* Label Leave of procedure factorial at line 28 col 3 changed to Leave_
\* Procedure variable left of procedure factorial at line 16 col 13 changed to left_
\* Parameter i of procedure factorial at line 15 col 21 changed to i_
CONSTANT defaultInitValue
VARIABLES n, product, depth, seen, pc, stack, i_, left_, unset, i, step, 
          value, left

vars == << n, product, depth, seen, pc, stack, i_, left_, unset, i, step, 
           value, left >>

Init == (* Global variables *)
        /\ n \in 0..Most
        /\ product = 1
        /\ depth = 0
        /\ seen = <<>>
        (* Procedure factorial *)
        /\ i_ = 0
        /\ left_ = i_
        /\ unset = defaultInitValue
        (* Procedure countdown *)
        /\ i = 0
        /\ step = 1
        (* Procedure finish *)
        /\ value = 0
        /\ left = value + 1
        /\ stack = << >>
        /\ pc = "Start"

Enter == /\ pc = "Enter"
         /\ depth' = depth + 1
         /\ IF left_ > 1
               THEN /\ pc' = "Deeper"
               ELSE /\ pc' = "Leave_"
         /\ UNCHANGED << n, product, seen, stack, i_, left_, unset, i, step, 
                         value, left >>

Deeper == /\ pc = "Deeper"
          /\ /\ i_' = left_ - 1
             /\ stack' = << [ procedure |->  "factorial",
                              pc        |->  "Multiply",
                              left_     |->  left_,
                              unset     |->  unset,
                              i_        |->  i_ ] >>
                          \o stack
          /\ left_' = i_'
          /\ unset' = defaultInitValue
          /\ pc' = "Enter"
          /\ UNCHANGED << n, product, depth, seen, i, step, value, left >>

Multiply == /\ pc = "Multiply"
            /\ product' = product * left_
            /\ unset' = product'
            /\ pc' = "Leave_"
            /\ UNCHANGED << n, depth, seen, stack, i_, left_, i, step, value, 
                            left >>

Leave_ == /\ pc = "Leave_"
          /\ depth' = depth - 1
          /\ seen' = Append(seen, left_)
          /\ pc' = Head(stack).pc
          /\ left_' = Head(stack).left_
          /\ unset' = Head(stack).unset
          /\ i_' = Head(stack).i_
          /\ stack' = Tail(stack)
          /\ UNCHANGED << n, product, i, step, value, left >>

factorial == Enter \/ Deeper \/ Multiply \/ Leave_

Down == /\ pc = "Down"
        /\ IF i >= step
              THEN /\ /\ i' = i - step
                      /\ step' = step
                   /\ pc' = "Down"
              ELSE /\ pc' = "Last"
                   /\ UNCHANGED << i, step >>
        /\ UNCHANGED << n, product, depth, seen, stack, i_, left_, unset, 
                        value, left >>

Last == /\ pc = "Last"
        /\ /\ stack' = << [ procedure |->  "finish",
                            pc        |->  Head(stack).pc,
                            left      |->  left,
                            value     |->  value ] >>
                        \o Tail(stack)
           /\ value' = i + 10
        /\ left' = value' + 1
        /\ pc' = "Note"
        /\ UNCHANGED << n, product, depth, seen, i_, left_, unset, i, step >>

countdown == Down \/ Last

Note == /\ pc = "Note"
        /\ seen' = Append(seen, left)
        /\ pc' = "Leave"
        /\ UNCHANGED << n, product, depth, stack, i_, left_, unset, i, step, 
                        value, left >>

Leave == /\ pc = "Leave"
         /\ pc' = Head(stack).pc
         /\ left' = Head(stack).left
         /\ value' = Head(stack).value
         /\ stack' = Tail(stack)
         /\ UNCHANGED << n, product, depth, seen, i_, left_, unset, i, step >>

finish == Note \/ Leave

Start == /\ pc = "Start"
         /\ \/ /\ /\ i_' = n
                  /\ stack' = << [ procedure |->  "factorial",
                                   pc        |->  "Between",
                                   left_     |->  left_,
                                   unset     |->  unset,
                                   i_        |->  i_ ] >>
                               \o stack
               /\ left_' = i_'
               /\ unset' = defaultInitValue
               /\ pc' = "Enter"
               /\ UNCHANGED <<i, step>>
            \/ /\ /\ i' = n
                  /\ stack' = << [ procedure |->  "countdown",
                                   pc        |->  "Again",
                                   i         |->  i,
                                   step      |->  step ] >>
                               \o stack
                  /\ step' = 2
               /\ pc' = "Down"
               /\ UNCHANGED <<i_, left_, unset>>
         /\ UNCHANGED << n, product, depth, seen, value, left >>

Between == /\ pc = "Between"
           /\ TRUE
           /\ pc' = "Again"
           /\ UNCHANGED << n, product, depth, seen, stack, i_, left_, unset, i, 
                           step, value, left >>

Again == /\ pc = "Again"
         /\ IF Len(seen) < 4
               THEN /\ /\ stack' = << [ procedure |->  "finish",
                                        pc        |->  "Again",
                                        left      |->  left,
                                        value     |->  value ] >>
                                    \o stack
                       /\ value' = depth
                    /\ left' = value' + 1
                    /\ pc' = "Note"
               ELSE /\ pc' = "End"
                    /\ UNCHANGED << stack, value, left >>
         /\ UNCHANGED << n, product, depth, seen, i_, left_, unset, i, step >>

End == /\ pc = "End"
       /\ /\ stack' = << [ procedure |->  "finish",
                           pc        |->  "Done",
                           left      |->  left,
                           value     |->  value ] >>
                       \o stack
          /\ value' = product
       /\ left' = value' + 1
       /\ pc' = "Note"
       /\ UNCHANGED << n, product, depth, seen, i_, left_, unset, i, step >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == factorial \/ countdown \/ finish \/ Start \/ Between \/ Again
           \/ End
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 

Fits == Len(stack) <= Most + 1
Empty == pc = "Done" => stack = <<>> /\ depth = 0
Shallow == Len(stack) < 3
NoTwenty == product < 6
====
