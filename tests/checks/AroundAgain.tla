---- MODULE AroundAgain ----
\* A nested module names an instance as one around it is named: the one around counts first, and the nested module's gives
\* the names that it lacks. Those are all that others have of it from there.
VARIABLE x
---- MODULE One ----
Foo == "one"
Only == "only one"
====
---- MODULE Two ----
CONSTANT c
Foo == <<"two", c>>
Bar == <<"bar of two", c>>
====
---- MODULE Three ----
Foo == "three"
Bar == "bar of three"
Baz == "baz"
====
\* The one that comes after the nested module isn't around it.
---- MODULE Before ----
I == INSTANCE Three
Got == <<I!Foo, I!Bar>>
====
I == INSTANCE One
---- MODULE Mid ----
CONSTANT d
I == INSTANCE Two WITH c <- d
Got == <<I!Foo, I!Bar, I!Only>>
====
---- MODULE Holder ----
I == INSTANCE Two WITH c <- 3
---- MODULE Deep ----
LOCAL I == INSTANCE Three
Seen == <<I!Foo, I!Bar, I!Only, I!Baz>>
====
D == INSTANCE Deep
====
---- MODULE Extending ----
EXTENDS Mid
More == <<I!Foo, I!Bar>>
====
B == INSTANCE Before
H == INSTANCE Holder
J(k) == INSTANCE Mid WITH d <- k
E == INSTANCE Extending WITH d <- x
Init == x = 1
Next == UNCHANGED x
Kept == J(x)!Got = <<"one", <<"bar of two", 1>>, "only one">>
Outside == J(2)!I!Bar = <<"bar of two", 2>>
Deeper == H!D!Seen = <<"one", <<"bar of two", 3>>, "only one", "baz">>
Extended == E!More = <<"one", <<"bar of two", x>>>>
After == <<B!Got, B!I!Foo, I!Foo>> = <<<<"three", "bar of three">>, "three", "one">>
====
