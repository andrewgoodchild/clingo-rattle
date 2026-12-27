% Furniture is moved out of a room. One can take a thing only when nothing stands on it any more, and one a step.
% Conditions in bodies say "all of these": all that stood on a thing are out, and at the end, everything is.
#const steps = 5.

thing(table; lamp; books; shelf; rug).
on(lamp, table).
on(books, shelf).
on(table, rug).
on(shelf, rug).

step(1..steps).
{ take(X, T) : thing(X) } 1 :- step(T).

out(X, T) :- out(X, T-1), step(T).
out(X, T) :- take(X, T); out(Y, T-1) : on(Y, X).

:- take(X, T), out(X, T-1).
:- take(X, T), not out(X, T).
finished :- out(X, steps) : thing(X).
:- not finished.

#show take/2.
