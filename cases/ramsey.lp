% Among any nine people there are three who all know each other, or four of whom no two do.
% That is R(3,4) <= 9. The program looks for nine people for whom it fails, so the theorem is that it has no answer.
#const n = 9.

person(1..n).
{ know(X, Y) } :- person(X), person(Y), X < Y.

:- know(X, Y), know(Y, Z), know(X, Z).
:- person(W), person(X), person(Y), person(Z), W < X, X < Y, Y < Z,
   not know(W, X), not know(W, Y), not know(W, Z), not know(X, Y), not know(X, Z), not know(Y, Z).
