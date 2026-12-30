% The numbers from 1 to 44 can be put into four groups so that none has two numbers and also their sum
% (which may be twice the same number). For 1 to 45 that is impossible: the Schur number S(4) is 44.
#const n = 45.
#const groups = 4.

1 { in(X, 1..groups) } 1 :- X = 1..n.
:- in(X, G), in(Y, G), X <= Y, in(X+Y, G).
