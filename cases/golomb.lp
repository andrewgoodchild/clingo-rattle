% A Golomb ruler: marks on a ruler so that no two pairs of them are the same distance apart.
% The shortest one with six marks has length 17.
#const marks = 6.
#const most = 20.

mark(0).
{ mark(P) : P = 1..most } = marks - 1.
:- mark(A), mark(B), A < B, D = 1..most, mark(A+D), mark(B+D).

last(P) :- mark(P), not mark(Q) : Q = P+1..most.
#minimize { P : last(P) }.
#show mark/1.
