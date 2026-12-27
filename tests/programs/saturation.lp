% Values of x for which some line holds whatever y is. If one does, then `won` gives all of y's values, so that only a
% choice of y for which no line holds could be a smaller set.
x(1..3). y(1..3).
xs(X,0) ; xs(X,1) :- x(X).
ys(Y,0) ; ys(Y,1) :- y(Y).
ys(Y,0) :- won, y(Y).
ys(Y,1) :- won, y(Y).
won :- xs(1,1), ys(1,0), ys(2,1).
won :- xs(1,1), ys(1,1).
won :- xs(2,0), ys(2,0), ys(3,1).
won :- xs(3,1), ys(3,0), ys(1,0).
won :- xs(3,0), ys(2,0).
:- not won.
