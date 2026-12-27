e(1..4,1..4). { r(X,Y) : e(X,Y), X < Y, X+Y < 6 }.
t(X,Y) :- r(X,Y). t(X,Z) :- t(X,Y), r(Y,Z). odd(X) :- num(X), not even(X). even(0). num(0..9). even(X+1) :- odd(X), num(X+1). :- t(1,4), not t(1,3).
a :- not b. b :- not a. c :- a, d. d :- c. d :- not not a. s :- s. { x ; y : a ; z(1..2) : b }.
