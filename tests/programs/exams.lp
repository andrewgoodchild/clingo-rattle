% Exams in few days: each student has at most one a day, and no day has too many.
takes(ada, (algebra; logic; biology)).
takes(ben, (algebra; history)).
takes(eva, (logic; history; art)).
exam(E) :- takes(_, E).

{ on(E, D) : D = 1..3 } = 1 :- exam(E).
#count{ E : on(E, D) : exam(E) } < 3 :- D = 1..3.

not on(F, D) :- on(E, D), takes(S, E), takes(S, F), E != F.
% Nothing is on the day in the middle, or art is.
not used(2) ; on(art, 2).
used(D) :- on(_, D).

#show (D, E) : on(E, D).
#show day(D, N) : used(D), N = #count{ E : on(E, D) }.
#show.
