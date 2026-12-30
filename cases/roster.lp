% Two weeks of shifts for seven nurses. Each day needs two on the day shift, one in the evening and one at night.
% The wishes can't all be granted, and the best roster refuses as little as possible.
nurse(ana; ben; chloe; dev; emi; finn; gita).
day(1..14).
need(day, 2; evening, 1; night, 1).

{ works(N, D, S) : need(S, _) } 1 :- nurse(N), day(D).
:- day(D), need(S, K), not K = #count { N : works(N, D, S) }.

works(N, D) :- works(N, D, _).
% Everybody works eight days, and at most five in a row.
:- nurse(N), not 8 = #count { D : works(N, D) }.
:- nurse(N), day(D), day(D+5), works(N, E) : E = D..D+5.
% After a night there is no day or evening shift, and after an evening no day shift.
:- works(N, D, night), works(N, D+1, day).
:- works(N, D, night), works(N, D+1, evening).
:- works(N, D, evening), works(N, D+1, day).
% Nobody has more than three nights.
:- nurse(N), 4 <= #count { D : works(N, D, night) }.

% off(Nurse, Day, Weight): how much it matters to have that day free.
off(ana, 6..7, 3; ben, 6..7, 3; chloe, 6..7, 3; dev, 6..7, 2; emi, 1..3, 2; finn, 13..14, 3; gita, 13..14, 2; ana, 13, 1; chloe, 14, 2; dev, 13..14, 3; ben, 1, 1; emi, 7, 2).
#minimize { W, N, D : off(N, D, W), works(N, D) }.
#show works/3.
