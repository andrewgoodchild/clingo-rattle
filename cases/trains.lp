% Six trains on a line with a single track. Trains can only pass each other at the five stations, so some have to wait.
% The best timetable has the least waiting in all: 44 minutes. So it is enough to try times at which no train is later
% than that.
#const wait = 44.

% section(From, To, Minutes): the same in both directions.
section(1, 2, 7; 2, 3, 5; 3, 4, 8; 4, 5, 6).
link(A, B, M, A) :- section(A, B, M).
link(B, A, M, A) :- section(A, B, M).

% train(Name, From, To, Direction, Ready)
train(a, 1, 5, 1, 0; b, 1, 5, 1, 10; c, 1, 4, 1, 22).
train(x, 5, 1, -1, 0; y, 5, 1, -1, 12; z, 4, 1, -1, 20).

% When a train can leave a station, if no other were there.
ready(Z, A, T) :- train(Z, A, _, _, T).
ready(Z, B, T+M) :- ready(Z, A, T), train(Z, _, E, D, _), A != E, B = A+D, link(A, B, M, _).
stop(Z, A, B, M, S) :- ready(Z, A, _), train(Z, _, E, D, _), A != E, B = A+D, link(A, B, M, S).

1 { leave(Z, A, R..R+wait) } 1 :- stop(Z, A, _, _, _), ready(Z, A, R).
% It has to arrive before it goes on.
:- leave(Z, A, T), stop(Z, A, B, M, _), leave(Z, B, U), U < T+M.
% One train at a time in each section.
:- leave(Z, A, T), stop(Z, A, _, M, S), leave(Y, B, U), stop(Y, B, _, _, S), Z != Y, T <= U, U < T+M.

% What the last departure is late, the arrival is late, too.
late(Z, T-R) :- leave(Z, A, T), ready(Z, A, R), stop(Z, A, E, _, _), train(Z, _, E, _, _).
#minimize { W, Z : late(Z, W) }.
#show leave/3.
