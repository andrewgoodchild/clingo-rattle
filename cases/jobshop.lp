% Fisher and Thompson's job shop with six jobs and six machines, from 1963. Each job visits the machines in its own order,
% and each machine does one task at a time. The last job can't end before time 55.
#const most = 60.

% task(Job, Step, Machine, Time)
task(1, 1,3,1; 1, 2,1,3; 1, 3,2,6; 1, 4,4,7; 1, 5,6,3; 1, 6,5,6).
task(2, 1,2,8; 2, 2,3,5; 2, 3,5,10; 2, 4,6,10; 2, 5,1,10; 2, 6,4,4).
task(3, 1,3,5; 3, 2,4,4; 3, 3,6,8; 3, 4,1,9; 3, 5,2,1; 3, 6,5,7).
task(4, 1,2,5; 4, 2,1,5; 4, 3,3,5; 4, 4,4,3; 4, 5,5,8; 4, 6,6,9).
task(5, 1,3,9; 5, 2,2,3; 5, 3,5,5; 5, 4,6,4; 5, 5,1,3; 5, 6,4,1).
task(6, 1,2,3; 6, 2,4,3; 6, 3,6,9; 6, 4,1,10; 6, 5,5,4; 6, 6,3,1).

% When a task can begin, if only its own job counts.
early(J, 1, 0) :- task(J, 1, _, _).
early(J, K+1, T+D) :- early(J, K, T), task(J, K, _, D), task(J, K+1, _, _).
late(J, 6, most-D) :- task(J, 6, _, D).
late(J, K, T-D) :- late(J, K+1, T), task(J, K, _, D).

1 { start(J, K, T) : T = A..B } 1 :- early(J, K, A), late(J, K, B).
begun(J, K, T) :- start(J, K, T).
begun(J, K, T+1) :- begun(J, K, T), late(J, K, B), T < B.

% The next step of a job waits for the one before.
:- start(J, K+1, T), task(J, K, _, D), early(J, K, A), T-D >= A, not begun(J, K, T-D).
% Two tasks on one machine: one of them comes first.
first(J, K, I, L) ; first(I, L, J, K) :- task(J, K, M, _), task(I, L, M, _), J < I.
:- first(J, K, I, L), task(J, K, _, D), start(I, L, T), late(J, K, B), T-D < B, not begun(J, K, T-D).

ends_after(T) :- start(J, 6, S), task(J, 6, _, D), T = 0..S+D-1.
#minimize { 1, T : ends_after(T) }.
#show start/3.
