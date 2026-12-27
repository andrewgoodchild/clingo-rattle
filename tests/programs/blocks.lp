#const t = 3.
block(a;b;c). on0(a,table). on0(b,a). on0(c,table).
goal(a,b). goal(b,c). goal(c,table).
place(X) :- block(X). place(table).
on(X,Y,0) :- on0(X,Y).
time(1..t).
{ move(X,Y,T) : block(X), place(Y), X != Y } 1 :- time(T).
moved(X,T) :- move(X,_,T).
on(X,Y,T) :- move(X,Y,T).
on(X,Y,T) :- on(X,Y,T-1), time(T), not moved(X,T).
blocked(X,T) :- on(_,X,T), block(X), T < t.
:- move(X,_,T), blocked(X,T-1).
:- move(_,Y,T), blocked(Y,T-1).
:- goal(X,Y), not on(X,Y,t).
#show move/3.
