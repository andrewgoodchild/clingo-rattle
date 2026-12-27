% Birds fly unless it is known that they don't. `-flies(X)` says that X doesn't fly, and `not flies(X)` only that nothing
% says it does. No answer has both `flies(X)` and `-flies(X)`.
bird(tweety; pingu; oscar; polly).
penguin(pingu).
ostrich(oscar).
{ hurt(polly) }.

flies(X) :- bird(X), not -flies(X).
-flies(X) :- penguin(X).
-flies(X) :- ostrich(X).
-flies(X) :- bird(X), hurt(X).

safe :- -flies(X) : hurt(X).
#show flies/1.
#show -flies/1.
#show safe/0.
