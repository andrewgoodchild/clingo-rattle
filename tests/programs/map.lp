% Colour a map with n colours, so that countries with a common border differ.
#const n = 3.

country(belgium; france; germany; luxembourg; netherlands).
border(belgium, (france; germany; luxembourg; netherlands)).
border(france, (germany; luxembourg)).
border(germany, (luxembourg; netherlands)).

% Each country gets exactly one colour.
1 { colour(C, 1..n) } 1 :- country(C).

% No two neighbours have the same one.
:- border(A, B), colour(A, X), colour(B, X).

#show colour/2.
