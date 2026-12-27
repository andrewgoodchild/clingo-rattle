% Which companies to keep, so that they still make all goods. None may be there without need, which takes disjunction.
makes(pasta,barilla;pasta,saiwa;tonno,frutto;tonno,barilla;wine,panino;wine,frutto).
controls(frutto,barilla,saiwa).
controls(saiwa,frutto,panino).
keep(A) ; keep(B) :- makes(G,A), makes(G,B), A < B.
keep(C) :- controls(C,A,B), keep(A), keep(B).
#show keep/1.
