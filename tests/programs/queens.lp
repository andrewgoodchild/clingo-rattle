#const n = 6.
1 { queen(I,1..n) } 1 :- I = 1..n.
:- queen(I,J), queen(K,J), I < K.
:- queen(I,J), queen(K,L), I < K, |I-K| == |J-L|.
