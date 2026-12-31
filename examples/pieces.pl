% Values that follow different formulas on different ranges of positions:
% algebraplop2 intervals finds one formula per piece.

% A fee of 2 per step up to step 10, then 5 per step.
fee(0, 0).
fee(N, V) :- N > 0, N1 is N - 1, fee(N1, V1), ( N =< 10 -> V is V1 + 2 ; V is V1 + 5 ).

% Doubling, capped at 1024.
cap(0, 1).
cap(N, V) :- N > 0, N1 is N - 1, cap(N1, V1), V0 is 2 * V1, ( V0 > 1024 -> V = 1024 ; V = V0 ).

% Tax brackets, written directly: 0 up to 18, then 19 per unit up to 45,
% then 513 plus 32 per unit.
tax(N, T) :- ( N =< 18 -> T = 0 ; N =< 45 -> T is (N - 18) * 19 ; T is 513 + (N - 45) * 32 ).

% Loops over positions: become NAME__range/3 loops inside the pieces' range.
fees(H, Vs) :- findall(V, (between(0, H, I), fee(I, V)), Vs).
caps(L, H, Vs) :- findall(V, (between(L, H, I), cap(I, V)), Vs).
