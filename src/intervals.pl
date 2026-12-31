/*  intervals.pl - formulas over intervals of positions.

    algebraplop2 program finds one formula for every position, or none.
    Many programs follow different formulas on different ranges: a fee of
    2 per step up to 10 and 5 per step after, or doubling until a cap.
    algebraplop2 intervals samples NAME over Lo..Hi and splits the positions
    into maximal pieces, each with its own formula (or a table of values
    where no formula fits):

        fee__piece_0_10(N, V)  :- integer(N), N >= 0,  N =< 10, V is 2 * N.
        fee__piece_11_60(N, V) :- integer(N), N >= 11, N =< 60, V is 5 * N - 30.

    NAME__range(I, H, Vs) gives the values at positions I..H with the
    position as the loop counter, and findall(V, (between(L, H, I), NAME(I,
    V)), Vs) loops are replaced by it when L..H lies inside Lo..Hi.

    Pieces are found greedily: a formula is fitted to the first W samples
    (W = 6, with held-out samples, as discover/2 requires), then the piece is
    extended while the next sample still fits.  Each piece is labelled
    verified_on(Lo..Hi): the checker runs the source on every position of
    every piece (aproof.pl, steps piece, table, intervals and range_loop).
*/

piece_window(6).

%  piece_plan(+Samples, -Pieces): Pieces = [p(Lo, Hi, formula(F)) or p(Lo, Hi, table(Vs))].
piece_plan(Ss, Ps) :-
    piece_plan_(Ss, Ps0),
    merge_tables(Ps0, Ps).

piece_plan_([], []).
piece_plan_([S|Ss], [P|Ps]) :-
    first_piece([S|Ss], P, Rest),
    piece_plan_(Rest, Ps).

first_piece(Ss, P, Rest) :-
    piece_window(W),
    take(W, Ss, Win),
    Ss = [[Lo]-V0|Ss1],
    if_commit(( length(Win, W), discover(Win, just(found(F, _, _, _))), fits_all(F, Win) ),
              ( extend_piece(Ss, F, In, Rest),
                last_of(In, [Hi]-_),
                P = p(Lo, Hi, formula(F)) ),
              ( P = p(Lo, Lo, table([V0])), Rest = Ss1 )).

extend_piece([], _, [], []).
extend_piece([S|Ss], F, In, Rest) :-
    if_commit(fits_one(F, S),
              ( extend_piece(Ss, F, In0, Rest), In = [S|In0] ),
              ( In = [], Rest = [S|Ss] )).

merge_tables([], []).
merge_tables([P|Ps], Out) :-
    merge_tables(Ps, Out0),
    if_commit(( P = p(Lo, Hi, table(Vs)), Out0 = [p(Lo2, Hi2, table(Vs2))|Out1], Lo2 =:= Hi + 1 ),
              ( conc(Vs, Vs2, Vs3), Out = [p(Lo, Hi2, table(Vs3))|Out1] ),
              Out = [P|Out0]).

%  piece_parts(+P, +Key, +Piece, -Clause, -Step)
piece_parts(P, KT, p(Lo, Hi, formula(F)), Cl, comp(piece, [KT, int(Lo), int(Hi), FT, CT])) :-
    piece_clause(P, F, Lo, Hi, Cl),
    formula_term(F, FT),
    clause_t(Cl, CT).
piece_parts(P, KT, p(Lo, Hi, table(Vs)), Cl, comp(table, [KT, int(Lo), int(Hi), VT, CT])) :-
    table_clause(P, Lo, Hi, Vs, Cl),
    findall(int(X), member(X, Vs), Ts),
    mk_list(Ts, atom('[]'), VT),
    clause_t(Cl, CT).

:- relation(piece_parts/5).

show_piece(P, p(Lo, Hi, formula(F)), L) :-
    show_formula(F, FS),
    format(string(L), "piece ~d..~d: ~w__piece_~d_~d, ~w at position i = ~w   verified_on(~d..~d)",
           [Lo, Hi, P, Lo, Hi, P, FS, Lo, Hi]).
show_piece(P, p(Lo, Hi, table(Vs)), L) :-
    length(Vs, N),
    format(string(L), "piece ~d..~d: ~w__piece_~d_~d, a table of ~d value(s)   verified_on(~d..~d)",
           [Lo, Hi, P, Lo, Hi, N, Lo, Hi]).

:- relation(show_piece/3).

intervals_cmd(Fl, File, KeyS) :-
    load_program(File, Src),
    if_commit(once_det(sub_string(KeyS, B, 1, _, "/")),
              ( once_det(sub_string(KeyS, 0, B, _, KFS)),
                B1 is B + 1,
                once_det(sub_string(KeyS, B1, _, 0, AS)),
                atom_string(P, KFS),
                read_int_or_die(AS, N) ),
              die("expected NAME/2")),
    if_commit(N =:= 2, true, die("positions are read from a predicate NAME(Position, Value)")),
    Key = P/2,
    fl_domain(Fl, MD),
    if_commit(MD = just(Lo-Hi), true, ( Lo = 0, Hi = 50 )),
    sample_predicate(Src, Key, Lo, Hi, SE),
    if_commit(SE = right(Samples), true, ( SE = left(SM), die(SM) )),
    piece_plan(Samples, Pieces),
    key_t(Key, KT),
    findall(Cl-St, ( member(Pc, Pieces), piece_parts(P, KT, Pc, Cl, St) ), CSs),
    findall(Cl, member(Cl-_, CSs), PieceCls),
    findall(St, member(_-St, CSs), PieceSteps),
    findall(L-H, member(p(L, H, _), Pieces), LHs),
    findall(DC, ( member(LH, LHs), dispatch_clause(P, LH, DC) ), DCs),
    range_clause(P, RC),
    concat_lists([DCs, [RC]], IvCls),
    findall(CT, ( member(C, IvCls), clause_t(C, CT) ), IvCTs),
    mk_list(IvCTs, atom('[]'), IvL),
    IvStep = comp(intervals, [KT, int(Lo), int(Hi), IvL]),
    all_src_clauses(Src, AllSrc),
    numbered_list(AllSrc, 1, NSrc),
    findall(I-C1, ( member(I-C, NSrc), replace_range_loops(P, Lo, Hi, C, C1),
                    clause_t(C, CT0), clause_t(C1, CT1), not_teq(CT0, CT1) ), Loops),
    findall(comp(range_loop, [KT, int(I), C1T]), ( member(I-C1, Loops), clause_t(C1, C1T) ), LoopSteps),
    concat_lists([PieceSteps, [IvStep], LoopSteps], Steps),
    findall(C2, ( member(I-C, NSrc), if_commit(memberchk(I-CR, Loops), C2 = CR, C2 = C) ), OutSrc),
    concat_lists([OutSrc, PieceCls, IvCls], OutClauses),
    program_from_clauses(OutClauses, OutProg),
    check_algebra_proof(Src, Steps, OutProg, CE),
    if_commit(CE = right(Report), true,
              ( CE = left(CM), string_concat("proof rejected: ", CM, DM), die(DM) )),
    length(Pieces, NP),
    format("intervals: ~w on ~d..~d in ~d piece(s)~n", [KeyS, Lo, Hi, NP]),
    findall(L, ( member(Pc, Pieces), show_piece(P, Pc, L) ), PLs),
    print_lines(PLs),
    length(Loops, NL),
    if_commit(NL > 0,
              format("splice-index loops: ~d findall/between loop(s) replaced by ~w__range/3~n", [NL, P]),
              true),
    print_lines(Report),
    show_program(OutProg, PS),
    format(string(H1), "% algebraplop2: formulas over intervals of positions for ~w, from ~w", [KeyS, File]),
    format(string(H2), "% each piece is verified_on its range; the proof is in the .proof file.", []),
    atomic_list_concat([H1, "\n", H2, "\n", "\n", PS], Text),
    fl_out(Fl, MO),
    if_commit(MO = just(O),
              ( write_file(O, Text),
                string_concat(O, ".proof", PO),
                proof_text(Steps, PTx),
                write_file(PO, PTx),
                format(user_error, "wrote ~w and ~w~n", [O, PO]) ),
              write(Text)).
