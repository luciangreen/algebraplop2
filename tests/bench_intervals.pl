/*  bench_intervals.pl - examples/pieces.pl against its intervals output.

    swipl tests/bench_intervals.pl     (after swipl build.pl)

    Each version runs in its own process, so the two never share a
    predicate.
*/
:- initialization(main, main).

main :-
    current_prolog_flag(argv, Av),
    (   append(_, ['--time', File], Av)
    ->  time_file(File)
    ;   process_create('./build/algebraplop2',
                       [intervals, 'examples/pieces.pl', 'fee/2', '--domain', '0..200', '-o', 'build/bench_fee.pl'],
                       [stdout(null), stderr(null), process(P0)]),
        process_wait(P0, _),
        format("source (examples/pieces.pl):~n"), run_self('examples/pieces.pl'),
        format("intervals (build/bench_fee.pl):~n"), run_self('build/bench_fee.pl')
    ).

run_self(File) :-
    process_create(path(swipl), ['tests/bench_intervals.pl', '--', '--time', File], [process(P)]),
    process_wait(P, _).

time_file(File) :-
    consult(File),
    forall(member(H, [50, 100, 200]),
           ( fees(H, A), sum_list(A, S), t(fees(H, _), X),
             format("  fees(~d, Vs)  ~3f ms  (sum ~d)~n", [H, X, S]) )),
    fee(200, V0), t(fee(200, _), X0),
    format("  fee(200, V)  ~4f ms  (~d)~n", [X0, V0]),
    (   catch(fee__intervals(200, V1), _, fail)
    ->  t(fee__intervals(200, _), Y), format("  fee__intervals(200, V)  ~4f ms  (~d)~n", [Y, V1])
    ;   true
    ).

t(G, T) :-
    statistics(cputime, T0),
    forall(between(1, 10, _), once(G)),
    statistics(cputime, T1),
    T is (T1 - T0) / 10 * 1000.
