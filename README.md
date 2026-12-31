# algebraplop2

algebraplop2 is [mnns](https://github.com/luciangreen/mnns)'s AlgebraPLOp, redone in
the style of [plop2](https://github.com/luciangreen/plop2) and
[detlog2](https://github.com/luciangreen/detlog2). It replaces positional
computation with a closed formula, and it gives a checked proof for every rewrite.

- **Formulas from samples:** polynomials in one or more indices, `a*b^i + c`,
  and period-2 formulas. Fitting uses exact rationals, with held-out samples.
- **Formulas from programs:** for a predicate `p(Position, Value)`, the formula
  is *proved by induction* when `p` is a first-order recurrence. Otherwise it
  is verified on a domain.
- **Inverses** of integer affine formulas (`p__inverse(V, N)`).
- **Splice-index loops:** `findall(V, (between(L,H,I), p(I,V)), Vs)` becomes a
  deterministic loop over `p__formula`, with no choicepoints and no cuts.

## Build

algebraplop2 is written in cut-free, choicepoint-free SWI-Prolog: no `!`,
`;`, `->`, `\+`, `once/1` or `forall/2` in its source. A decision is
`if_commit/3` (from detlog2's `src/detlog_runtime.pl`), which takes the first
answer of its condition with `findall/3` + `limit/2`, and generators are only
called inside `findall/3`, an `if_commit/3` condition or `once_det/1`.
detlog2's `tools/cutfree.pl` checks every source file in the build. Formulas
use SWI-Prolog's exact rationals.

```sh
git clone https://github.com/luciangreen/detlog2 ../detlog2   # or set DETLOG2_DIR
swipl build.pl             # builds build/algebraplop2 (a saved state)
swipl build.pl test        # builds, runs the cut-free check and tests/cli.pl
swipl build.pl ci          # as test (cloning detlog2 and mnns if needed), then
                           # checks the 200 recorded runs in io/ios.txt
swipl build.pl check-ios   # re-runs the 200 recorded input/output pairs
```

The Haskell version it was ported from is kept in `haskell/`
(`runghc haskell/Build.hs test`). CI builds both and checks that they record
the same 200 outputs (`swipl io/ios.pl compare haskell/io/ios.txt`).

Layout:

- `algebraplop2.pl` - loader and `main`; loads detlog2's Prolog sources
- `src/algebra.pl` - formulas, exact fitting and ranking (port of `AlgebraPLOp2.Algebra`)
- `src/program.pl` - recurrences and sampling (port of `AlgebraPLOp2.Program`)
- `src/aproof.pl` - the independent proof checker (port of `AlgebraPLOp2.Proof`)
- `src/aplop2_cli.pl` - the commands
- `tests/cli.pl`, `io/ios.pl` - end-to-end tests and the 200 recorded runs
- `haskell/` - the Haskell version

## Use

```sh
algebraplop2 samples "2,4,8,16,32"
#   formula: 2 * 2 ^ i      verified_on(samples)
algebraplop2 program examples/sequences.pl tri/2 -o out.pl
#   formula: (i + i * i) // 2     proved(induction)
algebraplop2 program examples/sequences.pl odd/2 -o out.pl
#   writes odd__formula/2, odd__inverse(V, N) and odds__loop
algebraplop2 proof-check examples/sequences.pl out.pl out.pl.proof
```

With `--mnns DIR`, it also reports what mnns's own AlgebraPLOp finds for the
same samples, for comparison.

## Formulas over intervals of positions

`program` finds one formula for every position, or reports `no_formula`.
Many programs follow different formulas on different ranges, for example a
fee that changes rate at a threshold, or doubling up to a cap.
`intervals` splits the positions of a domain into maximal pieces, each with
its own formula. Where no formula fits, a piece is a table of values:

```sh
algebraplop2 intervals examples/pieces.pl fee/2 --domain 0..200 -o fee_iv.pl
#   intervals: fee/2 on 0..200 in 2 piece(s)
#   piece 0..10: fee__piece_0_10, fee at position i = 2 * i   verified_on(0..10)
#   piece 11..200: fee__piece_11_200, fee at position i = (-30) + 5 * i   verified_on(11..200)
#   splice-index loops: 1 findall/between loop(s) replaced by fee__range/3
```

```prolog
fee__piece_0_10(N, V) :- integer(N), N >= 0, N =< 10, V is 2 * N.
fee__piece_11_200(N, V) :- integer(N), N >= 11, N =< 200, V is (-30) + 5 * N.
fee__intervals(N, V) :- fee__piece_0_10(N, V).
fee__intervals(N, V) :- fee__piece_11_200(N, V).
fee__range(I, H, Vs) :-        % the values at I..H; the position is the loop counter
    (   I > H -> Vs = []
    ;   once(fee__intervals(I, V)), Vs = [V|Vs1], I1 is I + 1, fee__range(I1, H, Vs1)
    ).
fees(H, Vs) :-
    (   integer(0), integer(H), 0 >= 0, H =< 200
    ->  fee__range(0, H, Vs)
    ;   findall(V, (between(0, H, I), fee(I, V)), Vs)
    ).
```

Pieces are found greedily. A formula is fitted to the first 6 samples, with
held-out samples as for `samples`, and the piece is extended while the next
sample still fits. If no formula fits, that position joins a table. Every
piece is **verified_on** its range: the checker runs the source on every
position of every piece. A loop is replaced only when its range lies inside
the domain; outside it, the source runs.

`examples/pieces.pl` also has `cap/2` (2^i up to 10, then 1024) and
`tax/2` (three brackets).

**Measured** (SWI-Prolog 9.0.4, `swipl tests/bench_intervals.pl`, the same
answers both ways):

| query | source | intervals | speed-up |
| --- | ---: | ---: | ---: |
| `fees(50, Vs)` | 0.312 ms | 0.043 ms | 7x |
| `fees(100, Vs)` | 1.160 ms | 0.094 ms | 12x |
| `fees(200, Vs)` | 5.974 ms | 0.166 ms | 36x |
| `fee(200, V)` against `fee__intervals(200, V)` | 0.0465 ms | 0.0010 ms | 47x |

Each value of `fee/2` takes as many steps as its position, so a loop over
`0..H` takes about H²/2 steps. Each piece's formula takes one step per value.
The price is paid once, when the pieces are found and checked: the source is
run at every position, in detlog2's interpreter (about 30 s for `0..200`).

## Proofs

Every `program` and `intervals` output comes with `OUT.proof`, and nothing is written unless
the checker accepts it. Each claim is labelled with what backs it:

- `proved(induction)`: the base case and the step identity, read from the
  source's own arithmetic;
- `verified_on(Lo..Hi)`: the source was run on every position in the range;
- `verified_on(samples)`: the formula was fitted, with held-out samples.

The rules are in [docs/proof_rules.md](docs/proof_rules.md).

## Input/output pairs

[`io/ios.txt`](io/ios.txt) holds 200 recorded commands and their outputs.
CI re-runs all of them.
