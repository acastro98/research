# Recheck ExactCoin with lean4checker

This optional step extends the [v1 verification guide](v1/VERIFY.md#lean). The guide checks [ExactCoin.lean](v1/formal/ExactCoin.lean) from source. Here `-o` also saves the compiled module. A second Lean process then runs [lean4checker](https://github.com/leanprover/lean4checker/blob/f49dfe78fc5f7d3ca02403b9c9bdccb6e02b5f47/Main.lean) on that module.

## Run the replay

Use **Lean 4.8.0** and its bundled Lake in both directories. Set `MATHLIB` to the absolute path of a built Mathlib v4.8.0 checkout with the dependencies in the guide. Set `CHECKER` to the absolute path of a separate writable checkout of [lean4checker v4.8.0](https://github.com/leanprover/lean4checker/tree/f49dfe78fc5f7d3ca02403b9c9bdccb6e02b5f47) (commit `f49dfe78fc5f`). Use the checkout root containing `Main.lean`.

Start in a clean, writable copy of [v1](v1/). In a POSIX shell, check that `lean --version` reports 4.8.0, then run

```sh
(
  set -e
  (cd "${CHECKER:?}" && lake build Lean4Checker.Lean)
  cd formal
  export LEAN_PATH="$PWD:${MATHLIB:?}/.lake/build/lib"
  for dir in "$MATHLIB"/.lake/packages/*/.lake/build/lib
  do
    if test -d "$dir"; then export LEAN_PATH="$LEAN_PATH:$dir"; fi
  done
  lean --trust=0 -j1 -R . -o ExactCoin.olean ExactCoin.lean
  export LEAN_PATH="$LEAN_PATH:$CHECKER/.lake/build/lib"
  lean --run "$CHECKER/Main.lean" ExactCoin
  echo 'ExactCoin replay passed'
)
```

The first build prepares the checker's helper module. Using `lean --run` avoids linking a separate native executable. The last argument is the module name `ExactCoin`. Putting the current directory first on `LEAN_PATH` selects the newly built `formal/ExactCoin.olean`.

Expect 14 axiom reports from compilation, listing only `propext`, `Classical.choice` and `Quot.sound`. The checker can succeed silently. The final message appears only if both steps exit successfully.

## Scope

This mode replays the module's declarations against its imports using Lean's own kernel. It leaves the imported libraries in place. The correspondence between the encoded instance and the paper remains a separate check.

[Erdős Problem a Day](https://erdosproblemaday.com/submission/wr7q1w) reported a successful lean4checker replay when verifying the **64/205 upper bound**. The original v1 instructions covered source compilation. For this addendum we separately ran the commands above on Apple silicon with Lean 4.8.0 and Mathlib v4.8.0. The compiled module passed the replay.
