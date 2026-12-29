> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# MathOverflow 516980 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12830` (MathOverflow 516980: squarefree index difference `q_n - n`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `MO516980.lean` (`229` lines, `9,467` bytes, SHA256 `399a768163c1a9adf99418f91f39646deeb913931e7583c0f2913d65e396e289`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `Mathoverflow516980.isSqfreeBool_iff`: Exact equivalence between the computable test `isSqfreeBool x` and `IsSquarefree x`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `Mathoverflow516980.sqfree_add_nonSqfree`: `sqfreeCount x + nonSqfreeCount x = x` for all `x : Nat`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `Mathoverflow516980.q_n_sub_n_eq_nonSqfreeCount`: For all `n >= 1`, `q n - n = nonSqfreeCount (q n)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `Mathoverflow516980.q_n_sub_n_mono`: `q n - n <= q m - m` for all `1 <= n <= m`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `Mathoverflow516980.q_n_sub_n_jump`: `(q (n + 1) - (n + 1)) - (q n - n) = q (n + 1) - q n - 1` for all `n >= 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `Mathoverflow516980.nonSqfreeCount_ge_div4`: `x / 4 <= nonSqfreeCount x` for all `x : Nat`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
7. `Mathoverflow516980.q_n_sub_n_ge_div4`: Unconditional growth bound `n / 4 <= q n - n` for all `n >= 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
8. `Mathoverflow516980.q_n_sub_n_ne_two`: `q n - n != 2` for all `n >= 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
9. `Mathoverflow516980.first_ten_prime_hits_ok`: Kernel-verified first `10` prime hits `(7, 10, 3)`, `(8, 11, 3)`, `(12, 17, 5)`, `(14, 21, 7)`, `(15, 22, 7)`, `(16, 23, 7)`, `(18, 29, 11)`, `(19, 30, 11)`, `(20, 31, 11)`, `(24, 37, 13)`.
   Axioms: none (`0` axioms).

Helper theorems `sqfreeCount_mono`, `nonSqfreeCount_mono`, `sqfreeEnum_ge_n`, `sqfreeEnum_strictMono`, and `not_sqfree_of_mul4` also depend only on `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This formalization proves the exact non-squarefree counting identity `q_n - n = nonSqfreeCount (q_n)`, monotonicity, the exact step jump identity, the unconditional linear growth bound `n / 4 <= q_n - n`, omission of `2`, and the first 10 kernel-verified prime witnesses. Whether `q_n - n` is prime for infinitely many `n` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO516980.lean
shasum -a 256 -c SHA256SUMS.txt
```
