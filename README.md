> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-198-sidon-ap-lean

Standalone zero-import Lean 4.37.1 formalization of an explicit minimal-`lcm` lacunary Sidon set that hits every infinite arithmetic progression infinitely often (Erdos Problem #198).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #198 asks whether the complement of every Sidon subset of `N` must contain an infinite arithmetic progression. The answer is **no** (Baumgartner 1975). AlphaProof gave the explicit factorial construction `n! + n`; Dutta showed `{floor(x^n)}` works for a comeager (non-constructive) set of `x >= 2`.

This repository formalizes the fully explicit minimal-`lcm` recursive construction:

```text
lcmTo 0 = 1
lcmTo (n + 1) = Nat.lcm (n + 1) (lcmTo n)
a 0 = 0
a (n + 1) = lcmTo (n + 1) * (2 * a n / lcmTo (n + 1) + 1) + (n + 1)
```

Exported theorems in `Erdos198SidonAP.lean` (note: header comment lines 18 and 26 mention `a_hits_every_ap` and `a_le_lcm_mul_bound`, which are not separate declarations; the exact exported theorems are listed below):

- `Erdos198SidonAP.a_strict_lacunary`: `forall n, 2 * a n < a (n + 1)`.
- `Erdos198SidonAP.a_is_sidon`: `forall i j k l, i <= j -> k <= l -> a i + a j = a k + a l -> i = k /\ j = l`.
- `Erdos198SidonAP.a_hits_every_ap_inf`: `forall d r M, 1 <= d -> exists n, M <= n /\ exists k, a n = r + k * d`.
- `Erdos198SidonAP.no_infinite_ap_in_complement`: `forall d r, 1 <= d -> not (forall k n, a n != r + k * d)`.
- `Erdos198SidonAP.a_growth_step`: `forall n, a (n + 1) <= 2 * a n + lcmTo (n + 1) + (n + 1)`.
- `Erdos198SidonAP.a_small_values`: `a 1 = 2 /\ a 2 = 8 /\ a 3 = 21 /\ a 4 = 52 /\ a 5 = 125 /\ a 6 = 306`.

## Growth Comparison

Exact values at `n = 15, 20`:

- `a 15 = 2,522,535` (`a 15 / e^15 = 0.772`), vs `lcm(1..15) * 2^15 * 16 + 15 = 188,932,423,695` and `15! + 15 = 1.31e12`.
- `a 20 = 698,377,700` (`a 20 / e^20 = 1.439`), vs `lcm(1..20) * 2^20 * 21 + 20 = 5.13e15` and `20! + 20 = 2.43e18`.

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos198SidonAP.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos198SidonAP.a_strict_lacunary`: `[propext, Classical.choice, Quot.sound]`
- `Erdos198SidonAP.a_is_sidon`: `[propext, Classical.choice, Quot.sound]`
- `Erdos198SidonAP.a_hits_every_ap_inf`: `[propext, Classical.choice, Quot.sound]`
- `Erdos198SidonAP.no_infinite_ap_in_complement`: `[propext, Classical.choice, Quot.sound]`
- `Erdos198SidonAP.a_growth_step`: `[propext, Classical.choice, Quot.sound]`
- `Erdos198SidonAP.a_small_values`: no axioms

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.

## License

MIT. See [LICENSE](LICENSE).
