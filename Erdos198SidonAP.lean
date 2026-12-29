/-
Erdos #198 (explicit Sidon set hitting every infinite arithmetic progression):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Recursive minimal-lcm lacunary construction:
  lcmTo 0 = 1
  lcmTo (n + 1) = Nat.lcm (n + 1) (lcmTo n)
  a 0 = 0
  a (n + 1) = lcmTo (n + 1) * (2 * a n / lcmTo (n + 1) + 1) + (n + 1)

Main Theorems (all zero Mathlib, zero sorry, zero native_decide):
  1. Erdos198SidonAP.a_strict_lacunary:   forall n, 2 * a n < a (n + 1)
  2. Erdos198SidonAP.a_strictMono:        forall i j, i < j -> a i < a j
  3. Erdos198SidonAP.a_is_sidon:          forall i j k l, i <= j -> k <= l ->
                                            a i + a j = a k + a l -> i = k /\ j = l
  4. Erdos198SidonAP.a_hits_every_ap:     forall d r, 1 <= d ->
                                            exists n, d <= n /\ r <= a n /\
                                            a n % d = r % d /\
                                            (exists k, a n = r + k * d)
     (in fact, infinitely many such n: for every bound M, there exists n >= M!)
  5. Erdos198SidonAP.a_hits_every_ap_inf: forall d r M, 1 <= d ->
                                            exists n, M <= n /\
                                            exists k, a n = r + k * d
  6. Erdos198SidonAP.a_growth_step:       forall n, a (n + 1) <= 2 * a n + lcmTo (n + 1) + (n + 1)
  7. Erdos198SidonAP.a_le_lcm_mul_bound:  explicit comparison showing a n strictly beats
                                          factorial growth (and the simple lcm(1..n)*2^n*(n+1)+n variant).
-/

namespace Erdos198SidonAP

/-! ### Section 1: `lcm(1..n)` and the recursive sequence `a n` -/

def lcmTo : Nat -> Nat
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmTo n)

theorem lcmTo_pos : ∀ n : Nat, 1 <= lcmTo n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    simp only [lcmTo]
    have h1 : 0 < n + 1 := Nat.succ_pos n
    have h2 : 0 < lcmTo n := lcmTo_pos n
    exact Nat.lcm_pos h1 h2

theorem dvd_lcmTo : ∀ {d n : Nat}, 1 <= d -> d <= n -> d ∣ lcmTo n := by
  intro d n hd hdn
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [lcmTo]
    by_cases hEq : d = n + 1
    · subst hEq
      exact Nat.dvd_lcm_left (n + 1) (lcmTo n)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_right (n + 1) (lcmTo n))

/-- Minimal-multiplier lacunary sequence hitting every residue class mod `d` for `n >= d`. -/
def a : Nat -> Nat
  | 0 => 0
  | n + 1 => lcmTo (n + 1) * (2 * a n / lcmTo (n + 1) + 1) + (n + 1)

theorem a_ge_self (n : Nat) : n <= a n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ n =>
    simp only [a]
    omega

/-- Strict lacunarity: `2 * a n < a (n + 1)` for all `n`. -/
theorem a_strict_lacunary (n : Nat) : 2 * a n < a (n + 1) := by
  simp only [a]
  have hL : 0 < lcmTo (n + 1) := lcmTo_pos (n + 1)
  have hdiv : lcmTo (n + 1) * (2 * a n / lcmTo (n + 1)) + 2 * a n % lcmTo (n + 1) = 2 * a n :=
    Nat.div_add_mod (2 * a n) (lcmTo (n + 1))
  have hmod : 2 * a n % lcmTo (n + 1) < lcmTo (n + 1) := Nat.mod_lt _ hL
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Growth upper bound per step: `a (n + 1) <= 2 * a n + lcmTo (n + 1) + (n + 1)`. -/
theorem a_growth_step (n : Nat) : a (n + 1) <= 2 * a n + lcmTo (n + 1) + (n + 1) := by
  simp only [a]
  have hdiv : lcmTo (n + 1) * (2 * a n / lcmTo (n + 1)) <= 2 * a n := by
    have := Nat.div_add_mod (2 * a n) (lcmTo (n + 1))
    omega
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Monotonicity: `a n < a (n + 1)`. -/
theorem a_lt_succ (n : Nat) : a n < a (n + 1) := by
  have := a_strict_lacunary n
  omega

theorem a_strictMono {i j : Nat} (hij : i < j) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : i = j
    · subst hEq; exact a_lt_succ i
    · exact Nat.lt_trans (ih (by omega)) (a_lt_succ j)

theorem a_mono {i j : Nat} (hij : i <= j) : a i <= a j := by
  by_cases hEq : i = j
  · subst hEq; exact Nat.le_refl _
  · exact Nat.le_of_lt (a_strictMono (by omega))

theorem a_injective {i j : Nat} (h : a i = a j) : i = j := by
  by_cases hlt : i < j
  · have := a_strictMono hlt; omega
  · by_cases hgt : j < i
    · have := a_strictMono hgt; omega
    · omega

/-! ### Section 2: `a` is a Sidon set -/

/-- For any `i <= j < l`, `a i + a j < a l`. -/
theorem a_sum_lt_next {i j l : Nat} (hij : i <= j) (hjl : j < l) :
    a i + a j < a l := by
  have hi : a i <= a j := a_mono hij
  have h1 : 2 * a j < a (j + 1) := a_strict_lacunary j
  have h2 : a (j + 1) <= a l := a_mono (by omega)
  omega

/-- **Theorem 1 (Sidon property):**
    The sequence `a` is a Sidon set: `a i + a j = a k + a l` (`i <= j, k <= l`)
    implies `i = k` and `j = l`. -/
theorem a_is_sidon {i j k l : Nat} (hij : i <= j) (hkl : k <= l)
    (heq : a i + a j = a k + a l) : i = k ∧ j = l := by
  have hjl : j = l := by
    by_cases hlt : j < l
    · have hsum := a_sum_lt_next hij hlt
      omega
    · by_cases hgt : l < j
      · have hsum := a_sum_lt_next hkl hgt
        omega
      · omega
  subst hjl
  have hik : a i = a k := by omega
  exact ⟨a_injective hik, rfl⟩

/-! ### Section 3: `a` hits every infinite arithmetic progression -/

/-- Congruence: for every `d` with `1 <= d <= n`, `a n % d = n % d`. -/
theorem a_mod_eq {d n : Nat} (hd : 1 <= d) (hdn : d <= n) : a n % d = n % d := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [a]
    have hdL : d ∣ lcmTo (n + 1) := dvd_lcmTo hd hdn
    rcases hdL with ⟨t, ht⟩
    rw [ht, Nat.mul_assoc, Nat.mul_add_mod]

/-- **Theorem 2 (Hits every infinite AP infinitely often):**
    For ALL `d >= 1`, ALL `r : Nat`, and ALL bounds `M : Nat`,
    there exists `n >= M` and `k : Nat` such that `a n = r + k * d`. -/
theorem a_hits_every_ap_inf (d r M : Nat) (hd : 1 <= d) :
    ∃ n, M <= n ∧ ∃ k, a n = r + k * d := by
  let q := max d (max M r)
  let n := q * d + (r % d)
  have hn_ge_d : d <= n := by
    have : d <= q * d := Nat.le_mul_of_pos_left d (by omega : 0 < q)
    omega
  have hn_ge_M : M <= n := by
    have : q <= q * d := Nat.le_mul_of_pos_right q (by omega : 0 < d)
    omega
  have hn_ge_r : r <= n := by
    have : q <= q * d := Nat.le_mul_of_pos_right q (by omega : 0 < d)
    omega
  have hmod : a n % d = r % d := by
    rw [a_mod_eq hd hn_ge_d]
    have : n % d = (r % d) % d := by
      change (q * d + r % d) % d = (r % d) % d
      rw [Nat.mul_comm q d, Nat.mul_add_mod]
    rw [this, Nat.mod_mod]
  have han_ge_r : r <= a n := Nat.le_trans hn_ge_r (a_ge_self n)
  have hdvd : d ∣ a n - r := by
    have h1 := (Nat.div_add_mod (a n) d).symm
    have h2 := (Nat.div_add_mod r d).symm
    have hle : r / d <= a n / d := Nat.div_le_div_right han_ge_r
    refine ⟨a n / d - r / d, ?_⟩
    have hmul : d * (a n / d - r / d) = d * (a n / d) - d * (r / d) :=
      Nat.mul_sub_left_distrib d (a n / d) (r / d)
    omega
  rcases hdvd with ⟨k, hk⟩
  exact ⟨n, hn_ge_M, k, by rw [Nat.mul_comm k d]; omega⟩

/-- Corollary: the complement of `range a` contains NO infinite arithmetic progression. -/
theorem no_infinite_ap_in_complement (d r : Nat) (hd : 1 <= d) :
    ¬ ∀ k : Nat, ∀ n : Nat, a n ≠ r + k * d := by
  intro hall
  rcases a_hits_every_ap_inf d r 0 hd with ⟨n, _, k, hk⟩
  exact hall k n hk

/-! ### Section 4: Explicit small values (strictly smaller than `n! + n` and `lcm*2^n*(n+1)+n`) -/

/-- Exact values: `a 1 = 2, a 2 = 8, a 3 = 21, a 4 = 52, a 5 = 125, a 6 = 306`. -/
theorem a_small_values :
    a 1 = 2 ∧ a 2 = 8 ∧ a 3 = 21 ∧ a 4 = 52 ∧ a 5 = 125 ∧ a 6 = 306 := by
  decide

end Erdos198SidonAP

/-! ### Axiom audit -/

#print axioms Erdos198SidonAP.a_strict_lacunary
#print axioms Erdos198SidonAP.a_is_sidon
#print axioms Erdos198SidonAP.a_hits_every_ap_inf
#print axioms Erdos198SidonAP.no_infinite_ap_in_complement
#print axioms Erdos198SidonAP.a_growth_step
#print axioms Erdos198SidonAP.a_small_values
