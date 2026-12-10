import Mathlib
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Defs
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Basic
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.TypeII.SquarePerronX
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Reindex

/-!
# Type II part of Proposition 14.8 for size-x shifts

Bounds `T₃(X, z, x^(3/50), x^(2/5), F148)` uniformly for `0 < |N| <= x / 1000`,
regular at `x`, from `Cor147SigmaXStmt`.
Splits `F148 = F148_cop + F148_div` according to whether `q ∣ |N|`:
- `F148_div` (primes `q ∣ |N|`) has at most `2 L` primes and contributes `O(x^(1/3))`.
- `F148_cop` forces `Nat.Coprime (d * r) |N|`, hence `Nat.Coprime d |N|` and
  `Nat.Coprime r |N|`, and decomposes into dyadic boxes `(M₁, M₂)` with
  `M₁ >= x^(1/20)`, `M₂ >= x^(39/100)`, `x^(3/4) <= M₁ M₂ <= x`, `|N| <= M₁ M₂ / 250`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148.TypeII

open KcShift148 KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftP71 KcShiftP71.T2

/-- Conditions on `W`, `u`, `v` in Proposition 14.8. -/
def WJX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) ∧ (∀ s t : ℝ, s ≤ t → W s ≤ W t) ∧
    (∀ a ∈ AsetX x N k lam,
      max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)

/-- Weighted prime-cofactor function `F` of Proposition 14.8. -/
def F148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- Part of `F148` with `¬ (q ∣ |N|)`. -/
def F148_cop (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ¬ (q ∣ N.natAbs) ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- Part of `F148` with `q ∣ |N|`. -/
def F148_div (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- `c'(q) = W(q) 1_(q prime, ¬ q ∣ |N|)`. -/
def cPX (N : ℤ) (W : ℝ → ℝ) (q : ℕ) : ℂ :=
  if Nat.Prime q ∧ ¬ (q ∣ N.natAbs) then ((W q : ℝ) : ℂ) else 0

/-- Type II estimate statement for Proposition 14.8. -/
def TypeIIPartXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 →
    ¬ badShift x ζ (A0par C E ζ ζ ι ϱ k) N.natAbs →
  ∀ lam : ℕ → ℝ, Family x k lam (B0parX C E ζ ζ ι ϱ k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJX x N k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ))
        (F148 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

lemma F148_split (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    F148 x N k lam W u v n = F148_cop x N k lam W u v n + F148_div x N k lam W u v n := by
  classical
  unfold F148 F148_cop F148_div
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∣ N.natAbs <;> by_cases h1 : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
      u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
  · rw [if_pos h1, if_neg (fun h => h.2.1 hq), if_pos ⟨h1.1, hq, h1.2⟩, zero_add]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg (fun h => h1 ⟨h.1, h.2.2⟩), add_zero]
  · rw [if_pos h1, if_pos ⟨h1.1, hq, h1.2⟩, if_neg (fun h => hq h.2.1), add_zero]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg (fun h => h1 ⟨h.1, h.2.2⟩), add_zero]

lemma T3_add (X : ℕ) (z U V : ℝ) (F₁ F₂ : ℕ → ℝ) :
    T3 X z U V (fun n => F₁ n + F₂ n) = T3 X z U V F₁ + T3 X z U V F₂ := by
  unfold T3
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma F148_cop_zero_of_gt {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJX x N k lam W u v) {n : ℕ} (hn : x < (n : ℝ)) :
    F148_cop x N k lam W u v n = 0 := by
  unfold F148_cop
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, _, _, h⟩
  have := (hWJ.2.2 a ha).2.2
  linarith

lemma F148_cop_zero_of_lt_max {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJX x N k lam W u v) {n : ℕ}
    (hn : (n : ℝ) < max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ))) :
    F148_cop x N k lam W u v n = 0 := by
  unfold F148_cop
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, _, h, _⟩
  have := (hWJ.2.2 a ha).1
  linarith

lemma F148_div_zero_of_gt {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJX x N k lam W u v) {n : ℕ} (hn : x < (n : ℝ)) :
    F148_div x N k lam W u v n = 0 := by
  unfold F148_div
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_, _, _, _, h⟩
  have := (hWJ.2.2 a ha).2.2
  linarith

lemma F148_cop_zero_of_not_coprime {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {W : ℝ → ℝ} {u v : ℕ → ℝ} {n : ℕ} (hnc : ¬ Nat.Coprime n N.natAbs) :
    F148_cop x N k lam W u v n = 0 := by
  unfold F148_cop
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  have ha_cop : Nat.Coprime a N.natAbs :=
    (inAX_bounds hF hB hL ((mem_AsetX_iff hF hB hL).mp ha)).2.2.1
  refine Finset.sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨hqpr, hqnd, heq, _, _⟩
  apply hnc
  apply Nat.coprime_of_dvd
  intro p hp hpn hpN
  have hpZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
  have hpNZ : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
  have hpaqZ : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := by
    rw [heq]; exact dvd_sub hpZ hpNZ
  have hpaq : p ∣ a * q := by
    have : (p : ℤ) ∣ ((a * q : ℕ) : ℤ) := by push_cast; exact hpaqZ
    exact Int.natCast_dvd_natCast.mp this
  rcases hp.dvd_mul.mp hpaq with hpa | hpq
  · exact hp.one_lt.ne' (Nat.dvd_one.mp (ha_cop ▸ Nat.dvd_gcd hpa hpN))
  · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpq
    exact hqnd (this ▸ hpN)

lemma sum_q_cop_eq (x : ℝ) (N : ℤ) (a n : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (hnx : u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → (n : ℝ) ≤ x) :
    (∑ q ∈ rng x N,
      if (Nat.Prime q ∧ ¬ (q ∣ N.natAbs) ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
          u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) =
    if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a then
      (if Nat.Prime (((n : ℤ) - N).toNat / a) ∧ ¬ ((((n : ℤ) - N).toNat / a) ∣ N.natAbs)
       then W ((((n : ℤ) - N).toNat / a : ℕ) : ℝ) else 0)
    else 0 := by
  classical
  let W' : ℝ → ℝ := fun t => if ¬ (Nat.floor t ∣ N.natAbs) then W t else 0
  have hW' : ∀ q : ℕ, (if Nat.Prime q ∧ ¬ (q ∣ N.natAbs) ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
      u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a then W (q : ℝ) else 0) =
      (if Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
       then W' (q : ℝ) else 0) := by
    intro q
    simp only [W', Nat.floor_natCast]
    by_cases hnd : ¬ (q ∣ N.natAbs) <;> by_cases h1 : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
    · rw [if_pos ⟨h1.1, hnd, h1.2⟩, if_pos h1, if_pos hnd]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]
    · rw [if_neg (fun h => hnd h.2.1), if_pos h1, if_neg hnd]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]
  rw [Finset.sum_congr rfl fun q _ => hW' q]
  rw [sum_q_eq a n ha hnx]
  simp only [W', Nat.floor_natCast]
  split_ifs <;> simp_all

lemma F148_cop_cplx {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJX x N k lam W u v) (n : ℕ) :
    ((F148_cop x N k lam W u v n : ℝ) : ℂ) = (1 / (VmassX x N k lam : ℂ)) *
      ∑ a' ∈ (AsetX x N k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
          a' ∣ ((n : ℤ) - N).toNat ∧ u a' ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a'),
        cPX N W (((n : ℤ) - N).toNat / a') := by
  classical
  unfold F148_cop
  rw [Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [← Complex.ofReal_sum, sum_q_cop_eq x N a n ha1 W u v (fun _ h => le_trans h (hWJ.2.2 a ha).2.2)]
  unfold cPX
  split_ifs <;> simp

lemma double_le2 (c₁ c₂ A : ℝ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA : 1 ≤ A) (I : ℕ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range I,
      (if (c₁ * 2 ^ i) * (c₂ * 2 ^ j) ≤ A then (c₁ * 2 ^ i) * (c₂ * 2 ^ j) else 0) ≤
      2 * A * (2 * Real.log A + 1) := by
  classical
  have hinner : ∀ i, ∑ j ∈ Finset.range I,
      (if (c₁ * 2 ^ i) * (c₂ * 2 ^ j) ≤ A then (c₁ * 2 ^ i) * (c₂ * 2 ^ j) else 0) ≤
      if (2 : ℝ) ^ i ≤ A then 2 * A else 0 := by
    intro i
    split_ifs with hi
    · have := geom_le (c₁ * 2 ^ i * c₂) A (by positivity) (by linarith) I
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show c₁ * 2 ^ i * (c₂ * 2 ^ j) = c₁ * 2 ^ i * c₂ * 2 ^ j by ring]
    · refine le_of_eq (Finset.sum_eq_zero fun j _ => if_neg ?_)
      intro h
      apply hi
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) < 2 ^ i := by positivity
      have h3 : 1 ≤ c₂ * 2 ^ j := by nlinarith
      have h4 : (2 : ℝ) ^ i ≤ c₁ * 2 ^ i := by nlinarith
      have h5 : c₁ * 2 ^ i ≤ (c₁ * 2 ^ i) * (c₂ * 2 ^ j) :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
  calc _ ≤ ∑ i ∈ Finset.range I, (if (2 : ℝ) ^ i ≤ A then 2 * A else 0) :=
        Finset.sum_le_sum fun i _ => hinner i
    _ = (((Finset.range I).filter (fun i => (2 : ℝ) ^ i ≤ A)).card : ℝ) * (2 * A) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log A + 1) * (2 * A) :=
        mul_le_mul_of_nonneg_right (count_le A hA I) (by linarith)
    _ = 2 * A * (2 * Real.log A + 1) := by ring

lemma block_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {W : ℝ → ℝ} {u v : ℕ → ℝ} (hx0 : 0 ≤ x) (hWJ : WJX x N k lam W u v)
    {z V₀ L C : ℝ} (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b,
      (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        betaR x N z V₀ L C M₂ n * (1 / (VmassX x N k lam : ℂ)) *
          ∑ a' ∈ (AsetX x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v a'),
            cPX N W ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV V₀ r * Rz z r * F148_cop x N k lam W u v (d * r) : ℝ) : ℂ) := by
  classical
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV V₀ r * Rz z r * F148_cop x N k lam W u v (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV V₀ n * Rz z n * F148_cop x N k lam W u v (m * n)) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hν : (if m = 1 ∨ z < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
    unfold nuz Rz
    split_ifs <;> simp
  rw [hν, mul_assoc]
  congr 1
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
  by_cases hcop : Nat.Coprime m N.natAbs ∧ Nat.Coprime n N.natAbs
  · rw [if_pos hcop.1, one_mul, if_pos hcop.2]
    by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
    · have hb : betaR x N z V₀ L C M₂ n = ((L ^ (C - 1) * cV V₀ n : ℝ) : ℂ) := by
        unfold betaR; rw [if_pos ⟨hn1, hn2, hcop.2, hr.1, hr.2⟩]
      have hRz : Rz z n = 1 := by unfold Rz; rw [if_pos hr.1]
      rw [hb, hRz, mul_assoc, ← F148_cop_cplx hWJ (m * n)]
      push_cast; ring
    · have hb : betaR x N z V₀ L C M₂ n = 0 := by
        unfold betaR; rw [if_neg]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hR0 : cV V₀ n * Rz z n * F148_cop x N k lam W u v (m * n) = 0 := by
        by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
        · have hgt : Nat.floor x < n := by by_contra h; exact hr ⟨hro, by omega⟩
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
          have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_mul_of_pos_left n hm1
          rw [F148_cop_zero_of_gt hWJ (lt_of_lt_of_le hxn hmn), mul_zero]
        · have : Rz z n = 0 := by unfold Rz; rw [if_neg hro]
          rw [this, mul_zero, zero_mul]
      rw [hR0, mul_zero, Complex.ofReal_zero, hb, zero_mul, zero_mul]
  · have hnc : ¬ Nat.Coprime (m * n) N.natAbs := fun h =>
      hcop (Nat.coprime_mul_iff_left.mp h)
    have hF0 : F148_cop x N k lam W u v (m * n) = 0 :=
      F148_cop_zero_of_not_coprime hF hB hL hnc
    rw [hF0, mul_zero, mul_zero, Complex.ofReal_zero]
    by_cases hmcop : Nat.Coprime m N.natAbs
    · have hncn : ¬ Nat.Coprime n N.natAbs := fun hn' => hcop ⟨hmcop, hn'⟩
      rw [if_pos hmcop, one_mul, if_neg hncn]
    · rw [if_neg hmcop, zero_mul]

lemma T3_F148_div_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ z U₀ V₀ Cτ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hx3 : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    (hCτ : 0 < Cτ) (hτ : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 24 : ℝ))
    {W : ℝ → ℝ} {u v : ℕ → ℝ} (hWJ : WJX x N k lam W u v) :
    |T3 (Nat.floor x) z U₀ V₀ (F148_div x N k lam W u v)| ≤
      2 * Cτ * Real.log x ^ 2 * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) * x ^ (1 / 24 : ℝ) := by
  classical
  have hx0 : 0 < x := by linarith
  have hL1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < Real.log x := by linarith
  set X := Nat.floor x with hX
  set F := F148_div x N k lam W u v with hFdef
  have hF0 : ∀ n, 0 ≤ F n := by
    intro n
    unfold F F148_div
    have hV0 : 0 ≤ VmassX x N k lam := VmassX_nonneg x N k lam
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun q _ => ?_)
    split_ifs
    · exact (hWJ.1 _).1
    · exact le_rfl
  have hFsupp : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X := by
    intro n hn
    unfold F F148_div at hn
    have hsum : ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
        (if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
            u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) ≠ 0 := by
      intro h; apply hn; rw [h, mul_zero]
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases hc : Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
        u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a
    · obtain ⟨hu, _, hv⟩ := hWJ.2.2 a ha
      have hpos : (0 : ℝ) < (n : ℝ) := by
        have h1 : 4 * x ^ (3 / 4 : ℝ) ≤ u a := le_trans (le_max_left _ _) hu
        have h2 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
        linarith [hc.2.2.2.1]
      exact ⟨by exact_mod_cast hpos, Nat.le_floor (hc.2.2.2.2.trans hv)⟩
    · rw [if_neg hc] at hq; exact absurd rfl hq
  -- Rewrite T3 as a sum over n ∈ Icc 1 X
  have hT3_rew : T3 X z U₀ V₀ F =
      ∑ d ∈ Finset.Icc 1 X, ∑ r ∈ Finset.Icc 1 X,
        (if U₀ < (d : ℝ) ∧ V₀ < (r : ℝ) then nuz z d * cV V₀ r * Rz z r else 0) * F (d * r) := by
    unfold T3
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
    by_cases hd : U₀ < (d : ℝ)
    · rw [if_pos hd]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : V₀ < (r : ℝ)
      · rw [if_pos hr, if_pos ⟨hd, hr⟩]
      · rw [if_neg hr, if_neg (fun h => hr h.2), zero_mul]
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (fun h => hd h.1), zero_mul]
  rw [hT3_rew, sum_sum_mul_eq_sum_antidiag X X X _ F hFsupp]
  -- Bound the divisor coefficient for each n ∈ Icc 1 X
  have hcoeff : ∀ n ∈ Finset.Icc 1 X,
      |∑ p ∈ n.divisorsAntidiagonal,
        (if p.1 ≤ X ∧ p.2 ≤ X then
          if U₀ < (p.1 : ℝ) ∧ V₀ < (p.2 : ℝ) then nuz z p.1 * cV V₀ p.2 * Rz z p.2 else 0
        else 0)| ≤ Cτ * x ^ (1 / 24 : ℝ) * Real.log x := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnX).trans (Nat.floor_le hx0.le)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ p ∈ n.divisorsAntidiagonal,
        |if p.1 ≤ X ∧ p.2 ≤ X then
          if U₀ < (p.1 : ℝ) ∧ V₀ < (p.2 : ℝ) then nuz z p.1 * cV V₀ p.2 * Rz z p.2 else 0
        else 0| ≤ Real.log x := by
      intro p hp
      split_ifs with h1 h2
      · have hp2_le : p.2 ≤ X := h1.2
        have hp2_pos : 1 ≤ p.2 := by
          have := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
          · rw [h0, mul_zero] at this; omega
          · exact hpos
        have h1 : |nuz z p.1| ≤ 1 := by
          unfold nuz Rz
          split_ifs
          · rw [mul_one]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          · simp
        have h2 : |cV V₀ p.2| ≤ Real.log x := by
          rw [abs_of_nonneg (cV_nonneg V₀ p.2)]
          exact (cV_le_log V₀ p.2).trans (Real.log_le_log (by exact_mod_cast hp2_pos)
            ((Nat.cast_le.mpr hp2_le).trans (Nat.floor_le hx0.le)))
        have h3 : |Rz z p.2| ≤ 1 := by unfold Rz; split_ifs <;> norm_num
        rw [abs_mul, abs_mul]
        calc |nuz z p.1| * |cV V₀ p.2| * |Rz z p.2|
            ≤ 1 * Real.log x * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3
              (abs_nonneg _) (by positivity)
          _ = Real.log x := by ring
      · simp [hLpos.le]
      · simp [hLpos.le]
    calc ∑ p ∈ n.divisorsAntidiagonal, _
        ≤ ∑ _p ∈ n.divisorsAntidiagonal, Real.log x := Finset.sum_le_sum hterm
      _ = (n.divisorsAntidiagonal.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.divisors.card : ℝ) * Real.log x := by
          refine mul_le_mul_of_nonneg_right ?_ hLpos.le
          have hcard : n.divisorsAntidiagonal.card ≤ n.divisors.card := by
            refine Finset.card_le_card_of_injOn Prod.fst
              (fun p hp => Nat.mem_divisors.mpr ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩,
                (Nat.mem_divisorsAntidiagonal.mp hp).2⟩)
              (fun p hp q hq heq => ?_)
            have hp1 := (Nat.mem_divisorsAntidiagonal.mp hp).1
            have hq1 := (Nat.mem_divisorsAntidiagonal.mp hq).1
            have hne := (Nat.mem_divisorsAntidiagonal.mp hp).2
            have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => by
              rw [h0, zero_mul] at hp1; exact hne hp1.symm
            exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp_pos (hp1.trans (heq ▸ hq1).symm))
          exact_mod_cast hcard
      _ ≤ (Cτ * (n : ℝ) ^ (1 / 24 : ℝ)) * Real.log x :=
          mul_le_mul_of_nonneg_right (hτ n) hLpos.le
      _ ≤ (Cτ * x ^ (1 / 24 : ℝ)) * Real.log x := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCτ.le) hLpos.le
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by norm_num)
  -- Bound ∑_{n ∈ Icc 1 X} F148_div n
  have hsumF : ∑ n ∈ Finset.Icc 1 X, F n ≤
      2 * Real.log x * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) := by
    have hV0 : 0 ≤ VmassX x N k lam := VmassX_nonneg x N k lam
    have hinvV : 1 / VmassX x N k lam = ‖(1 / (VmassX x N k lam : ℂ))‖ := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    have hcard_pf : (N.natAbs.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
      have h2pow : 2 ^ N.natAbs.primeFactors.card ≤ N.natAbs := by
        have hprod : ∏ p ∈ N.natAbs.primeFactors, p ∣ N.natAbs := Nat.prod_primeFactors_dvd N.natAbs
        have hle1 : ∏ p ∈ N.natAbs.primeFactors, p ≤ N.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hprod
        have hle2 : 2 ^ N.natAbs.primeFactors.card ≤ ∏ p ∈ N.natAbs.primeFactors, p := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        exact hle2.trans hle1
      have h2r : (2 : ℝ) ^ N.natAbs.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) hNx
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ N.natAbs.primeFactors.card) h2r
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) N.natAbs.primeFactors.card]
    have hswap : ∑ n ∈ Finset.Icc 1 X, F n =
        (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N, ∑ n ∈ Finset.Icc 1 X,
          (if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
              u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) := by
      unfold F F148_div
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ a ∈ AsetX x N k lam, ∀ q ∈ rng x N,
        ∑ n ∈ Finset.Icc 1 X,
          (if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
              u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) ≤
          if q ∈ N.natAbs.primeFactors then (1 : ℝ) else 0 := by
      intro a _ q _
      by_cases hqp : q ∈ N.natAbs.primeFactors
      · rw [if_pos hqp]
        set S : Finset ℕ := (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Prime q ∧ q ∣ N.natAbs ∧
          ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) with hS
        have hone : S.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro n₁ h₁ n₂ h₂
          have e1 := (Finset.mem_filter.mp h₁).2.2.2.1
          have e2 := (Finset.mem_filter.mp h₂).2.2.2.1
          have : (n₁ : ℤ) = (n₂ : ℤ) := by linarith
          exact_mod_cast this
        rw [show (∑ n ∈ Finset.Icc 1 X,
            if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
                u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) =
            ∑ _n ∈ S, W (q : ℝ) from by rw [hS, Finset.sum_filter]]
        calc ∑ _n ∈ S, W (q : ℝ) ≤ S.card • (1 : ℝ) :=
              Finset.sum_le_card_nsmul _ _ _ fun _ _ => (hWJ.1 _).2
          _ ≤ 1 := by rw [nsmul_eq_mul, mul_one]; exact_mod_cast hone
      · rw [if_neg hqp]
        refine le_of_eq (Finset.sum_eq_zero fun n _ => if_neg ?_)
        rintro ⟨hpr, hdvd, _⟩
        exact hqp (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hN⟩)
    have hsum_q : ∀ a ∈ AsetX x N k lam,
        ∑ q ∈ rng x N, ∑ n ∈ Finset.Icc 1 X,
          (if (Nat.Prime q ∧ q ∣ N.natAbs ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
              u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) ≤
          (N.natAbs.primeFactors.card : ℝ) := by
      intro a ha
      calc _ ≤ ∑ q ∈ rng x N, (if q ∈ N.natAbs.primeFactors then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun q hq => hinner a ha q hq
        _ = (((rng x N).filter (fun q => q ∈ N.natAbs.primeFactors)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (N.natAbs.primeFactors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun q hq => (Finset.mem_filter.mp hq).2)
    have hW2 := inv_VX_card_le (N := N) hF hB hL1
    have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF.2.1 (by positivity))
    calc (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N, ∑ n ∈ Finset.Icc 1 X, _
        ≤ (1 / VmassX x N k lam) * ∑ _a ∈ AsetX x N k lam, (N.natAbs.primeFactors.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum_q) (by positivity)
      _ = (N.natAbs.primeFactors.card : ℝ) *
            (‖(1 / (VmassX x N k lam : ℂ))‖ * ((AsetX x N k lam).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hinvV]; ring
      _ ≤ (2 * Real.log x) * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) :=
          mul_le_mul hcard_pf (hW2.trans hexpk) (by positivity) (by positivity)
  calc |∑ n ∈ Finset.Icc 1 X, F n * _|
      ≤ ∑ n ∈ Finset.Icc 1 X, |F n * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 X, F n * (Cτ * x ^ (1 / 24 : ℝ) * Real.log x) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_of_nonneg (hF0 n)]
        exact mul_le_mul_of_nonneg_left (hcoeff n hn) (hF0 n)
    _ = (∑ n ∈ Finset.Icc 1 X, F n) * (Cτ * x ^ (1 / 24 : ℝ) * Real.log x) := by
        rw [← Finset.sum_mul]
    _ ≤ (2 * Real.log x * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂)) *
          (Cτ * x ^ (1 / 24 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_right hsumF (by positivity)
    _ = 2 * Cτ * Real.log x ^ 2 * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) * x ^ (1 / 24 : ℝ) := by
        ring

set_option maxHeartbeats 4000000 in
/-- Type II estimate `TypeIIPartXStmt` proved from `Cor147SigmaXStmt`. -/
theorem typeIIPartX_of_cor147 (hCor : Cor147SigmaXStmt) : TypeIIPartXStmt := by
  classical
  intro θ₂ ζ ι ϱ C E k hP
  have ⟨hθ, hθ2, hθζ, hζ1, hζ56, hι, hϱ1, hϱ2, hC, hE, _, hF0, hk, hιk⟩ := hP
  have hpf := paramHypX_facts hP
  have hB0 : 0 < B0parX C E ζ ζ ι ϱ k := by linarith [hpf.2.2.2.2.2.2.2.2.2]
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hCor θ₂ ζ ι ϱ C E ζ k hP
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large_unif (ζ := ζ) (k := k) hθ (by linarith) hθζ hk
  obtain ⟨x₂, _, hsig'⟩ := sigma_primes
  obtain ⟨Cτ, hCτ, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 24) (by norm_num)
  set Pexp : ℝ := max 0 (1 / 2 + C + E / 2) + 2 with hPexp
  obtain ⟨L_div, hL_div⟩ := ev_bounds 1 Pexp (23 / 24 : ℝ) θ₂ ζ (max (2 * Cτ) 200) (4 * (k : ℝ))
    zero_le_one (by norm_num) hθ hθζ (by linarith) (by positivity)
  set x₃ : ℝ := Real.exp (max L_div (Real.exp 1)) with hx₃def
  refine ⟨18 * C₀ + 1, by positivity, max (max x₀ x₁) (max x₂ x₃),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _⟩ := hx₁' x hxx₁
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hx1 : 1 ≤ x := by linarith
  set L := Real.log x with hLdef
  have hLge : max L_div (Real.exp 1) ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hL_div' : L_div ≤ L := le_trans (le_max_left _ _) hLge
  have hLe1 : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLge
  obtain ⟨_, hCτL, _, _, hdiv_exp⟩ := hL_div L hL_div'
  have hL200 : 200 ≤ L := le_trans (le_max_right _ _) hCτL
  have h2CτL : 2 * Cτ ≤ L := le_trans (le_max_left _ _) hCτL
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hLe1
  intro N hN _hNe hNx1000 hnb lam hFam W u v hWJ
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  set S := Sbound k lam with hSdef
  have hScl : Scl71 k lam = S := rfl
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFam hB0 hL1).le
      (lam_one_le hFam hB0 hL1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hS3 : 3 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  have hS0 : 0 ≤ S := by linarith
  set z := Real.exp (L ^ ζ) with hzdef
  set U₀ : ℝ := x ^ (3 / 50 : ℝ) with hU₀
  set V₀ : ℝ := x ^ (2 / 5 : ℝ) with hV₀
  set X := Nat.floor x with hX
  -- Split F148 = F148_cop + F148_div
  have hT3_split : T3 X z U₀ V₀ (F148 x N k lam W u v) =
      T3 X z U₀ V₀ (F148_cop x N k lam W u v) + T3 X z U₀ V₀ (F148_div x N k lam W u v) := by
    rw [← T3_add]
    congr 1; funext n; exact F148_split x N k lam W u v n
  rw [hT3_split]
  -- Part A: bound on T3(F148_div)
  have hDiv : |T3 X z U₀ V₀ (F148_div x N k lam W u v)| ≤
      1 * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
    have h1 := T3_F148_div_le (z := z) (U₀ := U₀) (V₀ := V₀) hFam hB0 hx3 hN hNx hCτ hτ hWJ
    have hLP : 2 * Cτ * L ^ 2 ≤ 6 * L ^ (Pexp + 1) * L ^ (3 / 2 - C - E / 2) := by
      have hPge : 2 - (3 / 2 - C - E / 2) ≤ Pexp := by
        rw [hPexp]; linarith [le_max_right (0 : ℝ) (1 / 2 + C + E / 2)]
      have hpow : L ^ (3 : ℝ) ≤ L ^ (Pexp + 1 + (3 / 2 - C - E / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
      have h3eq : L * L ^ 2 = L ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [mul_assoc (6 : ℝ), ← Real.rpow_add hLpos]
      calc 2 * Cτ * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right h2CτL (sq_nonneg L)
        _ = L ^ (3 : ℝ) := h3eq
        _ ≤ L ^ (Pexp + 1 + (3 / 2 - C - E / 2)) := hpow
        _ ≤ 6 * L ^ (Pexp + 1 + (3 / 2 - C - E / 2)) := by
            have : 0 ≤ L ^ (Pexp + 1 + (3 / 2 - C - E / 2)) := Real.rpow_nonneg hLpos.le _
            linarith
    have hxe : Real.exp ((23 / 24 : ℝ) * L) * x ^ (1 / 24 : ℝ) = x := by
      have e1 : Real.exp ((23 / 24 : ℝ) * L) = x ^ (23 / 24 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos, hLdef, mul_comm]
      rw [e1, ← Real.rpow_add hxpos]; norm_num
    have h2 : 2 * Cτ * L ^ 2 * Real.exp (4 * (k : ℝ) * L ^ θ₂) * x ^ (1 / 24 : ℝ) ≤
        x * L ^ (3 / 2 - C - E / 2) := by
      calc 2 * Cτ * L ^ 2 * Real.exp (4 * (k : ℝ) * L ^ θ₂) * x ^ (1 / 24 : ℝ)
          ≤ (6 * L ^ (Pexp + 1) * L ^ (3 / 2 - C - E / 2)) *
              Real.exp (4 * (k : ℝ) * L ^ θ₂) * x ^ (1 / 24 : ℝ) := by
            have hstep := mul_le_mul_of_nonneg_right hLP (Real.exp_pos (4 * (k : ℝ) * L ^ θ₂)).le
            exact mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hxpos.le (1 / 24 : ℝ))
        _ = (6 * L ^ (Pexp + 1) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) *
              x ^ (1 / 24 : ℝ) * L ^ (3 / 2 - C - E / 2) := by ring
        _ ≤ Real.exp ((23 / 24 : ℝ) * L) * x ^ (1 / 24 : ℝ) * L ^ (3 / 2 - C - E / 2) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiv_exp (Real.rpow_nonneg hxpos.le _))
              (Real.rpow_nonneg hLpos.le _)
        _ = x * L ^ (3 / 2 - C - E / 2) := by rw [hxe]
    have hnn : 0 ≤ x * L ^ (3 / 2 - C - E / 2) := mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _)
    have h3 : x * L ^ (3 / 2 - C - E / 2) ≤ Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
      have hSL : 1 ≤ Scl71 k lam * Real.log L := by rw [hScl]; nlinarith
      calc x * L ^ (3 / 2 - C - E / 2) = 1 * (x * L ^ (3 / 2 - C - E / 2)) := (one_mul _).symm
        _ ≤ (Scl71 k lam * Real.log L) * (x * L ^ (3 / 2 - C - E / 2)) :=
            mul_le_mul_of_nonneg_right hSL hnn
        _ = Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by ring
    linarith
  -- Part B: bound on T3(F148_cop)
  have hCop : |T3 X z U₀ V₀ (F148_cop x N k lam W u v)| ≤
      18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
    set M0₁ := Nat.floor U₀ with hM0₁
    set M0₂ := Nat.floor V₀ with hM0₂
    have hx100 : 2 ≤ x ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (L * (1 / 100))
      linarith
    have hM0₁R : x ^ (1 / 20 : ℝ) ≤ (M0₁ : ℝ) := by
      have e : U₀ = x ^ (1 / 20 : ℝ) * x ^ (1 / 100 : ℝ) := by
        rw [hU₀, ← Real.rpow_add hxpos]; norm_num
      have h1 : 1 ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hfl := Nat.sub_one_lt_floor U₀
      have : 2 * x ^ (1 / 20 : ℝ) ≤ U₀ := by
        rw [e]; have := mul_le_mul_of_nonneg_left hx100 (by positivity : (0 : ℝ) ≤ x ^ (1 / 20 : ℝ))
        linarith
      linarith
    have hM0₂R : x ^ (39 / 100 : ℝ) ≤ (M0₂ : ℝ) := by
      have e : V₀ = x ^ (39 / 100 : ℝ) * x ^ (1 / 100 : ℝ) := by
        rw [hV₀, ← Real.rpow_add hxpos]; norm_num
      have h1 : 1 ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hfl := Nat.sub_one_lt_floor V₀
      have : 2 * x ^ (39 / 100 : ℝ) ≤ V₀ := by
        rw [e]; have := mul_le_mul_of_nonneg_left hx100 (by positivity : (0 : ℝ) ≤ x ^ (39 / 100 : ℝ))
        linarith
      linarith
    have hM0₁1 : 1 ≤ M0₁ := by
      have : (1 : ℝ) ≤ (M0₁ : ℝ) := (Real.one_le_rpow hx1 (by norm_num)).trans hM0₁R
      exact_mod_cast this
    have hM0₂1 : 1 ≤ M0₂ := by
      have : (1 : ℝ) ≤ (M0₂ : ℝ) := (Real.one_le_rpow hx1 (by norm_num)).trans hM0₂R
      exact_mod_cast this
    have hXI₁ : X ≤ M0₁ * 2 ^ X :=
      le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
    have hXI₂ : X ≤ M0₂ * 2 ^ X :=
      le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
    set Fc := F148_cop x N k lam W u v with hFcdef
    have hfil₁ : (Finset.Icc 1 X).filter (fun d : ℕ => U₀ < (d : ℝ)) = Finset.Ioc M0₁ X := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [show U₀ < (d : ℝ) ↔ M0₁ < d from (Nat.floor_lt (by positivity)).symm]; omega
    have hfil₂ : (Finset.Icc 1 X).filter (fun r : ℕ => V₀ < (r : ℝ)) = Finset.Ioc M0₂ X := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [show V₀ < (r : ℝ) ↔ M0₂ < r from (Nat.floor_lt (by positivity)).symm]; omega
    have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
        nuz z d * cV V₀ r * Rz z r * Fc (d * r) = 0 := by
      intro d r hd hr h
      rw [hFcdef, F148_cop_zero_of_gt hWJ (prod_gt hxpos.le hX hd hr h), mul_zero]
    have hT3_dy : T3 X z U₀ V₀ Fc = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0₁ * 2 ^ i) (2 * (M0₁ * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0₂ * 2 ^ j) (2 * (M0₂ * 2 ^ j)),
            nuz z d * cV V₀ r * Rz z r * Fc (d * r) := by
      unfold T3
      rw [hfil₁, hfil₂]
      have hsub₁ : Finset.Ioc M0₁ X ⊆ Finset.Ioc M0₁ (M0₁ * 2 ^ X) :=
        Finset.Ioc_subset_Ioc_right hXI₁
      have hsub₂ : Finset.Ioc M0₂ X ⊆ Finset.Ioc M0₂ (M0₂ * 2 ^ X) :=
        Finset.Ioc_subset_Ioc_right hXI₂
      have e1 : ∑ d ∈ Finset.Ioc M0₁ X, ∑ r ∈ Finset.Ioc M0₂ X,
            nuz z d * cV V₀ r * Rz z r * Fc (d * r) =
          ∑ d ∈ Finset.Ioc M0₁ (M0₁ * 2 ^ X), ∑ r ∈ Finset.Ioc M0₂ (M0₂ * 2 ^ X),
            nuz z d * cV V₀ r * Rz z r * Fc (d * r) := by
        rw [Finset.sum_subset hsub₁]
        · refine Finset.sum_congr rfl fun d hd => ?_
          refine Finset.sum_subset hsub₂ fun r hr hnr => ?_
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
          have : X < r := by
            by_contra h
            exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
          exact hzero d r hd1 hr1 (Or.inr this)
        · intro d hd hnd
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have : X < d := by
            by_contra h
            exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
          exact hzero d r hd1 hr1 (Or.inl this)
      rw [e1, dyadic_sum M0₁ _ X]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hin : ∀ d, ∑ r ∈ Finset.Ioc M0₂ (M0₂ * 2 ^ X),
            nuz z d * cV V₀ r * Rz z r * Fc (d * r) =
          ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0₂ * 2 ^ j) (2 * (M0₂ * 2 ^ j)),
            nuz z d * cV V₀ r * Rz z r * Fc (d * r) :=
        fun d => dyadic_sum M0₂ (fun r => nuz z d * cV V₀ r * Rz z r * Fc (d * r)) X
      simp only [hin]
      exact Finset.sum_comm
    set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0₁ * 2 ^ i) (2 * (M0₁ * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0₂ * 2 ^ j) (2 * (M0₂ * 2 ^ j)),
            nuz z d * cV V₀ r * Rz z r * Fc (d * r)| ≤
        Kc * (if ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) ≤ x
          then ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) else 0) := by
      intro i j
      set M₁ := M0₁ * 2 ^ i with hM₁
      set M₂ := M0₂ * 2 ^ j with hM₂
      have hM₁R : ((M₁ : ℕ) : ℝ) = (M0₁ : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
      have hM₂R : ((M₂ : ℕ) : ℝ) = (M0₂ : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
      rw [← hM₁R, ← hM₂R]
      have hM₁ge : (M0₁ : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0₁ i
      have hM₂ge : (M0₂ : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0₂ j
      have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
          (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
            ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
      by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
      swap
      · rw [if_neg hbig, mul_zero]
        refine le_of_eq ?_
        rw [abs_eq_zero]
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
        rw [hFcdef, F148_cop_zero_of_gt hWJ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
      rw [if_pos hbig]
      by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
      swap
      · refine le_trans (le_of_eq ?_) (by positivity)
        rw [abs_eq_zero]
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
        have hlt : ((d * r : ℕ) : ℝ) < max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) :=
          lt_of_lt_of_le (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]) (le_max_left _ _)
        rw [hFcdef, F148_cop_zero_of_lt_max hWJ hlt, mul_zero]
      by_cases hNX : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250
      swap
      · refine le_trans (le_of_eq ?_) (by positivity)
        rw [abs_eq_zero]
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
        have hlt : ((d * r : ℕ) : ℝ) < max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) :=
          lt_of_lt_of_le (by linarith [(hbox d hd r hr).2, not_le.mp hNX]) (le_max_right _ _)
        rw [hFcdef, F148_cop_zero_of_lt_max hWJ hlt, mul_zero]
      have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
      have huav : ∀ a' ∈ AsetX x N k lam, 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x := by
        intro a' ha'
        obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha'
        have h1' : 4 * x ^ (3 / 4 : ℝ) ≤ u a' := le_trans (le_max_left _ _) h1
        exact ⟨by linarith, h2, by linarith⟩
      have hβ : ∀ n, ‖betaR x N z V₀ L C M₂ n‖ ≤ L ^ C := by
        intro n
        unfold betaR
        split_ifs with hn
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have hn1 : 1 ≤ n := by omega
          have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
          have hcv0 := cV_nonneg V₀ n
          have hcv : cV V₀ n ≤ L := le_trans (cV_le_log V₀ n)
            (Real.log_le_log (by exact_mod_cast hn1) hnx)
          have hLC : 0 ≤ L ^ (C - 1) := by positivity
          rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
          calc L ^ (C - 1) * cV V₀ n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
            _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
        · simp; positivity
      have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
          (ζ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z V₀ L C M₂ n = 0 := by
        intro n hn
        unfold betaR
        rw [if_neg]
        intro h
        exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
      have hc : ∀ w, ‖cPX N W w‖ ≤ 1 := by
        intro w; unfold cPX; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
        · simp
      have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
      have hcς : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
          Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖cPX N W q‖ ^ 2) ≤
            2 * L ^ (-(1 / 2 : ℝ)) := by
        intro Q hQ
        have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ
        have hle1 : ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖cPX N W q‖ ^ 2 ≤
            ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          unfold cPX
          by_cases h1 : Nat.Prime q ∧ ¬ (q ∣ N.natAbs)
          · rw [if_pos h1, if_pos h1.1]
          · rw [if_neg h1, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        have hsig := hle1.trans (hsig' x hxx₂ W hWJ.1 Q hQ)
        rw [Real.sqrt_le_iff]
        refine ⟨hς, ?_⟩
        calc (1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖cPX N W q‖ ^ 2
            ≤ (1 / Q) * ((2 * L ^ (-(1 / 2 : ℝ))) ^ 2 * Q) :=
              mul_le_mul_of_nonneg_left hsig (by positivity)
          _ = (2 * L ^ (-(1 / 2 : ℝ))) ^ 2 := by field_simp
      have hb := hmain x hxx₀ N hN hNx hnb lam hFam M₁ M₂
        (hM0₁R.trans hM₁ge) (hM0₂R.trans hM₂ge) hsmall hbig hNX M₁ (2 * M₁) le_rfl le_rfl
        u v huav (betaR x N z V₀ L C M₂) hβ hβs (cPX N W) hc _ hς hcς
      rw [block_eqX hFam hB0 hL1 hxpos.le hWJ M₂ M₁ (2 * M₁), Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
      have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
      have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
          (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
          L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
        have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
          positivity
        calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
              (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
            = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
              (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
          _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
              (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
          _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
              (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
          _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
      have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
      exact le_of_mul_le_mul_left (le_trans hb hR) hLC
    rw [hT3_dy]
    have hsum := double_le2 (M0₁ : ℝ) (M0₂ : ℝ) x (by exact_mod_cast hM0₁1)
      (by exact_mod_cast hM0₂1) hx1 X
    calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          ∑ d ∈ Finset.Ioc (M0₁ * 2 ^ i) (2 * (M0₁ * 2 ^ i)),
            ∑ r ∈ Finset.Ioc (M0₂ * 2 ^ j) (2 * (M0₂ * 2 ^ j)),
              nuz z d * cV V₀ r * Rz z r * Fc (d * r)|
        ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
            (if ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) ≤ x
              then ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) else 0) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
      _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
            (if ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) ≤ x
              then ((M0₁ : ℝ) * 2 ^ i) * ((M0₂ : ℝ) * 2 ^ j) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
      _ ≤ Kc * (6 * x * L) := by
          apply mul_le_mul_of_nonneg_left _ hKc0
          have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
          have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
            rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
          rw [hKc, ← e, hSdef]
          unfold Sbound Scl71
          ring
  calc |T3 X z U₀ V₀ (F148_cop x N k lam W u v) + T3 X z U₀ V₀ (F148_div x N k lam W u v)|
      ≤ |T3 X z U₀ V₀ (F148_cop x N k lam W u v)| + |T3 X z U₀ V₀ (F148_div x N k lam W u v)| :=
        abs_add_le _ _
    _ ≤ (18 * C₀ + 1) * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        linarith

end KcShift148.TypeII
