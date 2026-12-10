import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Defs
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Basic
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.TypeI.B5X
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrD
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Mert

/-!
# Uniform-in-N Type I estimate for Proposition 14.8 (size-x shifts)

Proves `perAX_bound` and `typeIX_bound` for the Vaughan Type I terms
`T₁(U₀) - T₂(U₀, V₀)` with `U₀ = x^(3/50)`, `V₀ = x^(2/5)` (`U₀ V₀ = x^(23/50)`),
uniformly for all even nonzero `N` with `|N| <= x / 1000`, admissible families
`lam`, monotone weights `W : ℝ → [0, 1]`, and intervals
`[u a, v a] ⊆ [max(4 x^(3/4), 1000 |N|), x]`.
-/

namespace KcShift148.TypeI

open Finset
open KcShiftTII KcShiftTII.HA KcShiftP71 KcShiftP71.TypeI
open scoped BigOperators Classical

noncomputable section

/-! ## Objects of Proposition 14.8 -/

/-- The function `F` of Proposition 14.8:
`F(n) = V⁻¹ Σ_(a ∈ AsetX, q prime, a q = n - N, n ∈ J_a) W(q)`. -/
def F148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- The main term of Proposition 14.8. -/
def main148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ AsetX x N k lam, Sa N a * ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- The weight and interval hypotheses of Proposition 14.8. -/
def WJ148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) ∧ (∀ s t : ℝ, s ≤ t → W s ≤ W t) ∧
    (∀ a ∈ AsetX x N k lam,
      max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)

/-! ## Reduction to a per-multiplier sum -/

theorem F148_support {x : ℝ} (hx : 1 ≤ x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJ148 x N k lam W u v) :
    ∀ n, F148 x N k lam W u v n ≠ 0 →
      x ^ (2 / 5 : ℝ) < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn
  unfold F148 at hn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h
    exact hq (if_neg h)
  obtain ⟨hu, _, hv⟩ := hWJ.2.2 a ha
  have hu4 : 4 * x ^ (3 / 4 : ℝ) ≤ u a := le_trans (le_max_left _ _) hu
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (2 / 5 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  refine ⟨by linarith [hc.2.2.1], ?_, Nat.le_floor (by linarith [hc.2.2.2])⟩
  have : (0 : ℝ) < n := by linarith [hc.2.2.1]
  exact_mod_cast this

theorem F148_support_Icc {x : ℝ} (hx : 1 ≤ x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJ148 x N k lam W u v) :
    ∀ n, F148 x N k lam W u v n ≠ 0 → 1 ≤ n ∧ n ≤ Nat.floor x := fun n hn =>
  ⟨(F148_support hx hWJ n hn).2.1, (F148_support hx hWJ n hn).2.2⟩

theorem sum_F148_mul {x : ℝ} (hx : 0 < x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ)
    (u v : ℕ → ℝ) (hWJ : WJ148 x N k lam W u v) (Φ : ℕ → ℝ) :
    ∑ n ∈ Icc 1 (Nat.floor x), F148 x N k lam W u v n * Φ n =
      (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
        Gw N W u v a q * Φ (nq N a q) := by
  unfold F148
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨hu, _, hv⟩ := hWJ.2.2 a ha
  have hu4 : 4 * x ^ (3 / 4 : ℝ) ≤ u a := le_trans (le_max_left _ _) hu
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  unfold Gw nq
  by_cases hG : (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
      (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  · rw [if_pos hG]
    set m : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N) with hm
    have hzpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith [hG.2.1]
    have hzint : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hzpos
      exact_mod_cast this
    have hmZ : (m : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hzint.le
    have hmR : (m : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : ((m : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hmZ]
      push_cast at this
      exact this
    have hmem : m ∈ Icc 1 (Nat.floor x) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_floor (by rw [hmR]; linarith [hG.2.2])⟩
      have : (0 : ℝ) < m := by rw [hmR]; exact hzpos
      exact_mod_cast this
    have hiff : ∀ n : ℕ, (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧
        (n : ℝ) ≤ v a) ↔ n = m := by
      intro n
      constructor
      · rintro ⟨-, h, -⟩
        have : (n : ℤ) = (m : ℤ) := by rw [hmZ]; linarith
        exact_mod_cast this
      · rintro rfl
        refine ⟨hG.1, by rw [hmZ]; ring, by rw [hmR]; exact hG.2.1, by rw [hmR]; exact hG.2.2⟩
    have e : ∀ n ∈ Icc 1 (Nat.floor x),
        (1 / VmassX x N k lam) * (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
          u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) * Φ n =
        if m = n then (1 / VmassX x N k lam) * (W (q : ℝ) * Φ m) else 0 := by
      intro n _
      by_cases hn : n = m
      · subst hn
        rw [if_pos ((hiff _).mpr rfl), if_pos rfl]
        ring
      · rw [if_neg (fun h => hn ((hiff n).mp h)), if_neg (fun h => hn h.symm)]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos hmem]
  · rw [if_neg hG, zero_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    · ring
    · rintro ⟨hq, h, h1, h2⟩
      apply hG
      have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have : ((n : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [h]; ring
        push_cast at this
        exact this
      exact ⟨hq, by rw [← hnR]; exact h1, by rw [← hnR]; exact h2⟩

/-! ## Size-x shift Step 2 and Step 3 (only `z < q`, no `|N| <= z` assumption) -/

/-- No prime `p ≠ q` dividing `a * |N|` divides `a * q + N` when `(a, N) = 1`. -/
lemma not_dvd_of_dvd_aN_of_ne {a q : ℕ} {N : ℤ} (hcop : Nat.Coprime a N.natAbs)
    (hq : q.Prime) {p : ℕ} (hp : p.Prime) (hpq : p ≠ q)
    (hpv : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N) (hpaN : p ∣ a * N.natAbs) : False := by
  rcases (Nat.Prime.dvd_mul hp).mp hpaN with hpa | hpN
  · have h1 : (p : ℤ) ∣ N := by
      have : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) :=
        Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _
      exact (Int.dvd_add_right this).mp hpv
    have h2 : p ∣ N.natAbs := Int.natCast_dvd.mp h1
    have hg := Nat.dvd_gcd hpa h2
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  · have h1 : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
    have h2 : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := (Int.dvd_add_left h1).mp hpv
    have h3 : p ∣ a * q := by exact_mod_cast h2
    rcases (Nat.Prime.dvd_mul hp).mp h3 with hpa | hpq'
    · have hg := Nat.dvd_gcd hpa hpN
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')

/-- Any divisor `1 <= h < q` not coprime to `|N|` cannot divide `v = a q + N`. -/
lemma not_dvd_of_not_coprime {a q v h : ℕ} {N : ℤ} (hcop : Nat.Coprime a N.natAbs)
    (hq : q.Prime) (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N)
    (hh0 : h ≠ 0) (hhq : (h : ℝ) < (q : ℝ)) (hnc : ¬ Nat.Coprime h N.natAbs) : ¬ h ∣ v := by
  intro hdv
  have hne : Nat.gcd h N.natAbs ≠ 1 := hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hph : p ∣ h := dvd_trans hpg (Nat.gcd_dvd_left h N.natAbs)
  have hpN : p ∣ N.natAbs := dvd_trans hpg (Nat.gcd_dvd_right h N.natAbs)
  have hple : (p : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) hph
  have hpq : p ≠ q := by
    intro heq
    subst heq
    linarith
  have hpv : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N := by
    rw [← hv]
    exact Int.natCast_dvd_natCast.mpr (dvd_trans hph hdv)
  exact not_dvd_of_dvd_aN_of_ne hcop hq hp hpq hpv (Dvd.dvd.mul_left hpN a)

/-- Roughness of `v / h` using only `z < q`. -/
lemma Rz_quot_eq_of_lt (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ}
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqz : z < (q : ℝ))
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hhv : h ∣ v)
    (hh : Rz z h = 1) :
    Rz z (v / h) = if Nat.Coprime v (Pia z N a) then 1 else 0 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hhv; exact hv0 hhv
  have hq0 : v / h ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hh0 h0
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hhv) (by omega)
  have hhr := (Rz_eq_one_iff z hh0).mp hh
  have key : (∀ p : ℕ, p.Prime → p ∣ v / h → z < (p : ℝ)) ↔ Nat.Coprime v (Pia z N a) := by
    constructor
    · intro H
      apply Nat.coprime_of_dvd
      intro p hp hpv hpP
      rw [prime_dvd_Pia_iff z hz N a p hp] at hpP
      have hph : ¬ p ∣ h := fun hd => by have := hhr p hp hd; linarith [hpP.1]
      have : p ∣ h * (v / h) := by rw [Nat.mul_div_cancel' hhv]; exact hpv
      rcases (Nat.Prime.dvd_mul hp).mp this with h1 | h1
      · exact hph h1
      · have := H p hp h1; linarith [hpP.1]
    · intro H p hp hpd
      by_contra hpz
      push_neg at hpz
      have hpv : p ∣ v := hpd.trans (Nat.div_dvd_of_dvd hhv)
      have hpq : p ≠ q := by
        intro heq; subst heq; linarith
      have hpaN : ¬ p ∣ a * N.natAbs := by
        intro hd
        apply not_dvd_of_dvd_aN_of_ne hcop hq hp hpq _ hd
        rw [← hv]
        exact_mod_cast hpv
      have hpP : p ∣ Pia z N a := (prime_dvd_Pia_iff z hz N a p hp).mpr ⟨hpz, hpaN⟩
      have hg := Nat.dvd_gcd hpv hpP
      rw [Nat.Coprime.gcd_eq_one H] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  by_cases hc : Nat.Coprime v (Pia z N a)
  · rw [if_pos hc]
    exact (Rz_eq_one_iff z hq0).mpr (key.mpr hc)
  · rw [if_neg hc]
    rcases Rz_eq_zero_or_one z (v / h) with h0 | h1
    · exact h0
    · exact absurd (key.mp ((Rz_eq_one_iff z hq0).mp h1)) hc

/-- Step 2 pointwise using only `z < q`. -/
lemma step2_pointX (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ}
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqz : z < (q : ℝ))
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hh0 : h ≠ 0)
    (hR : Rz z h = 1) (R : ℕ) (ω : ℝ) :
    |(if h ∣ v then ω * Rz z (v / h) else 0) -
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0)| ≤
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) := by
  have hiff : ∀ e ∈ (Pia z N a).divisors, (h * e ∣ v ↔ h ∣ v ∧ e ∣ v) := by
    intro e he
    have hc := coprime_of_rough_of_dvd_Pia z hz N a hh0 hR (Nat.dvd_of_mem_divisors he)
    constructor
    · intro hd
      exact ⟨(Dvd.intro e rfl).trans hd, (Dvd.intro_left h rfl).trans hd⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h1 h2
  by_cases hhv : h ∣ v
  · rw [if_pos hhv, Rz_quot_eq_of_lt z hz hcop hq hqz hv hv0 hhv hR]
    have e1 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0) =
        ω * ∑ e ∈ (Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) := by
      rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card ≤ R <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he] <;> ring
    have e2 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) =
        |ω| * (((Pia z N a).divisors.filter
          (fun e => e ∣ v ∧ e.primeFactors.card = R + 1)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.filter_filter,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card = R + 1 <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he]
    rw [e1, e2, ← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (brun_coprime z N a v R) (abs_nonneg ω)
  · rw [if_neg hhv]
    have hz0 : ∀ e ∈ (Pia z N a).divisors, ¬ h * e ∣ v := fun e he hd =>
      hhv ((hiff e he).mp hd).1
    rw [Finset.sum_eq_zero (fun e he => by
      rw [if_neg (hz0 e (Finset.mem_filter.mp he).1), mul_zero])]
    rw [sub_zero, abs_zero]
    exact Finset.sum_nonneg (fun e _ => by split_ifs <;> simp)

/-- Step 2 summed over `q` and `i` using only `z < q`. -/
lemma step2_sumX (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ)
    (hcop : Nat.Coprime a N.natAbs) (R : ℕ)
    (Q : Finset ℕ) (G : ℕ → ℝ) (n : ℕ → ℕ)
    (hQ : ∀ q ∈ Q, G q ≠ 0 →
      q.Prime ∧ z < (q : ℝ) ∧ ((n q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧ n q ≠ 0)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ (κ i ≠ 0 → Rz z (h i) = 1)) :
    |∑ q ∈ Q, G q * ∑ i ∈ I, κ i * (if h i ∣ n q then ω i (n q) * Rz z (n q / h i) else 0) -
      ∑ q ∈ Q, G q * ∑ i ∈ I, κ i *
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) * (if h i * e ∣ n q then ω i (n q) else 0)| ≤
      ∑ q ∈ Q, |G q| * ∑ i ∈ I, |κ i| *
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
          (if h i * e ∣ n q then |ω i (n q)| else 0) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro q hq
  rw [← mul_sub, abs_mul]
  by_cases hG : G q = 0
  · rw [hG, abs_zero, zero_mul, zero_mul]
  obtain ⟨hqp, hqz, hnq, hn0⟩ := hQ q hq hG
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul]
  by_cases hκ : κ i = 0
  · rw [hκ, abs_zero, zero_mul, zero_mul]
  obtain ⟨hh0, hR⟩ := hI i hi
  exact mul_le_mul_of_nonneg_left
    (step2_pointX z hz hcop hqp hqz hnq hn0 hh0 (hR hκ) R (ω i (n q))) (abs_nonneg _)

/-- Coprimality of `h * e` with `N` when `h` is coprime to `|N|` and `e ∣ Pia z N a`. -/
lemma coprime_N_he_of_cop (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) {h e : ℕ}
    (hhN : Nat.Coprime h N.natAbs) (he : e ∣ Pia z N a) :
    Int.gcd N ((h * e : ℕ) : ℤ) = 1 := by
  have : Nat.Coprime N.natAbs (h * e) := by
    apply Nat.Coprime.mul_right hhN.symm
    apply Nat.coprime_of_dvd
    intro p hp hpN hpe
    have := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2
    exact this (Dvd.dvd.mul_left hpN a)
  unfold Int.gcd
  rw [Int.natAbs_natCast]
  exact this

/-- Steps 2 and 3 for one multiplier, size-x shift version (no `|N| <= z` assumption). -/
lemma gen_step23X (x Y z : ℝ) (hY : 0 ≤ Y) (hz : 0 ≤ z) (N : ℤ) (a : ℕ)
    (ha : 1 ≤ a) (hcop : Nat.Coprime a N.natAbs) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a) (hqz : z < (u a - N) / a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ Nat.Coprime (h i) N.natAbs ∧ (κ i ≠ 0 → Rz z (h i) = 1))
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω i n)
    (hωΩ : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω i n ≤ Ω)
    (hωm : ∀ i ∈ I, ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω i n ≤ ω i n') :
    |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
        (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) -
      (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
        ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ)| ≤
      ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I, |κ i| *
          ∑ e ∈ Deq z N a R, (if h i * e ∣ nq N a q then |ω i (nq N a q)| else 0) +
        ∑ i ∈ I, |κ i| * ∑ e ∈ Dle z N a R, 4 * Ω *
          (ChenCore.maxPrimeAPError Y (h i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
  have ha0 : a ≠ 0 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hQ : ∀ q ∈ rng x N, Gw N W u v a q ≠ 0 → q.Prime ∧ z < (q : ℝ) ∧
      ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧ nq N a q ≠ 0 := by
    intro q _ hG
    unfold Gw at hG
    have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
      by_contra hc; exact hG (if_neg hc)
    have hq1 : (u a - N) / a ≤ q := by
      rw [div_le_iff₀ haR]; linarith [hc.2.1]
    have hqz' : z < (q : ℝ) := lt_of_lt_of_le hqz hq1
    have hpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith [hc.2.1]
    have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hpos
      exact_mod_cast this
    refine ⟨hc.1, hqz', Int.toNat_of_nonneg hposZ.le, ?_⟩
    unfold nq
    omega
  have S2 := step2_sumX z hz N a hcop R (rng x N) (Gw N W u v a) (nq N a) hQ I h κ ω
    (fun i hi => ⟨(hI i hi).1, (hI i hi).2.2⟩)
  set M2 := ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0)
    with hM2
  have hM2' : M2 = ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) := by
    rw [hM2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro q _
    ring
  set M3 := ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ((1 / ((h i * e).totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q))
    with hM3
  have S3 : |M2 - M3| ≤ ∑ i ∈ I, |κ i| * ∑ e ∈ Dle z N a R, 4 * Ω *
      (ChenCore.maxPrimeAPError Y (h i * e) +
        ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
    rw [hM2', hM3, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [← mul_sub, abs_mul]
    by_cases hκ : κ i = 0
    · rw [hκ, abs_zero, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro e he
    rw [← mul_sub, abs_mul]
    have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or e with h0 | h0 | h0 <;> rw [h0] <;> norm_num
    have hR := (hI i hi).2.2 hκ
    have hh0 := (hI i hi).1
    have hhN := (hI i hi).2.1
    have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hm1 : 1 ≤ h i * e := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hh0 (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1).ne')
    have hst := step3_term x Y hY N a ha W hW0 hW1 hWm u v hu hu0 hvx hvY (ω i) Ω hΩ
      (hω0 i hi) (hωΩ i hi) (hωm i hi) (h i * e) hm1
      (coprime_a_he z hz N a ha0 haz hh0 hR hed) (coprime_N_he_of_cop z hz N a hhN hed)
    calc |(ArithmeticFunction.moebius e : ℝ)| *
          |∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) -
            1 / ((h i * e).totient : ℝ) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q)|
        ≤ 1 * (4 * Ω * (ChenCore.maxPrimeAPError Y (h i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ))) :=
          mul_le_mul hμ hst (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hM3' : M3 = (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ) := by
    rw [hM3]
    have ht : ∀ i ∈ I, κ i ≠ 0 → ∀ e ∈ Dle z N a R,
        ((h i * e).totient : ℝ) = ((h i).totient : ℝ) * (e.totient : ℝ) := by
      intro i hi hκ e he
      have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have hc := coprime_of_rough_of_dvd_Pia z hz N a (hI i hi).1 ((hI i hi).2.2 hκ) hed
      rw [Nat.totient_mul hc]
      push_cast
      ring
    set T : ι → ℕ → ℕ → ℝ := fun i e q =>
      (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ) *
        (Gw N W u v a q * (κ i * ω i (nq N a q) / ((h i).totient : ℝ))) with hT
    calc ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
          ((1 / ((h i * e).totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q))
        = ∑ i ∈ I, ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, T i e q := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          simp only [hT]
          by_cases hκ : κ i = 0
          · rw [hκ]; ring
          rw [ht i hi hκ e he]
          ring
      _ = ∑ e ∈ Dle z N a R, ∑ i ∈ I, ∑ q ∈ rng x N, T i e q := Finset.sum_comm
      _ = ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, ∑ i ∈ I, T i e q :=
          Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
      _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          simp only [hT, Finset.mul_sum]
  rw [← hM3']
  calc |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
          (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) - M3|
      ≤ |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
          (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) - M2| +
        |M2 - M3| := abs_sub_le _ _ _
    _ ≤ _ := by exact add_le_add S2 S3

/-! ## Asymmetric cutoff index set `I12UV` and N-coprime filter `I12X` -/

/-- The combined Type I index set for cutoffs `U` and `V`. -/
def I12UV (U V : ℝ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (Icc 1 (Nat.floor U)).disjSum (Icc 1 (Nat.floor U) ×ˢ Icc 1 (Nat.floor V))

/-- The N-coprime subset of `I12UV U V`. -/
def I12X (U V : ℝ) (N : ℤ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (I12UV U V).filter (fun i => Nat.Coprime (hS i) N.natAbs)

lemma hS_ne_zero_I12UV (U V : ℝ) : ∀ i ∈ I12UV U V, hS i ≠ 0 := by
  intro i hi
  unfold I12UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inl]
    omega
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]
    exact Nat.mul_ne_zero (by omega) (by omega)

lemma hS_le_mul_I12UV (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ I12UV U V) : (hS i : ℝ) ≤ U * V := by
  unfold I12UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inl]
    have hd : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    nlinarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]
    push_cast
    have hd : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.1.2) (Nat.floor_le (by linarith))
    have hℓ : (ℓ : ℝ) ≤ V := le_trans (by exact_mod_cast hi.2.2) (Nat.floor_le (by linarith))
    exact mul_le_mul hd hℓ (Nat.cast_nonneg _) (by linarith)

lemma Phi_eq_I12UV (z U V : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Phi z U V n = ∑ i ∈ I12UV U V, κS z i *
      (if hS i ∣ n then ωS i n * Rz z (n / hS i) else 0) := by
  unfold Phi I12UV
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    by_cases hdn : d ∣ n
    · have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [Nat.cast_div hdn (by exact_mod_cast hd0),
          Real.log_div (by exact_mod_cast hn) (by exact_mod_cast hd0)]
      simp only [hS, κS, ωS, Sum.elim_inl, hdn, ite_true]
      rw [hlog]
      ring
    · simp [hS, κS, hdn]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases hdn : d * ℓ ∣ n
    · simp [hS, κS, ωS, hdn]
    · simp [hS, κS, hdn]

lemma Phi_eq_I12X (z U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) {N : ℤ} {a q n : ℕ}
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqUV : U * V < (q : ℝ))
    (hn : (n : ℤ) = (a : ℤ) * (q : ℤ) + N) (hn0 : n ≠ 0) :
    Phi z U V n = ∑ i ∈ I12X U V N, κS z i *
      (if hS i ∣ n then ωS i n * Rz z (n / hS i) else 0) := by
  rw [Phi_eq_I12UV z U V n hn0]
  unfold I12X
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi hni
  have hnc : ¬ Nat.Coprime (hS i) N.natAbs := fun hc => hni (Finset.mem_filter.mpr ⟨hi, hc⟩)
  have hnd : ¬ hS i ∣ n := not_dvd_of_not_coprime hcop hq hn (hS_ne_zero_I12UV U V i hi)
    (lt_of_le_of_lt (hS_le_mul_I12UV U V hU hV hi) hqUV) hnc
  rw [if_neg hnd, mul_zero]

lemma BpX_eq (z U V : ℝ) (N : ℤ) (n : ℕ) :
    ∑ i ∈ I12X U V N, κS z i * ωS i n / ((hS i).totient : ℝ) = BpX z U V N n := by
  unfold BpX I12X I12UV
  rw [Finset.sum_filter, Finset.sum_disjSum, Finset.sum_product,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : Nat.Coprime d N.natAbs
    · have h' : Nat.Coprime (hS (Sum.inl d)) N.natAbs := h
      rw [ite_eq_left h', ite_eq_left h]
      simp only [hS, κS, ωS, Sum.elim_inl]; ring
    · have h' : ¬ Nat.Coprime (hS (Sum.inl d)) N.natAbs := h
      rw [ite_eq_right h', ite_eq_right h]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases h : Nat.Coprime (d * ℓ) N.natAbs
    · have h' : Nat.Coprime (hS (Sum.inr (d, ℓ))) N.natAbs := h
      rw [ite_eq_left h', ite_eq_left h]
      simp only [hS, κS, ωS, Sum.elim_inr]; ring
    · have h' : ¬ Nat.Coprime (hS (Sum.inr (d, ℓ))) N.natAbs := h
      rw [ite_eq_right h', ite_eq_right h]; simp

lemma hS_ne_zero_I12X (U V : ℝ) (N : ℤ) : ∀ i ∈ I12X U V N, hS i ≠ 0 := fun i hi =>
  hS_ne_zero_I12UV U V i (Finset.mem_filter.mp hi).1

lemma hS_coprime_I12X (U V : ℝ) (N : ℤ) : ∀ i ∈ I12X U V N, Nat.Coprime (hS i) N.natAbs :=
  fun _ hi => (Finset.mem_filter.mp hi).2

lemma κS_rough_I12X (z U V : ℝ) (N : ℤ) : ∀ i ∈ I12X U V N, κS z i ≠ 0 → Rz z (hS i) = 1 := by
  intro i _ hκ
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, hS, Sum.elim_inl, nuz] at hκ ⊢
    rcases Rz_eq_zero_or_one z d with h0 | h1
    · rw [h0, mul_zero] at hκ; exact absurd rfl hκ
    · exact h1
  · simp only [κS, hS, Sum.elim_inr] at hκ ⊢
    rcases Rz_eq_zero_or_one z (d * ℓ) with h0 | h1
    · rw [h0, mul_zero, neg_zero] at hκ; exact absurd rfl hκ
    · exact h1

lemma hS_le_mul_I12X (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℤ) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ I12X U V N) : (hS i : ℝ) ≤ U * V :=
  hS_le_mul_I12UV U V hU hV (Finset.mem_filter.mp hi).1

lemma card_I12X_le (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℤ) :
    ((I12X U V N).card : ℝ) ≤ 2 * U * V := by
  have h1 : (I12X U V N).card ≤ (I12UV U V).card := Finset.card_filter_le _ _
  have h2 : ((I12UV U V).card : ℝ) ≤ 2 * U * V := by
    unfold I12UV
    rw [Finset.card_disjSum, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have hfU : (Nat.floor U : ℝ) ≤ U := Nat.floor_le (by linarith)
    have hfV : (Nat.floor V : ℝ) ≤ V := Nat.floor_le (by linarith)
    have hfU0 : (0 : ℝ) ≤ (Nat.floor U : ℝ) := Nat.cast_nonneg _
    have hfV0 : (0 : ℝ) ≤ (Nat.floor V : ℝ) := Nat.cast_nonneg _
    have hsU : (Nat.floor U + 1 - 1 : ℕ) = Nat.floor U := by omega
    have hsV : (Nat.floor V + 1 - 1 : ℕ) = Nat.floor V := by omega
    rw [hsU, hsV]
    push_cast
    nlinarith
  exact le_trans (by exact_mod_cast h1) h2

lemma card_I12X_dvd_le (U V : ℝ) (N : ℤ) (m : ℕ) (hm : m ≠ 0) :
    ((I12X U V N).filter (fun i => hS i ∣ m)).card ≤ 2 * m.divisors.card ^ 2 := by
  have hsub : (I12X U V N).filter (fun i => hS i ∣ m) ⊆
      m.divisors.disjSum (m.divisors ×ˢ m.divisors) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases i with d | ⟨d, ℓ⟩
    · rw [Finset.inl_mem_disjSum, Nat.mem_divisors]
      exact ⟨hi.2, hm⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      have h2 : d * ℓ ∣ m := hi.2
      exact ⟨⟨(Dvd.intro ℓ rfl).trans h2, hm⟩, ⟨(Dvd.intro_left d rfl).trans h2, hm⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Finset.card_disjSum, Finset.card_product]
  have : m.divisors.card ≤ m.divisors.card ^ 2 := by
    rcases Nat.eq_zero_or_pos m.divisors.card with h0 | h0
    · rw [h0]; simp
    · nlinarith
  rw [sq] at this ⊢
  linarith

lemma abs_κS_le_I12X (z U V x : ℝ) (hx : 3 ≤ x) (hV1 : 1 ≤ V) (hV : V ≤ x) (N : ℤ)
    {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12X U V N) : |κS z i| ≤ Real.log x := by
  have hi' := (Finset.mem_filter.mp hi).1
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  have hμ : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    intro d
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hRz : ∀ m : ℕ, |Rz z m| ≤ 1 := by
    intro m
    rcases Rz_eq_zero_or_one z m with h | h <;> rw [h] <;> norm_num
  unfold I12UV at hi'
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, Sum.elim_inl, nuz, abs_mul]
    calc |(ArithmeticFunction.moebius d : ℝ)| * |Rz z d|
        ≤ 1 * 1 := mul_le_mul (hμ d) (hRz d) (abs_nonneg _) zero_le_one
      _ ≤ Real.log x := by linarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi'
    simp only [κS, Sum.elim_inr, abs_neg, abs_mul]
    have hℓ1 : 1 ≤ ℓ := hi'.2.1
    have hℓx : (ℓ : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hi'.2.2) (le_trans (Nat.floor_le (by linarith)) hV)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt ℓ := ArithmeticFunction.vonMangoldt_nonneg
    have hΛL : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log x :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hℓ1) hℓx)
    rw [abs_of_nonneg hΛ0]
    calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt ℓ * |Rz z (d * ℓ)|
        ≤ (1 * Real.log x) * 1 :=
          mul_le_mul (mul_le_mul (hμ d) hΛL hΛ0 zero_le_one) (hRz _) (abs_nonneg _) (by linarith)
      _ = Real.log x := by ring

lemma ωS_bounds_I12X (U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (N : ℤ)
    {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12X U V N)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    0 ≤ ωS i n ∧ ωS i n ≤ Real.log x := by
  have hi' := (Finset.mem_filter.mp hi).1
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  unfold I12UV at hi'
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi'
    simp only [ωS, Sum.elim_inl]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi'.1
    have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi'.2) (Nat.floor_le (by linarith))
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hlogdn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (le_trans hdU hnU)
    have hlognx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
    exact ⟨by linarith, by linarith⟩
  · simp only [ωS, Sum.elim_inr]
    exact ⟨zero_le_one, hL1⟩

lemma ωS_mono_I12X (U : ℝ) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)}
    {n n' : ℕ} (hnU : U ≤ (n : ℝ)) (hnn : n ≤ n') : ωS i n ≤ ωS i n' := by
  rcases i with d | ⟨d, ℓ⟩
  · simp only [ωS, Sum.elim_inl]
    have hnn' : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hnn
    have := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) hnn'
    linarith
  · simp only [ωS, Sum.elim_inr, le_rfl]

lemma sum_I12X_inv_totient_le_20 (U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hUx : U ≤ x)
    (hV1 : 1 ≤ V) (hVx : V ≤ x) (N : ℤ) :
    ∑ i ∈ I12X U V N, (1 : ℝ) / ((hS i).totient : ℝ) ≤ 20 * Real.log x ^ 4 := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  have hsub : ∑ i ∈ I12X U V N, (1 : ℝ) / ((hS i).totient : ℝ) ≤
      ∑ i ∈ I12UV U V, (1 : ℝ) / ((hS i).totient : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hUV : ∑ i ∈ I12UV U V, (1 : ℝ) / ((hS i).totient : ℝ) ≤
      (1 + Real.log (Nat.floor U : ℝ)) ^ 2 +
        (1 + Real.log (Nat.floor U : ℝ)) ^ 2 * (1 + Real.log (Nat.floor V : ℝ)) ^ 2 := by
    unfold I12UV
    rw [Finset.sum_disjSum, Finset.sum_product]
    apply add_le_add
    · simpa [hS] using sum_inv_totient_le (Nat.floor U)
    · have h1 : ∀ d ∈ Icc 1 (Nat.floor U), ∀ ℓ ∈ Icc 1 (Nat.floor V),
          (1 : ℝ) / ((hS (Sum.inr (d, ℓ))).totient : ℝ) ≤
            (1 / (d.totient : ℝ)) * (1 / (ℓ.totient : ℝ)) := by
        intro d hd ℓ hℓ
        simp only [hS, Sum.elim_inr]
        have hd1 : 0 < d.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
        have hl1 : 0 < ℓ.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp hℓ).1
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.totient_super_multiplicative d ℓ
      calc ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
            (1 : ℝ) / ((hS (Sum.inr (d, ℓ))).totient : ℝ)
          ≤ ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
            (1 / (d.totient : ℝ)) * (1 / (ℓ.totient : ℝ)) :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ℓ hℓ => h1 d hd ℓ hℓ
        _ = (∑ d ∈ Icc 1 (Nat.floor U), (1 : ℝ) / (d.totient : ℝ)) *
              (∑ ℓ ∈ Icc 1 (Nat.floor V), (1 : ℝ) / (ℓ.totient : ℝ)) := by
            rw [Finset.sum_mul_sum]
        _ ≤ (1 + Real.log (Nat.floor U : ℝ)) ^ 2 * (1 + Real.log (Nat.floor V : ℝ)) ^ 2 :=
            mul_le_mul (sum_inv_totient_le _) (sum_inv_totient_le _)
              (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  have hlogf : ∀ W : ℝ, 1 ≤ W → W ≤ x →
      0 ≤ 1 + Real.log (Nat.floor W : ℝ) ∧ 1 + Real.log (Nat.floor W : ℝ) ≤ 2 * Real.log x := by
    intro W hW1 hWx
    rcases Nat.eq_zero_or_pos (Nat.floor W) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; constructor <;> linarith
    · have hfx : (Nat.floor W : ℝ) ≤ x := le_trans (Nat.floor_le (by linarith)) hWx
      have h1 : (1 : ℝ) ≤ (Nat.floor W : ℝ) := by exact_mod_cast hpos
      exact ⟨by linarith [Real.log_nonneg h1],
        by linarith [Real.log_le_log (by exact_mod_cast hpos) hfx]⟩
  have hUlog := hlogf U hU1 hUx
  have hVlog := hlogf V hV1 hVx
  have hsqU : (1 + Real.log (Nat.floor U : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
    pow_le_pow_left₀ hUlog.1 hUlog.2 2
  have hsqV : (1 + Real.log (Nat.floor V : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
    pow_le_pow_left₀ hVlog.1 hVlog.2 2
  have hL24 : Real.log x ^ 2 ≤ Real.log x ^ 4 := by
    have h1 : 1 ≤ Real.log x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log x)]
  refine (hsub.trans hUV).trans ?_
  calc (1 + Real.log (Nat.floor U : ℝ)) ^ 2 +
          (1 + Real.log (Nat.floor U : ℝ)) ^ 2 * (1 + Real.log (Nat.floor V : ℝ)) ^ 2
      ≤ (2 * Real.log x) ^ 2 + (2 * Real.log x) ^ 2 * (2 * Real.log x) ^ 2 := by
        exact add_le_add hsqU (mul_le_mul hsqU hsqV (sq_nonneg _) (sq_nonneg _))
    _ = 4 * Real.log x ^ 2 + 16 * Real.log x ^ 4 := by ring
    _ ≤ 20 * Real.log x ^ 4 := by linarith

lemma abs_BpX_le (z U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hUx : U ≤ x)
    (hV1 : 1 ≤ V) (hVx : V ≤ x) (N : ℤ)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    |BpX z U V N n| ≤ 20 * Real.log x ^ 6 := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [← BpX_eq z U V N n]
  calc |∑ i ∈ I12X U V N, κS z i * ωS i n / ((hS i).totient : ℝ)|
      ≤ ∑ i ∈ I12X U V N, |κS z i * ωS i n / ((hS i).totient : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I12X U V N, Real.log x ^ 2 * ((1 : ℝ) / ((hS i).totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hκ := abs_κS_le_I12X z U V x hx hV1 hVx N hi
        have hω := ωS_bounds_I12X U V x hx hU1 N hi hnU hnx
        have hφ : 0 ≤ ((hS i).totient : ℝ) := Nat.cast_nonneg _
        rw [abs_div, abs_mul, abs_of_nonneg hφ, abs_of_nonneg hω.1]
        have hnum : |κS z i| * ωS i n ≤ Real.log x ^ 2 := by
          rw [sq]
          exact mul_le_mul hκ hω.2 hω.1 hL0
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hnum hφ
    _ = Real.log x ^ 2 * ∑ i ∈ I12X U V N, (1 : ℝ) / ((hS i).totient : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.log x ^ 2 * (20 * Real.log x ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_I12X_inv_totient_le_20 U V x hx hU1 hUx hV1 hVx N)
          (sq_nonneg _)
    _ = 20 * Real.log x ^ 6 := by ring

/-! ## Brun and Bombieri-Vinogradov remainder bounds -/

private lemma dvd_Pia_le_pow (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a e R : ℕ)
    (he : e ∣ Pia z N a) (hω : e.primeFactors.card ≤ R) : (e : ℝ) ≤ z ^ R := by
  have hsq : Squarefree e := (squarefree_Pia z N a).squarefree_of_dvd he
  have hprod : e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  conv_lhs => rw [hprod]
  push_cast
  calc ∏ p ∈ e.primeFactors, (p : ℝ)
      ≤ ∏ _p ∈ e.primeFactors, z := by
        apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := (Nat.dvd_of_mem_primeFactors hp).trans he
        exact ((prime_dvd_Pia_iff z (by linarith) N a p hpr).mp hpd).1
    _ = z ^ e.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ z ^ R := pow_le_pow_right₀ hz hω

private lemma card_Deq_le (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a R : ℕ) :
    ((Deq z N a R).card : ℝ) ≤ z ^ (R + 1) := by
  have hsub : Deq z N a R ⊆ Icc 1 (Nat.floor (z ^ (R + 1))) := by
    intro e he
    rw [Deq, Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at he), Nat.le_floor ?_⟩
    exact dvd_Pia_le_pow z hz N a e (R + 1) he.1.1 he.2.le
  have hcard : (Deq z N a R).card ≤ Nat.floor (z ^ (R + 1)) := by
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Nat.card_Icc]
    omega
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))

private lemma errBrunX_bound (x Y z U V : ℝ) (hx : 3 ≤ x) (hY : 0 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (hV1 : 1 ≤ V) (hVx : V ≤ x)
    (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ)
    (hUu : U ≤ u a) (hv : v a ≤ x) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ) :
    ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12X U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Real.log x ^ 2 * (Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (2 * U * V) * z ^ (R + 1)) := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpt : ∀ q ∈ rng x N,
      |Gw N W u v a q| * ∑ i ∈ I12X U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Gw N W u v a q * ∑ i ∈ I12X U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) := by
    intro q _
    rw [abs_of_nonneg (Gw_nonneg N W hW0 u v a q)]
    by_cases hG : Gw N W u v a q = 0
    · rw [hG, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W hW0 u v a q)
      have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
          (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
        unfold Gw at hG
        by_contra hc; simp [hc] at hG
      have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hc.2.1, hu0]
        exact_mod_cast this
      have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
        have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
        push_cast at this; exact this
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro e _
      have hω := ωS_bounds_I12X U V x hx hU1 N hi (by linarith [hc.2.1, hUu, hnqR])
        (by linarith [hc.2.2, hv, hnqR])
      split_ifs
      · rw [mul_one, abs_of_nonneg hω.1]; exact hω.2
      · rw [mul_zero]
  have hswap : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12X U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) =
      ∑ i ∈ I12X U V N, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro q _
    ring
  have hcnt : ∑ i ∈ I12X U V N, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
      Real.log x ^ 2 * ∑ i ∈ I12X U V N, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hκ : κS z i = 0
    · rw [hκ, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ => by positivity)
    · have hh0 := hS_ne_zero_I12X U V N i hi
      have hhN := hS_coprime_I12X U V N i hi
      have hR := κS_rough_I12X z U V N i hi hκ
      have hκL := abs_κS_le_I12X z U V x hx hV1 hVx N hi
      have hinner : ∑ e ∈ Deq z N a R,
            ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
          ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro e he
        have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
        have hm1 : 1 ≤ hS i * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hh0 (by omega))
        exact count_le x Y hY N a ha W hW0 hW1 u v hu hu0 hvx hvY (hS i * e) hm1
          (coprime_a_he z (by linarith) N a (by omega) haz hh0 hR hed)
          (coprime_N_he_of_cop z (by linarith) N a hhN hed)
      have hnn : 0 ≤ ∑ e ∈ Deq z N a R,
          ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (Gw_nonneg N W hW0 u v a q) (by split_ifs <;> norm_num)
      calc |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
              ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)
          ≤ (Real.log x * Real.log x) * ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hκL hL0) hinner hnn (by positivity)
        _ = Real.log x ^ 2 * ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by ring
  have hsplit : ∑ i ∈ I12X U V N, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) =
      Y * (∑ i ∈ I12X U V N, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
        ((I12X U V N).card : ℝ) * ((Deq z N a R).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    push_cast; ring
  have hinv_I12 : ∑ i ∈ I12X U V N, (1 : ℝ) / (hS i : ℝ) ≤ 20 * Real.log x ^ 4 := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (sum_I12X_inv_totient_le_20 U V x hx hU1 hUx hV1 hVx N)
    exact inv_le_inv_totient (hS i) (Nat.pos_of_ne_zero (hS_ne_zero_I12X U V N i hi))
  have hDeq_inv := sum_Deq_inv_le z N a R
  have hDeq_nn : 0 ≤ ∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hterm1 : Y * (∑ i ∈ I12X U V N, (1 : ℝ) / (hS i : ℝ)) *
        (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) ≤
      Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hinv_I12 hY) hDeq_inv hDeq_nn (by positivity)
  have hterm2 : ((I12X U V N).card : ℝ) * ((Deq z N a R).card : ℝ) ≤ (2 * U * V) * z ^ (R + 1) :=
    mul_le_mul (card_I12X_le U V hU1 hV1 N) (card_Deq_le z hz N a R) (Nat.cast_nonneg _)
      (by positivity)
  calc ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12X U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0)
      ≤ ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12X U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = ∑ i ∈ I12X U V N, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
          ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) := hswap
    _ ≤ Real.log x ^ 2 * ∑ i ∈ I12X U V N, ∑ e ∈ Deq z N a R,
          (Y / ((hS i * e : ℕ) : ℝ) + 1) := hcnt
    _ = Real.log x ^ 2 *
          (Y * (∑ i ∈ I12X U V N, (1 : ℝ) / (hS i : ℝ)) *
              (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
            ((I12X U V N).card : ℝ) * ((Deq z N a R).card : ℝ)) := by rw [hsplit]
    _ ≤ Real.log x ^ 2 *
          (Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
            (2 * U * V) * z ^ (R + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (sq_nonneg _)

private lemma errBVX_bound (x Y z U V : ℝ) (hx : 3 ≤ x) (hY1 : 1 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (hV1 : 1 ≤ V) (hVx : V ≤ x) (N : ℤ) (a R : ℕ)
    (hmod : U * V * z ^ (R + 1) ≤ Y ^ (49 / 100 : ℝ)) :
    ∑ i ∈ I12X U V N, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      (8 * Real.log x ^ 2 + 80 * Real.log x ^ 6 * Real.exp (Sz z)) *
        ∑ m ∈ Icc 1 (Nat.floor (Y ^ (49 / 100 : ℝ))),
          ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m := by
  set M : ℕ := Nat.floor (Y ^ (49 / 100 : ℝ)) with hMdef
  set Sbv : ℝ :=
    ∑ m ∈ Icc 1 M, ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m with hSbv
  have hE1_le : ChenCore.maxPrimeAPError Y 1 ≤ Sbv := by
    have hM1 : 1 ≤ M :=
      Nat.le_floor (by simpa using Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 49 / 100))
    have hmem : (1 : ℕ) ∈ Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩
    have h1 := Finset.single_le_sum
      (f := fun m => ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m)
      (fun m _ => mul_nonneg (sq_nonneg _) (PrimeBV.maxPrimeAPError_nonneg Y m)) hmem
    simpa using h1
  have hstep1 : ∑ i ∈ I12X U V N, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      4 * Real.log x ^ 2 *
        (∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 *
            ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)) := by
    have hsplit : 4 * Real.log x ^ 2 *
          (∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 *
              ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)) =
        ∑ i ∈ I12X U V N, Real.log x * ∑ e ∈ Dle z N a R, 4 * Real.log x *
          (ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      ring
    rw [hsplit]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right (abs_κS_le_I12X z U V x hx hV1 hVx N hi)
    apply Finset.sum_nonneg; intro e _
    have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h1 := PrimeBV.maxPrimeAPError_nonneg Y (hS i * e)
    have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
    positivity
  have hpart1 :
      ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) ≤ 2 * Sbv := by
    have hmaps : ∀ i ∈ I12X U V N, ∀ e ∈ Dle z N a R, hS i * e ∈ Icc 1 M := by
      intro i hi e he
      have hh0 := hS_ne_zero_I12X U V N i hi
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
      have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have hω : e.primeFactors.card ≤ R + 1 := Nat.le_succ_of_le (Finset.mem_filter.mp he).2
      rw [Finset.mem_Icc]
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hh0 (by omega)), Nat.le_floor ?_⟩
      push_cast
      have h1 := hS_le_mul_I12X U V hU1 hV1 N hi
      have h2 := dvd_Pia_le_pow z hz N a e (R + 1) hed hω
      exact le_trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) hmod
    have hgrp := sum_pairs_le (I12X U V N) hS (hS_ne_zero_I12X U V N) (Dle z N a R) M hmaps
      (fun m => 2 * (m.divisors.card : ℝ) ^ 2)
      (fun m hm => by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        exact_mod_cast card_I12X_dvd_le U V N m hm0)
      (ChenCore.maxPrimeAPError Y) (PrimeBV.maxPrimeAPError_nonneg Y)
    refine hgrp.trans ?_
    rw [hSbv, Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro m _; ring
  have hpart2 : ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
      20 * Real.log x ^ 4 * Real.exp (Sz z) := by
    have hsup : ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
        (∑ i ∈ I12X U V N, (1 : ℝ) / ((hS i).totient : ℝ)) *
          (∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro e he
      have hh1 : 1 ≤ hS i := Nat.pos_of_ne_zero (hS_ne_zero_I12X U V N i hi)
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
      have hφ1 : (0 : ℝ) < (hS i).totient := by exact_mod_cast Nat.totient_pos.mpr hh1
      have hφ2 : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he1
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (mul_pos hφ1 hφ2)
      exact_mod_cast Nat.totient_super_multiplicative (hS i) e
    exact hsup.trans (mul_le_mul (sum_I12X_inv_totient_le_20 U V x hx hU1 hUx hV1 hVx N)
      (sum_Dle_inv_totient_le z N a R) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hpart2' : ChenCore.maxPrimeAPError Y 1 *
        ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
      20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv := by
    calc ChenCore.maxPrimeAPError Y 1 *
            ∑ i ∈ I12X U V N, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)
        ≤ Sbv * (20 * Real.log x ^ 4 * Real.exp (Sz z)) :=
          mul_le_mul hE1_le hpart2 (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)
            (le_trans (PrimeBV.maxPrimeAPError_nonneg Y 1) hE1_le)
      _ = 20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv := by ring
  calc ∑ i ∈ I12X U V N, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
          (ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ))
      ≤ 4 * Real.log x ^ 2 * (2 * Sbv + 20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2') (by positivity))
    _ = (8 * Real.log x ^ 2 + 80 * Real.log x ^ 6 * Real.exp (Sz z)) * Sbv := by ring

/-! ## Asymptotic threshold helpers -/

private lemma rpow_le_exp_half (α : ℝ) (_hα : 0 < α) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → 2 * L ^ α ≤ Real.exp (L / 2) := by
  let n : ℕ := Nat.ceil α
  let m : ℕ := n + 1
  let M : ℝ := 2 * (2 : ℝ) ^ m * (m.factorial : ℝ)
  refine ⟨max 1 M, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLM : M ≤ L := le_trans (le_max_right _ _) hL
  have hfac : (0 : ℝ) < (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
  have hexp : (L / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (L / 2) :=
    Real.pow_div_factorial_le_exp (L / 2) (by linarith) m
  have hrw : (L / 2) ^ m / (m.factorial : ℝ) =
      (L / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * L ^ n := by
    rw [div_pow, div_div, show m = n + 1 from rfl, pow_succ]
    ring
  have hcoef : (2 : ℝ) ≤ L / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [le_div_iff₀ hfac]
    dsimp only [M] at hLM
    linarith
  have hpow : L ^ α ≤ L ^ n := by
    rw [← Real.rpow_natCast L n]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil α)
  calc 2 * L ^ α ≤ (L / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * L ^ n :=
        mul_le_mul hcoef hpow (by positivity) (by positivity)
    _ = (L / 2) ^ m / (m.factorial : ℝ) := hrw.symm
    _ ≤ Real.exp (L / 2) := hexp

private lemma log_le_rpow_mul_1_50 (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → c * Real.log L ≤ (1 / 50 : ℝ) * L ^ β := by
  let ε : ℝ := β / 2
  have hε : 0 < ε := by positivity
  let B : ℝ := 50 * c / ε
  have hB : 0 < B := by positivity
  refine ⟨max 1 (B ^ (1 / ε)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLB : B ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hlog : Real.log L ≤ L ^ ε / ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos ε)
    rw [Real.log_rpow hLpos] at h1
    rw [le_div_iff₀ hε]
    linarith
  have hLeps : B ≤ L ^ ε := by
    calc B = (B ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hB.le, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ L ^ ε := Real.rpow_le_rpow (by positivity) hLB hε.le
  have hLbeta : L ^ ε * L ^ ε = L ^ β := by
    rw [← Real.rpow_add hLpos]
    congr 1; dsimp only [ε]; ring
  calc c * Real.log L ≤ c * (L ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hc.le
    _ = (1 / 50 : ℝ) * B * L ^ ε := by dsimp only [B]; field_simp
    _ ≤ (1 / 50 : ℝ) * L ^ ε * L ^ ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLeps (by norm_num)) (by positivity)
    _ = (1 / 50 : ℝ) * (L ^ ε * L ^ ε) := by ring
    _ = (1 / 50 : ℝ) * L ^ β := by rw [hLbeta]

/-! ## Per-multiplier and assembled Type I estimates -/

set_option maxHeartbeats 1600000 in
/-- Uniform-in-N per-multiplier Type I estimate for size-x shifts (`|N| <= x / 1000`). -/
theorem perAX_bound (θ₂ ζ : ℝ) (k : ℕ)
    (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1) (hk : 1 ≤ k)
    (B₀ : ℝ) (hB₀ : 2 ≤ B₀) (A : ℝ) (hA : 0 < A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 →
    ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
    ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ148 x N k lam W u v →
    ∀ a ∈ AsetX x N k lam,
      |∑ q ∈ rng x N, Gw N W u v a q *
          (Phi (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ))
            (nq N a q) - Sa N a)| ≤
        C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
  have hζ0 : 0 < ζ := lt_trans hθ hθζ
  obtain ⟨Cm, hCm0, hMert⟩ := sum_prime_inv_pred_le
  obtain ⟨Cb5, hCb5, xb5, hxb5, hb5⟩ := b5X_bound ζ hζ0 hζ1 A hA
  obtain ⟨Cbv, hCbv, hBVev⟩ :=
    PrimeBV.max_prime_bv_weighted (49 / 100 : ℝ) (by norm_num) 2 (A + 7) (by linarith)
  obtain ⟨Ybv, hBV⟩ := Filter.eventually_atTop.mp hBVev
  set K : ℝ := max (2 * Real.exp 2) (A + 6) with hKdef
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKe2 : 2 * Real.exp 2 ≤ K := le_max_left _ _
  have hKA6 : A + 6 ≤ K := le_max_right _ _
  obtain ⟨L_exp, hL_exp1, hL_exp⟩ := rpow_le_exp_half (A + 2) (by linarith)
  obtain ⟨L_zR, hL_zR1, hL_zR⟩ := log_le_rpow_mul_1_50 (K + 2) (1 - ζ) (by positivity) (by linarith)
  set L1 : ℝ := max (max 10 (Real.exp Cm)) (max (Real.log xb5) (2 * Real.log (max Ybv 1) + 2))
  set L2 : ℝ := max (2 ^ (1 / (ζ - θ₂))) ((200 * (k : ℝ)) ^ (1 / (1 - θ₂)))
  set L0 : ℝ := max (max L1 L2) (max L_exp L_zR)
  set C0 : ℝ := 41 + (16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv + 160 + 4 * Cb5
  refine ⟨C0, by positivity, Real.exp L0, ?_, ?_⟩
  · have hL10 : (10 : ℝ) ≤ L0 :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have := Real.add_one_le_exp L0
    linarith
  intro x hx N hN hNe hN1000 lam hFam W u v hWJ a haA
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL_ge : L0 ≤ L := by
    rw [hLdef, ← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL1_le : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL2_le : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL10 : 10 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1_le
  have hLCm : Real.exp Cm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1_le
  have hLxb5 : Real.log xb5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1_le
  have hLYbv : 2 * Real.log (max Ybv 1) + 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1_le
  have hL_diff : 2 ^ (1 / (ζ - θ₂)) ≤ L := le_trans (le_max_left _ _) hL2_le
  have hL_k : (200 * (k : ℝ)) ^ (1 / (1 - θ₂)) ≤ L := le_trans (le_max_right _ _) hL2_le
  have hL_exp_le : L_exp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_zR_le : L_zR ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLgt1 : 1 < L := by linarith
  have hx3 : 3 ≤ x := by
    have := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hx1 : 1 ≤ x := by linarith
  have hxb5_le : xb5 ≤ x := by
    have h1 := Real.exp_le_exp.mpr hLxb5
    rw [Real.exp_log (by linarith : 0 < xb5), hLdef, Real.exp_log hxpos] at h1
    exact h1
  have hlogL1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ L)
    linarith [one_lt_log_three]
  have hlogL0 : 0 ≤ Real.log L := by linarith
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  set U : ℝ := x ^ (3 / 50 : ℝ) with hUdef
  set V : ℝ := x ^ (2 / 5 : ℝ) with hVdef
  set R : ℕ := Nat.ceil (K * Real.log L) with hRdef
  have hLζ1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L ^ ζ); linarith
  have hz1 : 1 ≤ z := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hV1 : 1 ≤ V := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hVx : V ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hUV_eq : U * V = x ^ (23 / 50 : ℝ) := by
    rw [hUdef, hVdef, ← Real.rpow_add hxpos]; norm_num
  -- Properties of `a ∈ AsetX x N k lam`
  have hBpos : 0 < B₀ := by linarith
  have haIn : InAX x N k lam a := (mem_AsetX_iff hFam hBpos hLgt1).mp haA
  obtain ⟨ha1, ha_exp_sum, hcop, hapf_b⟩ := inAX_bounds hFam hBpos hLgt1 haIn
  have ha0 : a ≠ 0 := by omega
  have haRpos : (0 : ℝ) < a := by exact_mod_cast ha1
  have haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have h1 := (hapf_b p hp).2.1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ L ^ (ζ - θ₂) := by
      calc (2 : ℝ) = (2 ^ (1 / (ζ - θ₂))) ^ (ζ - θ₂) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (ζ - θ₂) := Real.rpow_le_rpow (by positivity) hL_diff (by linarith)
    have h3 : 2 * L ^ θ₂ ≤ L ^ ζ := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show ζ - θ₂ + θ₂ = ζ by ring] at hmul
      exact hmul
    linarith [hFam.2.1]
  have ha_le_x100 : (a : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
    have hsum_lam : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * lam k := by
      calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
            Finset.sum_le_sum fun i hi => by
              have hi' := Finset.mem_Icc.mp hi
              exact lam_mono hFam hBpos hLgt1 i k hi'.1 hi'.2 le_rfl
        _ = (k : ℝ) * lam k := by
            rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
    have h2 : 200 * (k : ℝ) ≤ L ^ (1 - θ₂) := by
      calc 200 * (k : ℝ) = ((200 * (k : ℝ)) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_k (by linarith)
    have h3 : 2 * (k : ℝ) * lam k ≤ (1 / 100 : ℝ) * L := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show 1 - θ₂ + θ₂ = 1 by ring, Real.rpow_one] at hmul
      nlinarith [hFam.2.1]
    calc (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := ha_exp_sum
      _ ≤ Real.exp (2 * (k : ℝ) * lam k) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp ((1 / 100 : ℝ) * L) := Real.exp_le_exp.mpr h3
      _ = x ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
  have ha_le_x : (a : ℝ) ≤ x := by
    refine ha_le_x100.trans ?_
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  -- Set `Y = 2 x / a` and verify window bounds
  set Y : ℝ := 2 * x / (a : ℝ) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY_ge_pow : x ^ (99 / 100 : ℝ) ≤ Y := by
    rw [hYdef, le_div_iff₀ haRpos]
    calc x ^ (99 / 100 : ℝ) * (a : ℝ) ≤ x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left ha_le_x100 (by positivity)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ 2 * x := by linarith
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow hx1 (by norm_num)) hY_ge_pow
  have hY_ge_Ybv : Ybv ≤ Y := by
    have hmax1 : 1 ≤ max Ybv 1 := le_max_right _ _
    have h1 : max Ybv 1 ≤ x ^ (99 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos, ← hLdef, ← Real.exp_log (by linarith : 0 < max Ybv 1)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.log (max Ybv 1) := Real.log_nonneg hmax1
      linarith
    exact le_trans (le_max_left _ _) (le_trans h1 hY_ge_pow)
  have hlogY : L / 2 ≤ Real.log Y := by
    have h1 : Real.log (x ^ (99 / 100 : ℝ)) ≤ Real.log Y :=
      Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hY_ge_pow
    rw [Real.log_rpow hxpos, ← hLdef] at h1
    linarith
  obtain ⟨hu_max, huv, hv_le⟩ := hWJ.2.2 a haA
  have hu_4 : 4 * x ^ (3 / 4 : ℝ) ≤ u a := le_trans (le_max_left _ _) hu_max
  have hu_N : 1000 * (N.natAbs : ℝ) ≤ u a := le_trans (le_max_right _ _) hu_max
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_le_abs : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [hNabsR]; exact le_abs_self _
  have hnegN_le_abs : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
  have hUu : U ≤ u a := by
    have h1 : x ^ (3 / 50 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hpos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have hu0 : 0 < u a := by linarith [Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  have hu : (N : ℝ) < u a := by
    have hN1 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hN
    linarith
  have hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ) := by
    have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [div_le_iff₀ haRpos]
    nlinarith
  have hvY : (v a - N) / a ≤ Y := by
    rw [hYdef]
    exact div_le_div_of_nonneg_right (by linarith) haRpos.le
  -- Mertens bound on `Sz z` and truncation parameter bounds
  have hSz_le : Sz z ≤ Real.log L + Cm := by
    have h1 := hMert z hz2
    have hlogz : Real.log z = L ^ ζ := by rw [hzdef, Real.log_exp]
    have hloglogz : Real.log (Real.log z) = ζ * Real.log L := by
      rw [hlogz, Real.log_rpow hLpos]
    have hζlog : ζ * Real.log L ≤ Real.log L := by nlinarith
    unfold Sz
    linarith
  have hSz_2log : Sz z ≤ 2 * Real.log L := by
    have hCm_le : Cm ≤ Real.log L := by
      rw [← Real.log_exp Cm]
      exact Real.log_le_log (Real.exp_pos _) hLCm
    linarith
  have hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1 := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    calc Real.exp 2 * Sz z ≤ Real.exp 2 * (2 * Real.log L) :=
          mul_le_mul_of_nonneg_left hSz_2log (Real.exp_pos _).le
      _ = (2 * Real.exp 2) * Real.log L := by ring
      _ ≤ K * Real.log L := mul_le_mul_of_nonneg_right hKe2 hlogL0
      _ ≤ (R : ℝ) + 1 := by linarith
  have hexpR : Real.exp (-((R : ℝ) + 1)) ≤ L ^ (-K) := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    linarith
  have hLK : L ^ (6 - K) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hzR_le : z ^ (R + 1) ≤ x ^ (1 / 50 : ℝ) := by
    have hRlt : (R : ℝ) < K * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR1 : ((R : ℝ) + 1) ≤ (K + 2) * Real.log L := by nlinarith
    have hlogR := hL_zR L hL_zR_le
    have hmul : ((R : ℝ) + 1) * L ^ ζ ≤ (1 / 50 : ℝ) * L := by
      calc ((R : ℝ) + 1) * L ^ ζ ≤ ((K + 2) * Real.log L) * L ^ ζ :=
            mul_le_mul_of_nonneg_right hR1 (by positivity)
        _ ≤ ((1 / 50 : ℝ) * L ^ (1 - ζ)) * L ^ ζ :=
            mul_le_mul_of_nonneg_right hlogR (by positivity)
        _ = (1 / 50 : ℝ) * (L ^ (1 - ζ) * L ^ ζ) := by ring
        _ = (1 / 50 : ℝ) * L := by
            rw [← Real.rpow_add hLpos, show 1 - ζ + ζ = 1 by ring, Real.rpow_one]
    rw [hzdef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hxpos, ← hLdef]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hq_lo : 3 * x ^ (37 / 50 : ℝ) ≤ (u a - N) / a := by
    rw [le_div_iff₀ haRpos]
    have h1 : 3 * x ^ (3 / 4 : ℝ) ≤ u a - (N : ℝ) := by linarith
    have h2 : 3 * x ^ (37 / 50 : ℝ) * (a : ℝ) ≤ 3 * x ^ (3 / 4 : ℝ) := by
      calc 3 * x ^ (37 / 50 : ℝ) * (a : ℝ)
          ≤ 3 * x ^ (37 / 50 : ℝ) * x ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left ha_le_x100 (by positivity)
        _ = 3 * (x ^ (37 / 50 : ℝ) * x ^ (1 / 100 : ℝ)) := by ring
        _ = 3 * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    linarith
  have hqz : z < (u a - N) / a := by
    have hz_le : z ≤ x ^ (1 / 50 : ℝ) := by
      calc z = z ^ (1 : ℕ) := (pow_one z).symm
        _ ≤ z ^ (R + 1) := pow_le_pow_right₀ hz1 (by omega)
        _ ≤ x ^ (1 / 50 : ℝ) := hzR_le
    have h1 : x ^ (1 / 50 : ℝ) ≤ x ^ (37 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hpos : 0 < x ^ (37 / 50 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have hqUV : U * V < (u a - N) / a := by
    rw [hUV_eq]
    have h1 : x ^ (23 / 50 : ℝ) ≤ x ^ (37 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hpos : 0 < x ^ (37 / 50 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have hmod_le : U * V * z ^ (R + 1) ≤ Y ^ (49 / 100 : ℝ) := by
    have hY49 : x ^ (4851 / 10000 : ℝ) ≤ Y ^ (49 / 100 : ℝ) := by
      calc x ^ (4851 / 10000 : ℝ) = (x ^ (99 / 100 : ℝ)) ^ (49 / 100 : ℝ) := by
            rw [← Real.rpow_mul hxpos.le]; norm_num
        _ ≤ Y ^ (49 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hY_ge_pow (by norm_num)
    calc U * V * z ^ (R + 1) ≤ x ^ (23 / 50 : ℝ) * x ^ (1 / 50 : ℝ) := by
          rw [hUV_eq]; exact mul_le_mul_of_nonneg_left hzR_le (by positivity)
      _ = x ^ (12 / 25 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (4851 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ Y ^ (49 / 100 : ℝ) := hY49
  -- Rewrite `Phi z U V` over `I12X U V N` and apply `gen_step23X`
  have hPhi_sum : ∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) =
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12X U V N, κS z i *
        (if hS i ∣ nq N a q then ωS i (nq N a q) * Rz z (nq N a q / hS i) else 0) := by
    apply Finset.sum_congr rfl; intro q _
    by_cases hG : Gw N W u v a q = 0
    · rw [hG, zero_mul, zero_mul]
    · have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
          (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
        unfold Gw at hG; by_contra hc; simp [hc] at hG
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hc.2.1, hu0]
        exact_mod_cast this
      have hnqZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
      have hnq0 : nq N a q ≠ 0 := by unfold nq; omega
      have hq1 : (u a - N) / a ≤ (q : ℝ) := by rw [div_le_iff₀ haRpos]; linarith [hc.2.1]
      rw [Phi_eq_I12X z U V hU1 hV1 hcop hc.1 (lt_of_lt_of_le hqUV hq1) hnqZ hnq0]
  have hS23 := gen_step23X x Y z hY0 (by linarith) N a ha1 hcop haz W
    (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) hWJ.2.1 u v hu hu0 hqz hvx hvY R
    (I12X U V N) hS (κS z) ωS
    (fun i hi => ⟨hS_ne_zero_I12X U V N i hi, hS_coprime_I12X U V N i hi, κS_rough_I12X z U V N i hi⟩)
    L hLpos.le
    (fun i hi n hn1 hn2 => (ωS_bounds_I12X U V x hx3 hU1 N hi (le_trans hUu hn1) (le_trans hn2 hv_le)).1)
    (fun i hi n hn1 hn2 => (ωS_bounds_I12X U V x hx3 hU1 N hi (le_trans hUu hn1) (le_trans hn2 hv_le)).2)
    (fun _ _ _ _ hn1 hnn _ => ωS_mono_I12X U hU1 (le_trans hUu hn1) hnn)
  rw [← hPhi_sum] at hS23
  have hBp_sum : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12X U V N,
        κS z i * ωS i (nq N a q) / ((hS i).totient : ℝ) =
      ∑ q ∈ rng x N, Gw N W u v a q * BpX z U V N (nq N a q) :=
    Finset.sum_congr rfl fun q _ => by rw [BpX_eq z U V N (nq N a q)]
  rw [hBp_sum] at hS23
  set VaR : ℝ := ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)
  set S_Bp : ℝ := ∑ q ∈ rng x N, Gw N W u v a q * BpX z U V N (nq N a q)
  -- Piece 0: `Σ_q Gw <= 2 Y`
  have hsumGw : ∑ q ∈ rng x N, Gw N W u v a q ≤ 2 * Y := by
    have h1 := count_le x Y hY0 N a ha1 W (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2)
      u v hu hu0 hvx hvY 1 le_rfl (Nat.coprime_one_right a)
      (by unfold Int.gcd; exact Nat.coprime_one_right _)
    have heq : ∑ q ∈ rng x N, Gw N W u v a q =
        ∑ q ∈ rng x N, Gw N W u v a q * (if 1 ∣ nq N a q then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => by simp
    rw [heq]
    have : Y / (1 : ℕ) + 1 = Y + 1 := by simp
    linarith
  -- Piece 1: Brun remainder `<= 41 x L^(-A) / a`
  have hErr1 : ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12X U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      41 * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBrunX_bound x Y z U V hx3 hY0 hz1 hU1 hUx hV1 hVx N a ha1 haz W
      (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) u v hUu hv_le hu hu0 hvx hvY R
    have hfac : (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ L ^ (-K) := by
      have h1 := pow_div_factorial_le_exp_neg (Sz_nonneg z) (by omega : 1 ≤ R + 1)
        (by push_cast; exact hSR)
      refine h1.trans ?_
      push_cast; exact hexpR
    have hsub1 : L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ))) ≤
        40 * x * L ^ (-A) / (a : ℝ) := by
      calc L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)))
          ≤ L ^ 2 * (Y * (20 * L ^ 4) * L ^ (-K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) (sq_nonneg _)
        _ = 20 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
            rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
        _ = 20 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        _ ≤ 20 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = 40 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
    have hsub2 : L ^ 2 * ((2 * U * V) * z ^ (R + 1)) ≤ x * L ^ (-A) / (a : ℝ) := by
      have h2L : 2 * L ^ (A + 2) ≤ x ^ (51 / 100 : ℝ) := by
        have h1 := hL_exp L hL_exp_le
        have h2 : Real.exp (L / 2) = x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
        have h3 : x ^ (1 / 2 : ℝ) ≤ x ^ (51 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      have hLA : 2 * L ^ 2 = (2 * L ^ (A + 2)) * L ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hLpos, show A + 2 + -A = (2 : ℝ) by ring,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hxa : x ^ (99 / 100 : ℝ) ≤ x / (a : ℝ) := by
        rw [le_div_iff₀ haRpos]
        calc x ^ (99 / 100 : ℝ) * (a : ℝ) ≤ x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left ha_le_x100 (by positivity)
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      calc L ^ 2 * ((2 * U * V) * z ^ (R + 1))
          = (2 * L ^ 2) * (x ^ (23 / 50 : ℝ) * z ^ (R + 1)) := by rw [← hUV_eq]; ring
        _ ≤ ((2 * L ^ (A + 2)) * L ^ (-A)) * (x ^ (23 / 50 : ℝ) * x ^ (1 / 50 : ℝ)) := by
            rw [← hLA]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hzR_le (by positivity)) (by positivity)
        _ ≤ (x ^ (51 / 100 : ℝ) * L ^ (-A)) * x ^ (12 / 25 : ℝ) := by
            rw [← Real.rpow_add hxpos, show (23 / 50 : ℝ) + 1 / 50 = 12 / 25 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hLpos.le _)) (by positivity)
        _ = (x ^ (51 / 100 : ℝ) * x ^ (12 / 25 : ℝ)) * L ^ (-A) := by ring
        _ = x ^ (99 / 100 : ℝ) * L ^ (-A) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (x / (a : ℝ)) * L ^ (-A) :=
            mul_le_mul_of_nonneg_right hxa (Real.rpow_nonneg hLpos.le _)
        _ = x * L ^ (-A) / (a : ℝ) := by ring
    refine hB.trans ?_
    rw [← hLdef, mul_add]
    have h41 : 41 * x * L ^ (-A) / (a : ℝ) =
        40 * x * L ^ (-A) / (a : ℝ) + x * L ^ (-A) / (a : ℝ) := by ring
    rw [h41]
    exact add_le_add hsub1 hsub2
  -- Piece 2: BV remainder
  have hErr2 : ∑ i ∈ I12X U V N, |κS z i| * ∑ e ∈ Dle z N a R, 4 * L *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBVX_bound x Y z U V hx3 hY1 hz1 hU1 hUx hV1 hVx N a R hmod_le
    have hSbv := hBV Y hY_ge_Ybv
    have hexpSz : Real.exp (Sz z) ≤ Real.exp Cm * L := by
      calc Real.exp (Sz z) ≤ Real.exp (Real.log L + Cm) := Real.exp_le_exp.mpr hSz_le
        _ = Real.exp (Real.log L) * Real.exp Cm := Real.exp_add _ _
        _ = Real.exp Cm * L := by rw [Real.exp_log hLpos]; ring
    have hcoef : 8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z) ≤ (8 + 80 * Real.exp Cm) * L ^ 7 := by
      have hL27 : L ^ 2 ≤ L ^ 7 := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 7]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h6 : 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * Real.exp Cm * L ^ 7 := by
        calc 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * L ^ 6 * (Real.exp Cm * L) :=
              mul_le_mul_of_nonneg_left hexpSz (by positivity)
          _ = 80 * Real.exp Cm * L ^ 7 := by ring
      linarith
    have hlogY_pow : (Real.log Y) ^ (-(A + 7)) ≤ (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
      have h1 : (Real.log Y) ^ (-(A + 7)) ≤ (L / 2) ^ (-(A + 7)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogY (by linarith)
      have h2 : (L / 2) ^ (-(A + 7)) = (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
        have h2pow : ((2 : ℝ) ^ (-(A + 7)))⁻¹ = (2 : ℝ) ^ (A + 7) := by
          rw [Real.rpow_neg (by norm_num), inv_inv]
        rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by norm_num),
          Real.inv_rpow (by norm_num), h2pow]
        ring
      linarith
    have hSbv2 : ∑ m ∈ Icc 1 (Nat.floor (Y ^ (49 / 100 : ℝ))),
          ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m ≤
        (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by
      calc _ ≤ Cbv * Y * (Real.log Y) ^ (-(A + 7)) := hSbv
        _ ≤ Cbv * Y * ((2 : ℝ) ^ (A + 7) * L ^ (-(A + 7))) :=
            mul_le_mul_of_nonneg_left hlogY_pow (by positivity)
        _ = (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by ring
    have hSbv_nn : 0 ≤ ∑ m ∈ Icc 1 (Nat.floor (Y ^ (49 / 100 : ℝ))),
        ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (PrimeBV.maxPrimeAPError_nonneg Y m)
    refine hB.trans ?_
    calc (8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z)) *
            ∑ m ∈ Icc 1 (Nat.floor (Y ^ (49 / 100 : ℝ))),
              ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m
        ≤ ((8 + 80 * Real.exp Cm) * L ^ 7) *
            ((2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7))) :=
          mul_le_mul hcoef hSbv2 hSbv_nn (by positivity)
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y *
            (L ^ (7 : ℝ) * L ^ (-(A + 7))) := by
          rw [show L ^ (7 : ℝ) = L ^ (7 : ℕ) by norm_cast]; ring
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-A) := by
          rw [← Real.rpow_add hLpos]; congr 2; ring
      _ = ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
          rw [hYdef]; ring
  -- Piece 3: truncation of `V_a`
  have hErr3 : |VaR - VaZ z N a| * |S_Bp| ≤ 160 * x * L ^ (-A) / (a : ℝ) := by
    have htr : |VaR - VaZ z N a| ≤ 2 * L ^ (-K) :=
      (trunc_Va z N a R hSR).trans (mul_le_mul_of_nonneg_left hexpR (by norm_num))
    have hSBp : |S_Bp| ≤ 40 * Y * L ^ 6 := by
      calc |S_Bp| ≤ ∑ q ∈ rng x N, |Gw N W u v a q * BpX z U V N (nq N a q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (20 * L ^ 6) := by
            apply Finset.sum_le_sum; intro q _
            rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
            by_cases hG : Gw N W u v a q = 0
            · rw [hG, zero_mul, zero_mul]
            · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
              have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                  (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
                unfold Gw at hG; by_contra hc; simp [hc] at hG
              have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
                have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                  push_cast; linarith [hc.2.1, hu0]
                exact_mod_cast this
              have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
                have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
                  Int.toNat_of_nonneg hposZ
                have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                  rw [hZ]
                push_cast at this; exact this
              exact abs_BpX_le z U V x hx3 hU1 hUx hV1 hVx N (by linarith [hc.2.1, hUu, hnqR])
                (by linarith [hc.2.2, hv_le, hnqR])
        _ = (∑ q ∈ rng x N, Gw N W u v a q) * (20 * L ^ 6) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Y) * (20 * L ^ 6) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
        _ = 40 * Y * L ^ 6 := by ring
    calc |VaR - VaZ z N a| * |S_Bp|
        ≤ (2 * L ^ (-K)) * (40 * Y * L ^ 6) :=
          mul_le_mul htr hSBp (abs_nonneg _) (by positivity)
      _ = 80 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
          rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
      _ = 80 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
      _ ≤ 80 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = 160 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Piece 4: uniform-in-N `B5X` main term
  have hErr4 : |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)| ≤
      4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
    calc |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)|
        ≤ ∑ q ∈ rng x N, |Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (Cb5 * L ^ (-A)) := by
          apply Finset.sum_le_sum; intro q _
          rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
          by_cases hG : Gw N W u v a q = 0
          · rw [hG, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
            have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
              unfold Gw at hG; by_contra hc; simp [hc] at hG
            have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
              have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                push_cast; linarith [hc.2.1, hu0]
              exact_mod_cast this
            have hnq1 : 1 ≤ nq N a q := by unfold nq; omega
            have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
              have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
                Int.toNat_of_nonneg hposZ.le
              have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                rw [hZ]
              push_cast at this; exact this
            exact hb5 x hxb5_le N hN hNe hNx a ha1 ha_le_x hcop haz (nq N a q) hnq1
              (by linarith [hc.2.2, hv_le, hnqR])
      _ = (∑ q ∈ rng x N, Gw N W u v a q) * (Cb5 * L ^ (-A)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Y) * (Cb5 * L ^ (-A)) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
      _ = 4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Combine all four pieces
  have hdecomp : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a) =
      (∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp) +
        (VaR - VaZ z N a) * S_Bp +
        ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a) := by
    have h1 : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a) =
        (∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q)) -
        (∑ q ∈ rng x N, Gw N W u v a q * Sa N a) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a) =
        VaZ z N a * S_Bp - ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
      simp only [mul_sub, Finset.sum_sub_distrib, S_Bp, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro q _; ring
    rw [h1, h2]; ring
  change |∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a)| ≤
    C0 * x * L ^ (-A) / (a : ℝ)
  rw [hdecomp]
  have htri : ∀ a1 a2 a3 : ℝ, |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
    linarith [abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  calc |(∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp) +
          (VaR - VaZ z N a) * S_Bp +
          ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)|
      ≤ |∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp| +
          |(VaR - VaZ z N a) * S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)| :=
        htri _ _ _
    _ = |∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp| +
          |VaR - VaZ z N a| * |S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * BpX z U V N (nq N a q) - Sa N a)| := by
        rw [abs_mul]
    _ ≤ (41 * x * L ^ (-A) / (a : ℝ) +
          ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ)) +
          160 * x * L ^ (-A) / (a : ℝ) +
          4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
        have h12 := hS23.trans (add_le_add hErr1 hErr2)
        linarith
    _ = C0 * x * L ^ (-A) / (a : ℝ) := by dsimp only [C0]; ring

/-- Uniform-in-N Type I estimate for Proposition 14.8 (`T₁(U₀) - T₂(U₀, V₀)`). -/
theorem typeIX_bound (θ₂ ζ : ℝ) (k : ℕ)
    (hθ : 0 < θ₂) (hθ2 : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1) (hk : 1 ≤ k)
    (B₀ : ℝ) (hB₀ : 2 ≤ B₀) (A : ℝ) (hA : 0 < A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 →
    ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
    ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ148 x N k lam W u v →
      |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ))
          (F148 x N k lam W u v) -
        T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ))
          (F148 x N k lam W u v) -
        (1 / VmassX x N k lam) * main148 x N k lam W u v| ≤
        C₀ * x * Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀, x₀, hx₀, hP⟩ := perAX_bound θ₂ ζ k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx N hN hNe hN1000 lam hFam W u v hWJ
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hLgt1 : 1 < Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith)
    linarith [one_lt_log_three]
  set z := Real.exp (Real.log x ^ ζ)
  set U := x ^ (3 / 50 : ℝ)
  set V := x ^ (2 / 5 : ℝ)
  rw [T1_sub_T2_eq (Nat.floor x) z U V _ (F148_support_Icc hx1 hWJ),
    sum_F148_mul hx0 N k lam W u v hWJ]
  have hmain : (1 / VmassX x N k lam) * main148 x N k lam W u v =
      (1 / VmassX x N k lam) * ∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
        Gw N W u v a q * Sa N a := by
    unfold main148 Gw
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hV : 0 ≤ VmassX x N k lam := by
    unfold VmassX
    exact Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  rcases hV.lt_or_eq with hVpos | hV0
  · have hinv : ∑ a ∈ AsetX x N k lam, (1 : ℝ) / (a : ℝ) = VmassX x N k lam :=
      sum_inv_AsetX_eq_VmassX hFam (by linarith) hLgt1
    have hL : 0 ≤ C₀ * x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / VmassX x N k lam * |∑ a ∈ AsetX x N k lam, ∑ q ∈ rng x N,
          Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a)|
        ≤ 1 / VmassX x N k lam * ∑ a ∈ AsetX x N k lam, C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro a ha
          exact hP x hx N hN hNe hN1000 lam hFam W u v hWJ a ha
      _ = 1 / VmassX x N k lam * (C₀ * x * Real.log x ^ (-A) *
            ∑ a ∈ AsetX x N k lam, (1 : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum (a := C₀ * x * Real.log x ^ (-A))]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = 1 / VmassX x N k lam * (C₀ * x * Real.log x ^ (-A) * VmassX x N k lam) := by rw [hinv]
      _ = C₀ * x * Real.log x ^ (-A) := by field_simp
  · rw [← hV0, div_zero, zero_mul, abs_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end

end KcShift148.TypeI
