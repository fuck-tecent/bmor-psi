import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3App

/-!
# Steps 2 and 3 for one multiplier `a`, with an explicit error

For a generic family of rough moduli `h i`, coefficients `κ i` and weights `ω i`:
`Σ_q G_a(q) Σ_i κ_i 1_(h_i ∣ v) ω_i(v) R_z(v / h_i)` equals
`(Σ_(e ∣ Π_a, ω(e) ≤ R) μ(e)/φ(e)) Σ_q G_a(q) Σ_i κ_i ω_i(v)/φ(h_i)` (with `v = a q + N`)
up to the Brun remainder and the Bombieri-Vinogradov remainders `E(Y; h_i e)`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The truncated divisors of `Π_a`. -/
noncomputable def Dle (z : ℝ) (N : ℤ) (a R : ℕ) : Finset ℕ :=
  (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R)

noncomputable def Deq (z : ℝ) (N : ℤ) (a R : ℕ) : Finset ℕ :=
  (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1)

/-- `v = a q + N` as a natural number. -/
noncomputable def nq (N : ℤ) (a q : ℕ) : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N)

theorem coprime_a_he (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) (ha : a ≠ 0)
    (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) {h e : ℕ} (hh : h ≠ 0) (hR : Rz z h = 1)
    (he : e ∣ Pia z N a) : Nat.Coprime a (h * e) := by
  apply Nat.Coprime.mul_right
  · apply Nat.coprime_of_dvd
    intro p hp hpa hph
    have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
    have h2 := haz p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    linarith
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpe
    have := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2
    exact this (Dvd.dvd.mul_right hpa _)

theorem coprime_N_he (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z) {h e : ℕ} (hh : h ≠ 0)
    (hR : Rz z h = 1) (he : e ∣ Pia z N a) : Int.gcd N ((h * e : ℕ) : ℤ) = 1 := by
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have : Nat.Coprime N.natAbs (h * e) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_of_dvd
      intro p hp hpN hph
      have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
      have h2 := hNz p (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩)
      linarith
    · apply Nat.coprime_of_dvd
      intro p hp hpN hpe
      have := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2
      exact this (Dvd.dvd.mul_left hpN _)
  unfold Int.gcd
  rw [Int.natAbs_natCast]
  exact this

/-- Steps 2 and 3 for one multiplier, generic family of moduli. -/
theorem gen_step23 (x Y z : ℝ) (hY : 0 ≤ Y) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (ha : 1 ≤ a) (hcop : Nat.Coprime a N.natAbs) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hqN : (N.natAbs : ℝ) < (u a - N) / a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ (κ i ≠ 0 → Rz z (h i) = 1)) (Ω : ℝ) (hΩ : 0 ≤ Ω)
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
  have hNabs : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hu : (N : ℝ) < u a := by
    have : 0 < (u a - N) / a := lt_of_le_of_lt hNabs hqN
    have := (div_pos_iff_of_pos_right haR).mp this
    linarith
  have hu0 : 0 < u a := by
    have h1 : (N.natAbs : ℝ) * a < u a - N := by
      have := (lt_div_iff₀ haR).mp hqN
      linarith
    have h2 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h3 : (N.natAbs : ℝ) ≤ (N.natAbs : ℝ) * a := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    linarith
  -- Step 2
  have hQ : ∀ q ∈ rng x N, Gw N W u v a q ≠ 0 → q.Prime ∧ N.natAbs < q ∧
      ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧ nq N a q ≠ 0 := by
    intro q _ hG
    unfold Gw at hG
    have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
      by_contra hc; exact hG (if_neg hc)
    have hq1 : (u a - N) / a ≤ q := by
      rw [div_le_iff₀ haR]; linarith [hc.2.1]
    have hqN' : (N.natAbs : ℝ) < q := lt_of_lt_of_le hqN hq1
    have hpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : (0 : ℝ) ≤ (a : ℝ) * (q : ℝ) - (N.natAbs : ℝ) := by
        have : (q : ℝ) ≤ (a : ℝ) * (q : ℝ) := by
          have : (1 : ℝ) ≤ a := by exact_mod_cast ha
          nlinarith
        linarith
      have : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
      have : (0 : ℝ) < (N.natAbs : ℝ) + 1 - (N.natAbs : ℝ) := by norm_num
      nlinarith
    have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hpos
      exact_mod_cast this
    refine ⟨hc.1, by exact_mod_cast hqN', Int.toNat_of_nonneg hposZ.le, ?_⟩
    unfold nq
    omega
  have S2 := step2_sum z hz N hN a hcop R (rng x N) (Gw N W u v a) (nq N a) hQ I h κ ω hI
  -- rearrange the main part of Step 2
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
  -- Step 3 for each modulus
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
    have hR := (hI i hi).2 hκ
    have hh0 := (hI i hi).1
    have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hm1 : 1 ≤ h i * e := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hh0 (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1).ne')
    have hst := step3_term x Y hY N a ha W hW0 hW1 hWm u v hu hu0 hvx hvY (ω i) Ω hΩ
      (hω0 i hi) (hωΩ i hi) (hωm i hi) (h i * e) hm1
      (coprime_a_he z hz N a ha0 haz hh0 hR hed) (coprime_N_he z hz N hN a hNz hh0 hR hed)
    have hE : 0 ≤ 4 * Ω * (ChenCore.maxPrimeAPError Y (h i * e) +
        ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
      have h1 := PrimeBV.maxPrimeAPError_nonneg Y (h i * e)
      have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
      positivity
    calc |(ArithmeticFunction.moebius e : ℝ)| *
          |∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) -
            1 / ((h i * e).totient : ℝ) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q)|
        ≤ 1 * (4 * Ω * (ChenCore.maxPrimeAPError Y (h i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ))) :=
          mul_le_mul hμ hst (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the main term
  have hM3' : M3 = (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ) := by
    rw [hM3]
    have ht : ∀ i ∈ I, κ i ≠ 0 → ∀ e ∈ Dle z N a R,
        ((h i * e).totient : ℝ) = ((h i).totient : ℝ) * (e.totient : ℝ) := by
      intro i hi hκ e he
      have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have hc := coprime_of_rough_of_dvd_Pia z hz N a (hI i hi).1 ((hI i hi).2 hκ) hed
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
    _ ≤ _ := add_le_add S2 S3

end KcShiftP71.TypeI
