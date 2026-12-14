import Conjectures.Goldbach.KcOmegaNestedSieveBound.HarmonicFinite

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

lemma WindowHyp.windows_subset_harmonicPrimes {b : ℤ} {K : ℕ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v)
    (hx : Real.exp 100 ≤ x) (k : ℕ) (hk : k ∈ Icc 7 K) :
    W k ⊆ harmonicPrimes b ⌊3 * x⌋₊ := by
  intro p hp
  obtain ⟨hpr, ho, hb, _, hbound⟩ := h.primes k hk p (h.subset k hk hp)
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx
  have hL₀ : 1 ≤ Real.log x := by
    have hl := Real.log_le_log (Real.exp_pos 100) hx
    rw [Real.log_exp] at hl
    linarith
  have hrpow : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL₀ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpX := hbound.trans (Real.exp_le_exp.mpr hrpow)
  rw [Real.exp_log hx₀] at hpX
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hpX.trans (by linarith))⟩,
    hpr, ho, hb⟩

lemma harmonicPrimes_mass (b : ℤ) (hb : b ≠ 0) {x : ℝ}
    (hx : Real.exp 100 ≤ x) (hbx : (b.natAbs : ℝ) ≤ x) :
    |(∑ p ∈ harmonicPrimes b ⌊3 * x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x)| ≤
      Real.log (Real.log (Real.log x)) + 1612 := by
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx
  have h3 : (3 : ℝ) ≤ x := by
    exact ((by norm_num : (3 : ℝ) ≤ 100).trans KcOMS.exp10_ge_100).trans
      ((Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 100)).trans hx)
  have hx100 : (100 : ℝ) ≤ x :=
    KcOMS.exp10_ge_100.trans ((Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 100)).trans hx)
  have h3x : x ≤ 3 * x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hL3 : Real.log (3 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3]
  have hLl := Real.log_le_log hL (Real.log_le_log hx₀ h3x)
  have hLl' := Real.log_le_log (Real.log_pos (by linarith : 1 < 3 * x)) hL3
  rw [Real.log_mul (by norm_num) hL.ne'] at hLl'
  have hL100 : 100 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hx
  have hL1 : 1 < Real.log x := by linarith
  have hL2pos := Real.log_pos hL1
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLlL := Real.log_le_log (hL2pos.trans_le hLl) (show Real.log (Real.log (3 * x)) ≤
      2 * Real.log (Real.log x) by
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (by linarith : (2 : ℝ) ≤ Real.log x)
    linarith)
  rw [Real.log_mul (by norm_num) hL2pos.ne'] at hLlL
  let P := harmonicPrimes b ⌊3 * x⌋₊
  have hP : P.filter (fun p => p ≤ ⌊3 * x⌋₊) = P := filter_eq_self.mpr fun p hp =>
    (mem_Icc.mp (mem_filter.mp hp).1).2
  have hM := KcOMS.helper_Pall_Py_sum (x := 3 * x) hb (hx.trans h3x) (hbx.trans h3x)
    (3 * x) (hx100.trans h3x) le_rfl
  change |(∑ p ∈ P.filter (fun p => p ≤ ⌊3 * x⌋₊), 1 / (p : ℝ)) -
    Real.log (Real.log (3 * x))| ≤ Real.log (Real.log (Real.log (3 * x))) + 1610 at hM
  rw [hP, abs_le] at hM
  rw [abs_le]
  constructor <;> linarith only [hM.1, hM.2, hLl, hLl', hLlL, hlog2]

lemma window_color_error {b : ℤ} {K : ℕ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ}
    (h : WindowHyp b K x C W Wp v) (hK : 7 ≤ K) (hC : 1 ≤ C)
    {P : Finset ℕ} (hP : ∀ k ∈ Icc 7 K, W k ⊆ P)
    (hM : |(∑ p ∈ P, 1 / (p : ℝ)) - Real.log (Real.log x)| ≤
      Real.log (Real.log (Real.log x)) + 1612)
    (hL : 1 ≤ Real.log (Real.log x)) (i : Option (Box K)) :
    |colorMass (windowColor W) P i - targetMass v i * Real.log (Real.log x)| ≤
      (2 * C + 1) * Real.log (Real.log (Real.log x)) + 1612 := by
  let L := Real.log (Real.log x)
  have hln : 0 ≤ Real.log L := Real.log_nonneg hL
  have hCnn : 0 ≤ C * Real.log L := mul_nonneg (by linarith) hln
  have hk : K ∈ Icc 7 K := mem_Icc.mpr ⟨hK, le_rfl⟩
  cases i with
  | none =>
    have hf : colorFiber (windowColor (K := K) W) P none = P \ W K := by
      ext p
      simp only [colorFiber, mem_filter, Finset.mem_sdiff, windowColor_none hK h]
    unfold colorMass
    rw [hf, targetMass, abs_le]
    have hs := sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) (hP K hk)
    have hWK := abs_le.mp (h.mass K hk)
    have hM' := abs_le.mp hM
    change -((2 * C + 1) * Real.log L + 1612) ≤ _ ∧ _ ≤ _
    constructor <;> linarith only [hs, hWK.1, hWK.2, hM'.1, hM'.2, hCnn]
  | some k =>
    have hk' := mem_Icc.mp k.property
    by_cases h7 : (k : ℕ) = 7
    · have hf : colorFiber (windowColor W) P (some k) = W k := by
        ext p
        simp only [colorFiber, mem_filter, windowColor_some h p k, h7, true_or, and_true]
        exact ⟨And.right, fun hp => ⟨hP 7 (mem_Icc.mpr ⟨le_rfl, hK⟩) hp, hp⟩⟩
      unfold colorMass
      rw [hf, targetMass, increment, if_pos h7]
      have hm := h.mass k k.property
      rw [h7] at hm ⊢
      exact hm.trans (by change C * Real.log L ≤ _; linarith only [hCnn, hln])
    · have hkpred : (k : ℕ) - 1 ∈ Icc 7 K := mem_Icc.mpr ⟨by omega, by omega⟩
      have hf : colorFiber (windowColor W) P (some k) = W k \ W ((k : ℕ) - 1) := by
        ext p
        simp only [colorFiber, mem_filter, Finset.mem_sdiff, windowColor_some h p k, h7, false_or]
        exact ⟨And.right, fun hp => ⟨hP k k.property hp.1, hp⟩⟩
      have hs := sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ))
        (h.window_mono (mem_Icc.mp hkpred).1 (by omega) hk'.2)
      have hWk := abs_le.mp (h.mass k k.property)
      have hWp := abs_le.mp (h.mass ((k : ℕ) - 1) hkpred)
      unfold colorMass
      rw [hf, targetMass, increment, if_neg h7, abs_le]
      constructor <;> linarith only [hs, hWk.1, hWk.2, hWp.1, hWp.2, hln]

end
end KcNestedSieve
