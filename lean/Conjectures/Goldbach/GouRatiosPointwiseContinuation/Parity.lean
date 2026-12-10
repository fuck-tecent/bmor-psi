import Mathlib

open scoped BigOperators Classical
open Complex DirichletCharacter

namespace GouParityRecovery
noncomputable section

def gamma (e : ℕ) (s : ℂ) := Complex.Gammaℝ (s + e)
def h (q e : ℕ) (a b : ℂ) :=
  (q : ℂ) ^ (a + b - 1) * gamma e a * gamma e b /
    (gamma e (1-a) * gamma e (1-b))

theorem inv_gamma {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ⁻¹ s = DirichletCharacter.gammaFactor χ s := by
  rcases χ.even_or_odd with he | ho
  · have hi : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from he, inv_one]
    rw [he.gammaFactor_def, hi.gammaFactor_def]
  · have hi : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from ho]
      norm_num
    rw [ho.gammaFactor_def, hi.gammaFactor_def]

theorem gamma_parity {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s = gamma (if χ.Even then 0 else 1) s := by
  classical
  rcases χ.even_or_odd with he | ho
  · simp [he, he.gammaFactor_def, gamma]
  · simp [ho.not_even, ho.gammaFactor_def, gamma]

theorem reflected_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q ≠ 1) (hp : χ.IsPrimitive) (a b : ℂ)
    (ha : DirichletCharacter.gammaFactor χ a ≠ 0)
    (hb : DirichletCharacter.gammaFactor χ b ≠ 0) :
    χ.LFunction (1-b) * χ⁻¹.LFunction (1-a) =
      h q (if χ.Even then 0 else 1) a b * χ.LFunction a * χ⁻¹.LFunction b := by
  classical
  rw [χ.LFunction_eq_completed_div_gammaFactor (1-b) (Or.inr hq),
    χ⁻¹.LFunction_eq_completed_div_gammaFactor (1-a) (Or.inr hq),
    hp.completedLFunction_one_sub b, hp.inv.completedLFunction_one_sub a]
  rw [inv_inv, inv_gamma]
  have heqa := χ.LFunction_eq_completed_div_gammaFactor a (Or.inr hq)
  have heqb := χ⁻¹.LFunction_eq_completed_div_gammaFactor b (Or.inr hq)
  rw [inv_gamma] at heqb
  have hca : χ.completedLFunction a = χ.LFunction a * χ.gammaFactor a := by
    exact (eq_div_iff ha).mp heqa |>.symm
  have hcb : χ⁻¹.completedLFunction b = χ⁻¹.LFunction b * χ.gammaFactor b := by
    exact (eq_div_iff hb).mp heqb |>.symm
  rw [hca, hcb]
  have hroot := rootNumber_mul_rootNumber_inv hp
  have hpow : (q : ℂ) ^ (b - 1/2) * (q : ℂ) ^ (a - 1/2) =
      (q : ℂ) ^ (a+b-1) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast NeZero.ne q)]
    congr 1 <;> ring
  unfold h
  rw [← gamma_parity χ a, ← gamma_parity χ b,
    ← gamma_parity χ (1-a), ← gamma_parity χ (1-b)]
  calc
    _ = ((q : ℂ) ^ (b-1/2) * (q : ℂ) ^ (a-1/2)) *
        (χ.rootNumber * χ⁻¹.rootNumber) * χ.gammaFactor a * χ.gammaFactor b /
        (χ.gammaFactor (1-a) * χ.gammaFactor (1-b)) * χ.LFunction a * χ⁻¹.LFunction b := by ring
    _ = _ := by rw [hpow, hroot]; ring

def prim (q : ℕ) [NeZero q] := Finset.univ.filter
  (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
def ratio (q : ℕ) [NeZero q] (a b s t : ℂ) :=
  ∑ χ ∈ prim q, χ.LFunction a * χ⁻¹.LFunction b /
    (χ.LFunction s * χ⁻¹.LFunction t)
def parityRatio (q : ℕ) [NeZero q] (a b s t : ℂ) :=
  ∑ χ ∈ prim q, χ (-1) * (χ.LFunction a * χ⁻¹.LFunction b /
    (χ.LFunction s * χ⁻¹.LFunction t))

theorem parity_recovery {q : ℕ} [NeZero q] (hq : q ≠ 1) (a b s t : ℂ)
    (hg : ∀ χ ∈ prim q, χ.gammaFactor a ≠ 0 ∧ χ.gammaFactor b ≠ 0)
    (hne : h q 0 a b - h q 1 a b ≠ 0) :
    parityRatio q a b s t =
      (2 * ratio q (1-b) (1-a) s t -
        (h q 0 a b + h q 1 a b) * ratio q a b s t) /
        (h q 0 a b - h q 1 a b) := by
  apply (eq_div_iff hne).mpr
  unfold parityRatio ratio
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ hc
  have hp : χ.IsPrimitive := (Finset.mem_filter.mp hc).2
  rw [reflected_pair χ hq hp a b (hg χ hc).1 (hg χ hc).2]
  rcases χ.even_or_odd with he | ho
  · rw [if_pos he, show χ (-1) = 1 from he]
    ring
  · rw [if_neg ho.not_even, show χ (-1) = -1 from ho]
    ring


theorem gamma_ratio_even {a : ℂ} (ha : 0 < a.re) :
    gamma 0 a / gamma 0 (1-a) = Complex.Gammaℂ a * Complex.cos (Real.pi*a/2) := by
  simp only [gamma, Nat.cast_zero, add_zero]
  apply Complex.Gammaℝ_div_Gammaℝ_one_sub
  intro n hn
  have := congrArg Complex.re hn
  simp at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem gamma_ratio_odd {a : ℂ} (ha : 0 < a.re) :
    gamma 1 a / gamma 1 (1-a) = Complex.Gammaℂ a * Complex.sin (Real.pi*a/2) := by
  have hn : ∀ n : ℕ, a ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hg : Complex.Gammaℝ (a+1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  simp only [gamma, Nat.cast_one]
  rw [show 1-a+1 = 2-a by ring, div_eq_mul_inv, Complex.inv_Gammaℝ_two_sub hn]
  field_simp

theorem parity_denominator {q : ℕ} (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    h q 0 a b - h q 1 a b = (q : ℂ) ^ (a+b-1) *
      Complex.Gammaℂ a * Complex.Gammaℂ b * Complex.cos (Real.pi*(a+b)/2) := by
  have hr e : h q e a b = (q : ℂ) ^ (a+b-1) *
      (gamma e a / gamma e (1-a)) * (gamma e b / gamma e (1-b)) := by
    unfold h
    ring
  rw [hr 0, hr 1, gamma_ratio_even ha, gamma_ratio_even hb,
    gamma_ratio_odd ha, gamma_ratio_odd hb,
    show (Real.pi : ℂ)*(a+b)/2 = Real.pi*a/2 + Real.pi*b/2 by ring,
    Complex.cos_add]
  ring

theorem parity_denominator_ne {q : ℕ} [NeZero q] {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re)
    (hlo : 1 < a.re + b.re) (hhi : a.re + b.re < 2) :
    h q 0 a b - h q 1 a b ≠ 0 := by
  rw [parity_denominator a b ha hb]
  have hg (z : ℂ) (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q)))
      (hg a ha)) (hg b hb)
  intro hc
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hr := congrArg Complex.re hk
  simp at hr
  have heq : a.re + b.re = 2*(k:ℝ)+1 := by nlinarith [Real.pi_pos]
  have hkp : (0:ℝ) < k := by linarith
  have hkl : (k:ℝ) < 1 := by linarith
  have : (0:ℤ) < k := by exact_mod_cast hkp
  have : k < (1:ℤ) := by exact_mod_cast hkl
  omega


theorem parity_numerator {q : ℕ} (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    h q 0 a b + h q 1 a b = (q : ℂ) ^ (a+b-1) *
      Complex.Gammaℂ a * Complex.Gammaℂ b * Complex.cos (Real.pi*(a-b)/2) := by
  have hr e : h q e a b = (q : ℂ) ^ (a+b-1) *
      (gamma e a / gamma e (1-a)) * (gamma e b / gamma e (1-b)) := by
    unfold h
    ring
  rw [hr 0, hr 1, gamma_ratio_even ha, gamma_ratio_even hb,
    gamma_ratio_odd ha, gamma_ratio_odd hb,
    show (Real.pi : ℂ)*(a-b)/2 = Real.pi*a/2 - Real.pi*b/2 by ring,
    Complex.cos_sub]
  ring

theorem parity_quotient {q : ℕ} [NeZero q] {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    (h q 0 a b + h q 1 a b) / (h q 0 a b - h q 1 a b) =
      Complex.cos (Real.pi*(a-b)/2) / Complex.cos (Real.pi*(a+b)/2) := by
  have hg (z : ℂ) (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  rw [parity_numerator a b ha hb, parity_denominator a b ha hb]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q))) (hg a ha)) (hg b hb))

def mellinWeight (K : ℂ → ℂ) (a b : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a+b) * K (a+b)

/-- At the center, cancellation removes the individual gamma factors before estimating errors. -/
theorem weighted_parity_reciprocal {q : ℕ} [NeZero q] {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (K : ℂ → ℂ) :
    mellinWeight K a b / (h q 0 a b - h q 1 a b) =
      (2 * Real.pi : ℂ) ^ (a+b) * K (a+b) /
        (4 * (q : ℂ) ^ (a+b-1) * Complex.Gamma (a+b) *
          Complex.cos (Real.pi*(a+b)/2)) := by
  have hga : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  rw [parity_denominator a b ha hb]
  unfold mellinWeight
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  have hid : (2 * (2 * Real.pi : ℂ) ^ (-a) * Complex.Gamma a) *
      (2 * (2 * Real.pi : ℂ) ^ (-b) * Complex.Gamma b) =
      4 * (2 * Real.pi : ℂ) ^ (-(a+b)) * Complex.Gamma a * Complex.Gamma b := by
    rw [show -(a+b) = -a + -b by ring, Complex.cpow_add _ _ hp]
    ring
  rw [show (q : ℂ) ^ (a+b-1) * (2 * (2 * Real.pi : ℂ)^(-a) * Complex.Gamma a) *
      (2 * (2 * Real.pi : ℂ)^(-b) * Complex.Gamma b) =
      (q : ℂ) ^ (a+b-1) * ((2 * (2 * Real.pi : ℂ)^(-a) * Complex.Gamma a) *
      (2 * (2 * Real.pi : ℂ)^(-b) * Complex.Gamma b)) by ring, hid, Complex.cpow_neg]
  have he : (2 * Real.pi : ℂ) ^ (a+b) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp
  <;> ring

end
end GouParityRecovery
