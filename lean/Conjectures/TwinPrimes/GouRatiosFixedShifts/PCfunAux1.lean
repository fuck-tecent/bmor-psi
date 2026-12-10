import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.PCfunAux1 in Goldbach-Proofs, revision a072e191a. -/

/-!
Elementary estimates for the prime sum in `Pfun` and the Euler product in `Cfun`.
-/

namespace GouLegendre

namespace PCAux

open Complex

noncomputable section

/-- The summand of the prime sum in `Pfun`. -/
def PT (p : ℕ) (z : ℂ) : ℂ := if Nat.Prime p then
    ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 else 0

/-- The Euler factor of `Aker (-z) 0 0 z`, minus one. -/
def EF (p : ℕ) (z : ℂ) : ℂ := if Nat.Prime p then
    -(((p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)) ^ 2 / (1 - (p : ℂ) ^ (-1 : ℂ)) ^ 2) else 0

lemma two_rpow_neg_half_le : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  calc (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 3 / 4 := by norm_num

lemma prime_rpow_le {p : ℕ} (hp : p.Prime) {κ x : ℝ} (hκ : 0 < κ) (hx : -1 / 2 + κ ≤ x) :
    (p : ℝ) ^ (-1 - x) ≤ (p : ℝ) ^ (-1 / 2 - κ) ∧ (p : ℝ) ^ (-1 - x) ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) ^ (-1 - x) ≤ (p : ℝ) ^ (-1 / 2 - κ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-1 / 2 - κ) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : (p : ℝ) ^ (-(1 / 2) : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  exact ⟨h1, by linarith [two_rpow_neg_half_le]⟩

lemma norm_prime_cpow {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ‖(p : ℂ) ^ (-1 - z)‖ = (p : ℝ) ^ (-1 - z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp

lemma norm_prime_cpow_neg_one {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-1 : ℂ)‖ = (p : ℝ) ^ (-1 : ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp

lemma prime_rpow_neg_one_le {p : ℕ} (hp : p.Prime) : (p : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Real.rpow_neg_one]
  calc (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    _ = 1 / 2 := by norm_num

lemma one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : -1 / 2 < z.re) :
    1 - (p : ℂ) ^ (-1 - z) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-1 - z) = 1 := (sub_eq_zero.mp h).symm
  have h2 := norm_prime_cpow hp z
  rw [h1, norm_one] at h2
  have hκ : 0 < z.re + 1 / 2 := by linarith
  have h3 := (prime_rpow_le hp hκ (by linarith : -1 / 2 + (z.re + 1 / 2) ≤ z.re)).2
  linarith

lemma one_sub_prime_inv_ne_zero {p : ℕ} (hp : p.Prime) : 1 - (p : ℂ) ^ (-1 : ℂ) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-1 : ℂ) = 1 := (sub_eq_zero.mp h).symm
  have h2 := norm_prime_cpow_neg_one hp
  rw [h1, norm_one] at h2
  have h3 := prime_rpow_neg_one_le hp
  linarith

lemma PT_norm_le {κ : ℝ} (hκ : 0 < κ) (p : ℕ) {z : ℂ} (hz : -1 / 2 + κ ≤ z.re) :
    ‖PT p z‖ ≤ 64 / κ ^ 2 * (p : ℝ) ^ (-1 - κ) := by
  by_cases hp : p.Prime
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    obtain ⟨h1, h2⟩ := prime_rpow_le hp hκ hz
    have hx : ‖(p : ℂ) ^ (-1 - z)‖ = (p : ℝ) ^ (-1 - z.re) := norm_prime_cpow hp z
    have hden : 1 / 4 ≤ ‖1 - (p : ℂ) ^ (-1 - z)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-1 - z))
      rw [norm_one, hx] at this
      linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hlog : Real.log p ≤ (p : ℝ) ^ (κ / 2) / (κ / 2) :=
      Real.log_le_rpow_div hp0.le (by linarith)
    have hy0 : 0 ≤ (p : ℝ) ^ (-1 - z.re) := Real.rpow_nonneg hp0.le _
    have hbase : ‖(Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))‖ ≤
        (p : ℝ) ^ (κ / 2) / (κ / 2) * (p : ℝ) ^ (-1 / 2 - κ) * 4 := by
      rw [norm_div, norm_mul, hx, Complex.norm_real, Real.norm_of_nonneg hlog0]
      rw [div_le_iff₀ (by linarith)]
      calc Real.log p * (p : ℝ) ^ (-1 - z.re)
          ≤ (p : ℝ) ^ (κ / 2) / (κ / 2) * (p : ℝ) ^ (-1 / 2 - κ) :=
            mul_le_mul hlog h1 hy0 (by positivity)
        _ = (p : ℝ) ^ (κ / 2) / (κ / 2) * (p : ℝ) ^ (-1 / 2 - κ) * 4 * (1 / 4) := by ring
        _ ≤ (p : ℝ) ^ (κ / 2) / (κ / 2) * (p : ℝ) ^ (-1 / 2 - κ) * 4 *
              ‖1 - (p : ℂ) ^ (-1 - z)‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have hPT : PT p z =
        ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 := by
      rw [PT, ite_eq_left hp]
    rw [hPT, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hbase 2).trans (le_of_eq ?_)
    have e1 : ((p : ℝ) ^ (κ / 2)) ^ 2 = (p : ℝ) ^ κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1
      push_cast
      ring
    have e2 : ((p : ℝ) ^ (-1 / 2 - κ)) ^ 2 = (p : ℝ) ^ (-1 - 2 * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1
      push_cast
      ring
    have e3 : (p : ℝ) ^ κ * (p : ℝ) ^ (-1 - 2 * κ) = (p : ℝ) ^ (-1 - κ) := by
      rw [← Real.rpow_add hp0]
      congr 1
      ring
    rw [← e3, ← e1, ← e2]
    field_simp
    ring
  · have h0 : PT p z = 0 := by rw [PT, ite_eq_right hp]
    rw [h0, norm_zero]
    positivity

lemma EF_norm_le {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (p : ℕ) {z : ℂ}
    (hz : -1 / 2 + κ ≤ z.re) :
    ‖EF p z‖ ≤ 16 * (p : ℝ) ^ (-1 - 2 * κ) := by
  by_cases hp : p.Prime
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    obtain ⟨h1, _⟩ := prime_rpow_le hp hκ hz
    have hx : ‖(p : ℂ) ^ (-1 - z)‖ = (p : ℝ) ^ (-1 - z.re) := norm_prime_cpow hp z
    have hq : ‖(p : ℂ) ^ (-1 : ℂ)‖ = (p : ℝ) ^ (-1 : ℝ) := norm_prime_cpow_neg_one hp
    have hq1 : (p : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := prime_rpow_neg_one_le hp
    have hq2 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-1 / 2 - κ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hnum : ‖(p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)‖ ≤ 2 * (p : ℝ) ^ (-1 / 2 - κ) := by
      have := norm_sub_le ((p : ℂ) ^ (-1 - z)) ((p : ℂ) ^ (-1 : ℂ))
      rw [hx, hq] at this
      linarith
    have hden : 1 / 2 ≤ ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-1 : ℂ))
      rw [norm_one, hq] at this
      linarith
    have hEF : EF p z =
        -(((p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)) ^ 2 / (1 - (p : ℂ) ^ (-1 : ℂ)) ^ 2) := by
      rw [EF, ite_eq_left hp]
    rw [hEF, norm_neg, norm_div, norm_pow, norm_pow]
    have e2 : ((p : ℝ) ^ (-1 / 2 - κ)) ^ 2 = (p : ℝ) ^ (-1 - 2 * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1
      push_cast
      ring
    have hn2 : ‖(p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)‖ ^ 2 ≤ 4 * (p : ℝ) ^ (-1 - 2 * κ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hnum 2).trans (le_of_eq ?_)
      rw [mul_pow, e2]
      norm_num
    have hd2 : 1 / 4 ≤ ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hden 2
    have hA : 0 ≤ (p : ℝ) ^ (-1 - 2 * κ) := Real.rpow_nonneg hp0.le _
    rw [div_le_iff₀ (by linarith)]
    calc ‖(p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)‖ ^ 2 ≤ 4 * (p : ℝ) ^ (-1 - 2 * κ) := hn2
      _ = 16 * (p : ℝ) ^ (-1 - 2 * κ) * (1 / 4) := by ring
      _ ≤ 16 * (p : ℝ) ^ (-1 - 2 * κ) * ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
  · have h0 : EF p z = 0 := by rw [EF, ite_eq_right hp]
    rw [h0, norm_zero]
    positivity

lemma summable_PT_bound {κ : ℝ} (hκ : 0 < κ) :
    Summable fun p : ℕ => 64 / κ ^ 2 * (p : ℝ) ^ (-1 - κ) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left _

lemma summable_EF_bound {κ : ℝ} (hκ : 0 < κ) :
    Summable fun p : ℕ => 16 * (p : ℝ) ^ (-1 - 2 * κ) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left _

lemma PT_differentiableAt (p : ℕ) {z : ℂ} (hz : -1 / 2 < z.re) :
    DifferentiableAt ℂ (PT p) z := by
  by_cases hp : p.Prime
  · have hfun : PT p = fun z : ℂ =>
        ((Real.log p : ℂ) * (p : ℂ) ^ (-1 - z) / (1 - (p : ℂ) ^ (-1 - z))) ^ 2 := by
      funext w
      rw [PT, ite_eq_left hp]
    rw [hfun]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h0 : DifferentiableAt ℂ (fun w : ℂ => -1 - w) z := by fun_prop
    have hx : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 - w)) z :=
      h0.const_cpow (Or.inl hp0)
    have hne : 1 - (p : ℂ) ^ (-1 - z) ≠ 0 := one_sub_prime_cpow_ne_zero hp hz
    have hnum : DifferentiableAt ℂ (fun w : ℂ => (Real.log p : ℂ) * (p : ℂ) ^ (-1 - w)) z :=
      (differentiableAt_const _).mul hx
    have hden : DifferentiableAt ℂ (fun w : ℂ => 1 - (p : ℂ) ^ (-1 - w)) z :=
      (differentiableAt_const _).sub hx
    exact (hnum.div hden hne).pow 2
  · have hfun : PT p = fun _ : ℂ => (0 : ℂ) := by
      funext w
      rw [PT, ite_eq_right hp]
    rw [hfun]
    exact differentiableAt_const _

lemma EF_differentiable (p : ℕ) : Differentiable ℂ (EF p) := by
  by_cases hp : p.Prime
  · have hfun : EF p = fun z : ℂ =>
        -(((p : ℂ) ^ (-1 - z) - (p : ℂ) ^ (-1 : ℂ)) ^ 2 / (1 - (p : ℂ) ^ (-1 : ℂ)) ^ 2) := by
      funext w
      rw [EF, ite_eq_left hp]
    rw [hfun]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    intro z
    have h0 : DifferentiableAt ℂ (fun w : ℂ => -1 - w) z := by fun_prop
    have hx : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 - w)) z :=
      h0.const_cpow (Or.inl hp0)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 - w) - (p : ℂ) ^ (-1 : ℂ)) z :=
      hx.sub (differentiableAt_const _)
    exact ((h1.pow 2).div_const _).neg
  · have hfun : EF p = fun _ : ℂ => (0 : ℂ) := by
      funext w
      rw [EF, ite_eq_right hp]
    rw [hfun]
    exact differentiable_const _

lemma aker_factor_eq {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ((1 - (p : ℂ) ^ (-1 - ((0 : ℂ) + z))) *
        (1 - (p : ℂ) ^ (-1 - ((0 : ℂ) + 0)) - (p : ℂ) ^ (-1 - (-z + z)) +
          (p : ℂ) ^ (-1 - ((0 : ℂ) + z)))) /
      ((1 - (p : ℂ) ^ (-1 - ((0 : ℂ) + 0))) * (1 - (p : ℂ) ^ (-1 - (-z + z)))) =
    1 + EF p z := by
  have e1 : (-1 - ((0 : ℂ) + z)) = -1 - z := by ring
  have e2 : (-1 - ((0 : ℂ) + 0)) = -1 := by ring
  have e3 : (-1 - (-z + z)) = (-1 : ℂ) := by ring
  rw [e1, e2, e3, EF, ite_eq_left hp]
  have hq : 1 - (p : ℂ) ^ (-1 : ℂ) ≠ 0 := one_sub_prime_inv_ne_zero hp
  field_simp
  ring

lemma Aker_eq_EF (z : ℂ) : Aker (-z) 0 0 z = ∏' p : ℕ, (1 + EF p z) := by
  unfold Aker
  refine tprod_congr fun p => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    exact aker_factor_eq hp z
  · rw [ite_eq_right hp, EF, ite_eq_right hp, add_zero]

/-- A norm bound for an infinite product of the form `∏ (1 + f i)`. -/
lemma norm_tprod_one_add_le {f : ℕ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ i, ‖f i‖ ≤ u i) :
    ‖∏' i, (1 + f i)‖ ≤ Real.exp (∑' i, u i) := by
  have hsn : Summable fun i => ‖f i‖ := hu.of_nonneg_of_le (fun i => norm_nonneg _) hf
  have hm : Multipliable fun i => 1 + f i := multipliable_one_add_of_summable hsn
  have ht := hm.hasProd.tendsto_prod_nat
  refine le_of_tendsto' ht.norm fun n => ?_
  have h1 := Finset.norm_prod_one_add_sub_one_le (Finset.range n) f
  have h2 : ‖∏ i ∈ Finset.range n, (1 + f i)‖ ≤
      ‖∏ i ∈ Finset.range n, (1 + f i) - 1‖ + 1 := by
    simpa using norm_add_le (∏ i ∈ Finset.range n, (1 + f i) - 1) 1
  have h3 : ∑ i ∈ Finset.range n, ‖f i‖ ≤ ∑' i, u i :=
    (Finset.sum_le_sum fun i _ => hf i).trans
      (hu.sum_le_tsum _ fun i _ => (norm_nonneg _).trans (hf i))
  have h4 := Real.exp_le_exp.mpr h3
  linarith

end

end PCAux

end GouLegendre
