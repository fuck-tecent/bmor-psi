import Conjectures.Goldbach.KcOmegaMertensSmooth.Coefficients

open Finset Real Filter
open scoped BigOperators Topology

noncomputable section
namespace KcSmooth

def rankin (a : ℝ) (p : ℕ) : ℝ := Real.exp (a * Real.log (p : ℝ))

lemma tp_nonneg (b : ℤ) (p : ℕ) : 0 ≤ tp b p := by
  unfold tp
  split_ifs with h2 hodd hp
  · positivity
  · rfl
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    exact div_nonneg (by linarith) (by nlinarith)
  · rfl

lemma rankin_one_le (a : ℝ) (ha : 0 ≤ a) (p : ℕ) : 1 ≤ rankin a p := by
  apply Real.one_le_exp
  exact mul_nonneg ha (Real.log_natCast_nonneg _)

lemma rankin_le_e (a : ℝ) (p : ℕ) (h : a * Real.log (p : ℝ) ≤ 1) :
    rankin a p ≤ Real.exp 1 := Real.exp_le_exp.mpr h

lemma sum_rankin_le (b : ℤ) (E : Finset ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hE : ∀ p ∈ E, a * Real.log (p : ℝ) ≤ 1) :
    ∑ p ∈ E, tp b p * rankin a p ≤
      (∑ p ∈ E, tp b p) + 2*a*(∑ p ∈ E, tp b p * Real.log (p : ℝ)) := by
  calc ∑ p ∈ E, tp b p * rankin a p
      ≤ ∑ p ∈ E, tp b p * (1+2*a*Real.log (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h0 := mul_nonneg ha (Real.log_natCast_nonneg p)
        have h := Real.abs_exp_sub_one_le (x := a * Real.log (p : ℝ))
          (by rw [abs_of_nonneg h0]; exact hE p hp)
        rw [abs_of_nonneg h0] at h
        apply mul_le_mul_of_nonneg_left _ (tp_nonneg ..)
        unfold rankin
        linarith [(le_abs_self (Real.exp (a * Real.log (p : ℝ))-1)).trans h]
    _ = _ := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring

lemma rankin_prod (a : ℝ) (d : ℕ) (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (rankin a p)^d.factorization p =
      Real.exp (a * Real.log (d : ℝ)) := by
  have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ)^d.factorization p := by
    exact_mod_cast (show d = ∏ p ∈ d.primeFactors, p^d.factorization p from by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hd).symm)
  have hlog : Real.log (d : ℝ) = ∑ p ∈ d.primeFactors,
      (d.factorization p : ℝ)*Real.log (p : ℝ) := by
    rw [hdprod, Real.log_prod]
    · simp [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  simp only [rankin, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  rw [hlog, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma rankin_large (a y z : ℝ) (d : ℕ) (hd : 1 ≤ d) (ha : 0 ≤ a)
    (hy : 0 < y) (hz : y^z ≤ (d : ℝ)) :
    Real.exp (a*z*Real.log y) ≤ ∏ p ∈ d.primeFactors, rankin a p ^ d.factorization p := by
  rw [rankin_prod a d (by omega)]
  apply Real.exp_le_exp.mpr
  have h := Real.log_le_log (Real.rpow_pos_of_pos hy z) hz
  rw [Real.log_rpow hy] at h
  nlinarith [mul_le_mul_of_nonneg_left h ha]

lemma rankin_gap (R P : ℝ) (hR : 0 < R) (hRP : R < P) :
    ∃ Θ : ℝ, 0 < Θ ∧ Θ < 1 ∧
      ∀ᶠ L : ℝ in atTop, ∀ p : ℕ, P ≤ (p : ℝ) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 2/Real.sqrt L →
          rankin a p ≤ Real.exp 1 → rankin a p*R ≤ Θ*(p : ℝ) := by
  let Θ := (R/P+1)/2
  have hP : 0 < P := lt_trans hR hRP
  have hdiv : 0 < R/P ∧ R/P < 1 := ⟨div_pos hR hP, (div_lt_one hP).mpr hRP⟩
  have hΘ0 : 0 < Θ := by dsimp [Θ]; linarith
  have hΘ1 : Θ < 1 := by dsimp [Θ]; linarith
  have hstrict : R < Θ*P := by dsimp [Θ]; field_simp; nlinarith
  let B := max P (Real.exp 1*R/Θ)
  have hlim : Tendsto (fun L : ℝ => Real.exp ((2/Real.sqrt L)*Real.log B)*R) atTop (𝓝 R) := by
    have ht : Tendsto (fun L : ℝ => 2/Real.sqrt L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have ht' : Tendsto (fun L : ℝ => (2/Real.sqrt L)*Real.log B) atTop (𝓝 0) := by
      simpa using ht.mul_const (Real.log B)
    convert ((Real.continuous_exp.tendsto 0).comp ht').mul_const R using 1 <;> simp
  refine ⟨Θ, hΘ0, hΘ1, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hstrict), eventually_gt_atTop 0] with L hL hL0
  intro p hp a ha haL hκ
  by_cases hpB : (p : ℝ) ≤ B
  · have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le hP hp
    have hlogp := Real.log_le_log hp0 hpB
    have hsqrt : 0 ≤ 2/Real.sqrt L := by positivity
    have hlogp0 := Real.log_natCast_nonneg p
    have hκB : rankin a p ≤ Real.exp ((2/Real.sqrt L)*Real.log B) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul haL hlogp hlogp0 hsqrt
    calc rankin a p*R ≤ Real.exp ((2/Real.sqrt L)*Real.log B)*R := mul_le_mul_of_nonneg_right hκB hR.le
      _ ≤ Θ*P := hL.le
      _ ≤ Θ*(p : ℝ) := mul_le_mul_of_nonneg_left hp hΘ0.le
  · have hpB' : B < (p : ℝ) := not_le.mp hpB
    have hbp : Real.exp 1*R/Θ ≤ (p : ℝ) := (le_max_right ..).trans hpB'.le
    have hmain := (div_le_iff₀ hΘ0).mp hbp
    exact (mul_le_mul_of_nonneg_right hκ hR.le).trans (by nlinarith)

end KcSmooth
