import Conjectures.Goldbach.KcOmegaMertensSmooth.Rankin

open Finset Real
open scoped BigOperators

noncomputable section
namespace KcSmooth

lemma sum_sq_le (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
    (κ : ℕ → ℝ) (hκ0 : ∀ p ∈ E, 0 ≤ κ p)
    (hκ : ∀ p ∈ E, κ p ≤ Real.exp 1) :
    ∑ p ∈ E, κ p^2/(p : ℝ)^2 ≤ 2*(Real.exp 1)^2 := by
  have he : E ⊆ Finset.Ioo 0 (E.sup id+1) := by
    intro p hp
    exact Finset.mem_Ioo.mpr ⟨(hE p hp).pos, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  calc ∑ p ∈ E, κ p^2/(p : ℝ)^2
      ≤ ∑ p ∈ E, (Real.exp 1)^2*((p : ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hκ0 p hp) (hκ p hp) 2) (inv_nonneg.mpr (sq_nonneg _))
    _ = (Real.exp 1)^2*(∑ p ∈ E, ((p : ℝ)^2)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ (Real.exp 1)^2*(∑ p ∈ Finset.Ioo 0 (E.sup id+1), ((p : ℝ)^2)⁻¹) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (E.sup id+1)
      norm_num at h
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp 1))]

def boundConst (R U Θ C : ℝ) : ℝ :=
  Real.exp 2 * Real.exp (R*C) * Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))

lemma finite_bound (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (R U Θ C m z B : ℝ) (r' : ℕ)
    (hb : b ≠ 0) (hR : 0 < R) (hU : 0 < U) (hΘ : 0 < Θ) (hΘ1 : Θ < 1)
    (hC : 1 ≤ C) (hm : 0 < m) (hz0 : 0 ≤ z) (hz1 : z < 1) (hB : 0 < B)
    (hr : (r' : ℝ) ≤ R*m)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hκe : ∀ p ∈ E, κ p ≤ Real.exp 1)
    (hκ2 : κ 2 ≤ Real.exp 1)
    (hsum : ∑ p ∈ E, tp b p*κ p ≤ (1-z)*m+C)
    (hord : flat = false → z ≤ 1-R/U ∧ ∀ p ∈ E, tp b p ≠ 0 → κ p*U ≤ Θ*(p : ℝ))
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → B ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    B * mr flat b (r'+vp b) S ≤
      Real.exp 1 * Real.exp (R*C) * Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ)) *
        Real.exp (-z*(r' : ℝ)) * (m^r'/(r'.factorial : ℝ)) := by
  let n := (1-z)*m+C
  let υ := R/(1-z)
  have hn : 0 < n := by dsimp [n]; nlinarith [mul_pos (by linarith : 0 < 1-z) hm]
  have hυ : 0 < υ := div_pos hR (by linarith)
  have hrn : (r' : ℝ) ≤ υ*n := by
    have he : υ*((1-z)*m) = R*m := by dsimp [υ]; field_simp
    have hC0 : 0 ≤ C := by linarith
    have hmul := mul_nonneg hυ.le hC0
    dsimp [n]
    nlinarith
  have hυU : flat = false → υ ≤ U := by
    intro hf
    have hz := (hord hf).1
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).mpr
    have h := (div_le_iff₀ hU).mp (show R/U ≤ 1-z by linarith)
    nlinarith
  have hmom := moment_bound flat b E κ n υ Θ r' hb hE h2 hκ hn hsum (by
    intro hf
    refine ⟨hυ, hΘ, hΘ1, hrn, ?_⟩
    intro p hp htp
    exact (mul_le_mul_of_nonneg_left (hυU hf) (le_trans (by norm_num) (hκ p hp))).trans ((hord hf).2 p hp htp))
  have htr := transfer flat b E S κ (r'+vp b) B hB hE hκ hs hprod
  have hpref : (if Even b then 1 else κ 2/2) ≤ Real.exp 1 := by
    split_ifs
    · exact Real.one_le_exp (by norm_num)
    · linarith [Real.exp_pos (1 : ℝ)]
  have hpref0 : 0 ≤ (if Even b then 1 else κ 2/2) := by
    split_ifs with he
    · norm_num
    · have h2E := h2 (Int.not_even_iff_odd.mp he)
      have h := hκ 2 h2E
      linarith
  have hcor : (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) ≤
      Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ)) := by
    cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Real.exp_le_exp.mpr
      have hsq := sum_sq_le E hE κ (fun p hp => le_trans (by norm_num) (hκ p hp)) hκe
      have huv := pow_le_pow_left₀ hυ.le (hυU rfl) 2
      have h00 : 0 ≤ ∑ p ∈ E, κ p^2/(p : ℝ)^2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      calc υ^2/(1-Θ)*(∑ p ∈ E, κ p^2/(p : ℝ)^2)
          ≤ U^2/(1-Θ)*(2*(Real.exp 1)^2) := by gcongr
        _ = _ := by ring
    · simp only [↓reduceIte]
      apply Real.one_le_exp
      positivity
  have hfac0 : 0 ≤ n^r'/(r'.factorial : ℝ) := by positivity
  have hcor0 : 0 ≤ (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) := by
    split_ifs <;> positivity
  have hpower := power_factorial_bound m C z R r' hm (by linarith) hz1.le hr
  have hmom' := hmom.trans (mul_le_mul (mul_le_mul hpref hpower hfac0 (Real.exp_pos _).le) hcor hcor0 (by positivity))
  calc B * mr flat b (r'+vp b) S ≤ _ := htr.trans hmom'
    _ = _ := by ring

lemma finite_rankin_bound (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (R U Θ C m z u : ℝ) (r' : ℕ)
    (hb : b ≠ 0) (hR : 0 < R) (hU : 0 < U) (hΘ : 0 < Θ) (hΘ1 : Θ < 1)
    (hC : 1 ≤ C) (hm : 0 < m) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hr : (r' : ℝ) ≤ R*m)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hκe : ∀ p ∈ E, κ p ≤ Real.exp 1)
    (hκ2 : κ 2 ≤ Real.exp 1)
    (hsum : ∑ p ∈ E, tp b p*κ p ≤ (1-z)*m+C)
    (hord : flat = false → z ≤ 1-R/U ∧ ∀ p ∈ E, tp b p ≠ 0 → κ p*U ≤ Θ*(p : ℝ))
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → Real.exp (u-1) ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    mr flat b (r'+vp b) S ≤ boundConst R U Θ C * Real.exp (-u) *
      Real.exp (-z*(r' : ℝ)) * (m^r'/(r'.factorial : ℝ)) := by
  have h := finite_bound flat b E S κ R U Θ C m z (Real.exp (u-1)) r' hb hR hU hΘ hΘ1 hC hm hz0 hz1
    (Real.exp_pos _) hr hE h2 hκ hκe hκ2 hsum hord hs hprod
  apply le_of_mul_le_mul_left ?_ (Real.exp_pos (u-1))
  have he : Real.exp (u-1)*(Real.exp 2*Real.exp (-u)) = Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  convert h using 1
  dsimp [boundConst]
  calc Real.exp (u-1)*(Real.exp 2*Real.exp (R*C)*Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))*Real.exp (-u)*
      Real.exp (-z*(r' : ℝ))*(m^r'/(r'.factorial : ℝ)))
      = (Real.exp (u-1)*(Real.exp 2*Real.exp (-u)))*
        (Real.exp (R*C)*Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))*Real.exp (-z*(r' : ℝ))*(m^r'/(r'.factorial : ℝ))) := by ring
    _ = _ := by rw [he]; ring

end KcSmooth
