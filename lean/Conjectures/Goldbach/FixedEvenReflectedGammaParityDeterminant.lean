import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex
open scoped Real

private theorem gammaStrip (u : ℂ) (h : 0 < u.re) (k : u.re < 1) :
    sin (π * u) ≠ 0 ∧ (Gamma (1-u))⁻¹ = Gamma u * sin (π * u) / π := by
  have g := Gamma_ne_zero_of_re_pos h
  have f : Gamma (1-u) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [sub_re, one_re]
    exact sub_pos.mpr k)
  have r := Gamma_mul_Gamma_one_sub u
  have ns : sin (π * u) ≠ 0 := by
    intro e
    rw [e, div_zero] at r
    exact mul_ne_zero g f r
  refine ⟨ns, ?_⟩
  have np : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply (eq_div_iff np).mpr
  calc
    _ = (Gamma (1-u))⁻¹ * (Gamma u * Gamma (1-u) * sin (π * u)) :=
      congrArg ((Gamma (1-u))⁻¹ * ·) ((eq_div_iff ns).mp r).symm
    _ = _ := by field_simp

private theorem gammaPower (x : ℂ) :
    ((1 : ℂ)/π)^(1/2-(1-x)) * (2 : ℂ)^(1-x) * ↑(Real.sqrt π) =
      2 * (2*(π : ℂ))^(-x) * π := by
  have np : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have p : ((2 : ℂ)*π)^(-x) = (2 : ℂ)^(-x) * (π : ℂ)^(-x) := by
    simpa only [ofReal_ofNat] using
      mul_cpow_ofReal_nonneg (show (0:ℝ) ≤ 2 by norm_num) Real.pi_pos.le (-x)
  have q : ((1 : ℂ)/π)^(1/2-(1-x)) = (π : ℂ)^(-x) * ↑(Real.sqrt π) := by
    rw [one_div (π : ℂ), inv_cpow_ofReal_nonneg Real.pi_pos.le, ← cpow_neg,
      show -(1/2-(1-x)) = -x+1/2 by ring, cpow_add _ _ np, Real.sqrt_eq_rpow,
      ofReal_cpow Real.pi_pos.le, ofReal_div, ofReal_one, ofReal_ofNat]
  have t : (2 : ℂ)^(1-x) = 2 * (2 : ℂ)^(-x) := by
    rw [sub_eq_add_neg, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
  have s : (↑(Real.sqrt π) : ℂ)^2 = π := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [p, q, t]
  calc
    _ = 2 * (2 : ℂ)^(-x) * (π : ℂ)^(-x) * (↑(Real.sqrt π) : ℂ)^2 := by ring
    _ = _ := by rw [s]; ring

private theorem gammaPair (x u v : ℂ) (h : 0 < u.re) (k : u.re < 1)
    (g : Gamma v * Gamma u = Gamma (x/2) * Gamma (x/2+1/2)) :
    ((1 : ℂ)/π)^(1/2-(1-x)) * Gamma v / Gamma (1-u) =
      2 * (2*(π : ℂ))^(-x) * Gamma x * sin (π*u) := by
  rw [div_eq_mul_inv _ (Gamma _), (gammaStrip u h k).2]
  have np : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = ((1 : ℂ)/π)^(1/2-(1-x)) * (Gamma v * Gamma u) * sin (π*u) / π := by ring
    _ = ((1 : ℂ)/π)^(1/2-(1-x)) * (2 : ℂ)^(1-x) * ↑(Real.sqrt π) *
        Gamma x * sin (π*u) / π := by
      rw [g, Gamma_mul_Gamma_add_half, show 2 * (x/2) = x by ring]
      ring
    _ = _ := by rw [gammaPower]; field_simp

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.FixedEvenReflectedGammaParityDeterminant : (by
  classical
  exact ∀ a b : ℂ, 0 < a.re → a.re < 1 → 0 < b.re → b.re < 1 →
    let z := a+b-1
    0 < z.re → z.re < 1 →
    let X := fun (e x : ℂ) =>
      ((1 : ℂ)/(Real.pi : ℂ))^(1/2-x) *
        Complex.Gamma ((1-x+e)/2) / Complex.Gamma ((x+e)/2)
    let d := X 0 (1-a)*X 0 (1-b) - X 1 (1-a)*X 1 (1-b)
    d = -4 * (2*(Real.pi : ℂ))^(-1-z) * Complex.Gamma a *
      Complex.Gamma b * Complex.sin ((Real.pi : ℂ)*z/2) ∧ d ≠ 0) := by
  intro a b ha ha' hb hb' z hz hz' X d
  have pair (x : ℂ) (h : 0 < x.re) (k : x.re < 1) :
      X 0 (1-x) = 2 * (2*(π : ℂ))^(-x) * Gamma x * cos (π*x/2) ∧
      X 1 (1-x) = 2 * (2*(π : ℂ))^(-x) * Gamma x * sin (π*x/2) := by
    dsimp only [X]
    constructor
    · rw [show (1-(1-x)+0)/2 = x/2 by ring,
        show (1-x+0)/2 = 1-(x/2+1/2) by ring,
        gammaPair x (x/2+1/2) (x/2) (by simp; linarith) (by simp; linarith) rfl,
        show (π : ℂ)*(x/2+1/2) = π*x/2+π/2 by ring, sin_add_pi_div_two]
    · rw [show (1-(1-x)+1)/2 = x/2+1/2 by ring,
        show (1-x+1)/2 = 1-x/2 by ring,
        gammaPair x (x/2) (x/2+1/2) (by simp; linarith) (by simp; linarith) (mul_comm _ _),
        show (π : ℂ)*(x/2) = π*x/2 by ring]
  have nt : (2*(π : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have sine : sin (π*z/2) ≠ 0 := by
    rw [show (π : ℂ)*z/2 = π*(z/2) by ring]
    exact (gammaStrip (z/2) (by simp; linarith) (by simp; linarith)).1
  have eq : d = -4 * (2*(π : ℂ))^(-1-z) * Gamma a * Gamma b * sin (π*z/2) := by
    dsimp only [d]
    rw [(pair a ha ha').1, (pair b hb hb').1, (pair a ha ha').2, (pair b hb hb').2]
    calc
      _ = 4 * ((2*(π : ℂ))^(-a) * (2*(π : ℂ))^(-b)) * Gamma a * Gamma b *
          (cos (π*a/2) * cos (π*b/2) - sin (π*a/2) * sin (π*b/2)) := by ring
      _ = _ := by
        rw [← cpow_add _ _ nt, ← cos_add, show -a + -b = -1-z by dsimp only [z]; ring,
          show π*a/2 + π*b/2 = π*z/2 + π/2 by dsimp only [z]; ring, cos_add_pi_div_two]
        ring
  refine ⟨eq, ?_⟩
  rw [eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (cpow_ne_zero_iff.mpr (Or.inl nt))) (Gamma_ne_zero_of_re_pos ha))
    (Gamma_ne_zero_of_re_pos hb)) sine
