import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Bounds

open Complex
namespace TruncatedExterior
open scoped Classical
noncomputable section

def trunc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (R a y : ℝ) : ℂ :=
  (digamma ((pt (5/2) y + parity χ)/2)-digamma ((pt a y + parity χ)/2))/2 +
  ∑' t : ℝ, if χ.completedLFunction (pt 0 t) = 0 ∧ |t| ≤ R then
      (multiplicity χ t : ℂ)*((pt a y-pt 0 t)⁻¹-(pt (5/2) y-pt 0 t)⁻¹) else 0

def coef (a : ℝ) (q : ℕ) := 2+5*(3/2-a)+(3/(2*a)-1)*(4+Real.log (2*(q:ℝ))/2)
def lin (a : ℝ) := (3/(2*a)-1)/4

theorem envelope
    (grh : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (R a y : ℝ) (ha : 0 < a) (ha' : a ≤ 1/16) :
    ‖trunc χ R a y‖ ≤ 8*(coef a q+lin a*|y|) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  let L := Real.log (2*(q:ℝ))
  let s := 3/(2*a)-1
  have hs : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h : (5/2)/a-1 ≤ 3*s := by dsimp [s]; field_simp; linarith
  have hpos : 0 ≤ (5/2)/a-1 := by rw [sub_nonneg, le_div_iff₀ ha]; linarith
  have hB : 0 ≤ 3+L/2+|y|/4 := by dsimp [L]; positivity
  have hw := restricted_zero_bound grh hq χ hp R a y ha (by linarith)
  have hsum := hw.trans (mul_le_mul_of_nonneg_left (mass_bound χ y) hpos)
  have hmajor := hsum.trans (mul_le_mul_of_nonneg_right h hB)
  have hgamma := arch_bound χ a y ha ha'
  unfold trunc
  apply (norm_add_le _ _).trans
  apply (add_le_add hgamma hmajor).trans
  change 12 + 3*s*(3+L/2+|y|/4) ≤ 8*(2+5*(3/2-a)+s*(4+L/2)+s/4*|y|)
  nlinarith only [hs,ha',mul_nonneg hs hlog,mul_nonneg hs (abs_nonneg y),
    show 0 ≤ s*L from mul_nonneg hs hlog]
end
end TruncatedExterior
