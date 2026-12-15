import Conjectures.Goldbach.Anon16Fermat5p19.IdealTheta
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical ComplexConjugate Real
variable {K : Type*} [Field K] [NumberField K]

def coord (x : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v ≠ w₀ then x ⟨v,h⟩ else -∑ i, x i

lemma coord_rest (x : logSpace K) (v : {v : InfinitePlace K // v ≠ w₀}) :
    coord x v.val = x v := dite_eq_left v.property

lemma coord_base (x : logSpace K) : coord x w₀ = -∑ i, x i := dite_eq_right (not_not.mpr rfl)

lemma coord_sum (x : logSpace K) : ∑ v, coord x v = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀,coord_base]
  simp only [coord_rest, neg_add_cancel]

lemma coord_add (x y : logSpace K) (v : InfinitePlace K) :
    coord (x+y) v = coord x v + coord y v := by
  unfold coord
  split
  · rfl
  simp [Finset.sum_add_distrib,add_comm]

lemma coord_neg (x : logSpace K) (v : InfinitePlace K) : coord (-x) v = -coord x v := by
  unfold coord
  split <;> simp

lemma coord_cont (v : InfinitePlace K) : Continuous (fun x : logSpace K => coord x v) := by
  unfold coord
  split <;> fun_prop

lemma mult_nonzero (v : InfinitePlace K) : (v.mult:ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr mult_ne_zero

lemma dim_nonzero : (Module.finrank ℚ K : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=K)).ne'

def scal (r : ℝ) (x : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (r / Module.finrank ℚ K + coord x v / v.mult)

lemma scal_pos (r : ℝ) (x : logSpace K) (v : InfinitePlace K) :
    0 < scal r x v := Real.exp_pos _

lemma scal_factor (r : ℝ) (x : logSpace K) :
    archFactor (scal r x) = Real.exp r := by
  unfold archFactor scal
  simp_rw [←Real.exp_nat_mul, ← Real.exp_sum, mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum, sum_mult_eq]
  simp_rw [mul_div_cancel₀ _ (mult_nonzero _), coord_sum]
  rw [add_zero, mul_div_cancel₀ _ dim_nonzero]

lemma scal_inverse (r : ℝ) (x : logSpace K) : (scal r x)⁻¹ = scal (-r) (-x) := by
  funext v
  rw [Pi.inv_apply,scal,scal,←Real.exp_neg,coord_neg,neg_div,neg_div,neg_add]

abbrev Frac (K : Type*) [Field K] [NumberField K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ

def coneTheta (I : Frac K) (y : ℝ) (x : logSpace K) : ℂ :=
  idealTheta I (scal (Real.log y - Real.log (cNorm I)) x)

lemma coneTheta_inv (I : Frac K) {y : ℝ} (hy : 0 < y) (x : logSpace K) :
    coneTheta I (1 / y) x = ↑y * coneTheta (dualI I) y (-x) := by
  unfold coneTheta
  rw [idealTheta_inversion I (scal_pos _ _), scal_factor, scal_inverse, Real.exp_sub,
    Real.exp_log (one_div_pos.mpr hy), Real.exp_log (cNorm_pos I),
    mul_div_cancel₀ _ (cNorm_pos I).ne', one_div, inv_inv, cNorm_dualI,
    Real.log_inv,Real.log_inv,neg_sub,sub_neg_eq_add,sub_neg_eq_add,add_comm]

end
end Fermat519.Mixed
