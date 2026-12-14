import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Window

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def massC (f : ℝ → ℂ) := ∫ x, ‖f x‖
def cst := (1/(4*π))/g 0
lemma cst_pos : 0 < cst := div_pos (by positivity) g0
lemma coeff_eq (m : ℕ) : coeff m = cst * m := by unfold coeff cst;ring

lemma massC_nn (f : ℝ → ℂ) : 0 ≤ massC f := integral_nonneg fun _ => norm_nonneg _
lemma massC_real (f : ℝ → ℝ) : massC (liftC f) = ∫ x, |f x| := by
  simp only [massC,liftC,Complex.norm_real,Real.norm_eq_abs]

lemma ft_mass {v : ℝ → ℝ} (u : ℝ) :
    ‖ft (liftC v) u‖ ≤ massC (liftC v) := ft_norm _ _

lemma beta_pos : 0 < β := by unfold β;norm_num

variable {w : ℝ → ℝ}

lemma Valid.decay (hw : Valid w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (x : ℝ), |V m w x| ≤ A*m*env β x := by
  obtain ⟨C,hC,hg⟩ := g_decay
  let r := max |log (42/100)| |log (58/100)|
  let D := C * exp (β*r)
  have hd : 0 < D := mul_pos hC (exp_pos _)
  have hc := cst_pos
  refine ⟨cst*D*massC (liftC (input w)),mul_nonneg (by positivity) (massC_nn _),?_⟩
  intro m x
  have hx := env_pos β x
  have hi : |conv (input w) (kern m) x| ≤ D * env β x * massC (liftC (input w)) := by
    rw [massC_real,← integral_const_mul,conv,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have ha : Integrable (fun s => input w s * kern m (x-s)) :=
      (hw.compact.convolutionExists_left_of_continuous_right (ContinuousLinearMap.mul ℝ ℝ)
        hw.int.locallyIntegrable (kern_cont m) x).integrable
    apply integral_mono ha.norm (hw.int.abs.const_mul _)
    intro s
    dsimp only
    rw [Real.norm_eq_abs,abs_mul,mul_comm |input w s|]
    by_cases hs : input w s = 0
    · simp [hs]
    obtain ⟨h1,h2⟩ := hw.supp hs
    have hr : |s| ≤ r := abs_le.mpr
      ⟨(neg_le_neg (show |log (42/100)| ≤ r from le_max_left _ _)).trans ((neg_abs_le _).trans h1),
        h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine ((kern_le m _).trans (hg _)).trans ?_
    unfold D env
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hl : |x| ≤ |x-s|+r := by
      linarith only [abs_sub_abs_le_abs_sub x s,hr]
    linarith [mul_le_mul_of_nonneg_left hl beta_pos.le]
  rw [V_conv,coeff_eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ cst * m)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ cst*m)).trans_eq (by ring)

lemma Valid.v_mass_lower (hw : Valid w) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 4 ≤ m → B / 10^m ≤ massC (liftC (V m w)) := by
  obtain ⟨t,ht⟩ := hw.nonzero
  let b := max 1 |t|
  have hp : 0 < base b := exp_pos _
  have hh := cst_pos
  refine ⟨2*cst * ‖ft (liftC (input w)) t‖ * base b,by positivity,?_⟩
  intro m hm
  obtain ⟨k,hk,he⟩ := kern_band hm
  apply le_trans _ (ft_norm _ t)
  rw [hw.v_ft,he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (coeff_pos (by omega)),abs_of_nonneg (hk.nn _),coeff_eq]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle := hk.low b t (le_max_left _ _) (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle ht.le) (by positivity : 0 ≤ cst*m))
  exact le_of_eq (by field_simp; ring)

end SmoothCOne
