import Conjectures.Tfc.Tf022Part01.ConformalBalance
import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open TfcTf000 MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace CriticalScale
noncomputable def sphereTest {N : ℕ} (R : ℝ) (c y : Space N) : ℝ :=
  (‖y-c‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2)
theorem conformal_balance {N : ℕ} (hn : 1≤N) {g : Profile N} (hg : Integrable g (lebesgue N))
    (hpos : 0<∫ x,g x ∂lebesgue N) (heven : ∀ x, g (-x)=g x) :
    ∃ R : ℝ, 0<R ∧ ∀ c : Space N, Integrable (fun y => sphereTest R c y*g y) (lebesgue N) ∧
      (∫ y, sphereTest R c y*g y ∂lebesgue N)=0 := by
  obtain ⟨R,hR,hbal⟩ := radius_balance hn hg hpos
  refine ⟨R,hR,fun c => ?_⟩
  let A := fun y : Space N => ‖y‖^2/(‖y‖^2+R^2)
  let B := fun y : Space N => 2*⟪y,c⟫_ℝ/(‖y‖^2+R^2)
  have hden (y : Space N) : 0<‖y‖^2+R^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hR)
  have ha : Continuous A := (continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const) (fun y => (hden y).ne')
  have hb : Continuous B := (continuous_const.mul (continuous_id.inner continuous_const)).div ((continuous_norm.pow 2).add continuous_const) (fun y => (hden y).ne')
  have hA : Integrable (fun y => A y*g y) (lebesgue N) := by
    apply hg.norm.mono' (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro y
    have hA0 : 0≤A y := div_nonneg (sq_nonneg _) (hden y).le
    change ‖A y*g y‖≤‖g y‖
    rw [norm_mul,Real.norm_of_nonneg hA0]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hden y)).2 (le_add_of_nonneg_right (sq_nonneg _)))
  have hB : Integrable (fun y => B y*g y) (lebesgue N) := by
    apply (hg.norm.const_mul (‖c‖/R)).mono' (hb.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro y
    change ‖B y*g y‖≤‖c‖/R*‖g y‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |2*⟪y,c⟫_ℝ/(‖y‖^2+R^2)|≤‖c‖/R
    rw [abs_div,abs_mul,abs_of_pos (hden _),abs_of_pos two_pos,div_le_div_iff₀ (hden _) hR]
    have hi := abs_real_inner_le_norm y c
    nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (‖y‖-R)),mul_nonneg (sub_nonneg.mpr hi) hR.le]
  have heq : (fun y => sphereTest R c y*g y)=fun y => (2*(A y*g y)-g y)-B y*g y := by
    funext y
    dsimp [sphereTest,A,B]
    rw [norm_sub_sq_real]
    field_simp [(hden y).ne'] <;> ring
  rw [heq]
  have hAg : Integrable (fun y => 2*(A y*g y)-g y) (lebesgue N) := (hA.const_mul 2).sub hg
  refine ⟨hAg.sub hB,?_⟩
  have hodd : (fun y => B (-y)*g (-y))=fun y => -(B y*g y) := by
    funext y; simp only [B,inner_neg_left,norm_neg,heven]; ring
  have hzero : (∫ y, B y*g y ∂lebesgue N)=0 := by
    have hx := integral_neg_eq_self (fun y => B y*g y) (volume : Measure (Space N))
    change (∫ y, B (-y)*g (-y) ∂lebesgue N)=_ at hx
    rw [hodd,integral_neg] at hx
    change -(∫ y, B y*g y ∂lebesgue N)=(∫ y, B y*g y ∂lebesgue N) at hx
    linarith
  rw [integral_sub hAg hB,integral_sub (hA.const_mul 2) hg,integral_const_mul,hzero]
  change (∫ y, A y*g y ∂lebesgue N)=_ at hbal
  linarith
end CriticalScale
