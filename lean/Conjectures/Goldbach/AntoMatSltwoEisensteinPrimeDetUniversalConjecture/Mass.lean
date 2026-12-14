import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSingularIntegral

/-!
# The uniform exponential sum on a box

A positive fraction of its squared mass lies on the central arc,
by the three-fold estimate with the target at the origin.
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {z : O}

def volume (P X : ℕ) : ℝ := (P:ℝ)^2 * (X:ℝ)^2
def band (P Q X : ℕ) := (tors K P).filter (near Q X)

lemma volume_pos (hx : 0 < X) (hp : 10*X ≤ P) : 0 < volume P X := by
  have : 0 < P := by omega
  unfold volume
  positivity

lemma box_size (c : ℤ) (hx : 0 < X) : (#(box K c X):ℝ) ≤ 9*(X:ℝ)^2 := by
  simpa only [deg_eq,rankTwo,show (3:ℝ)^2 = 9 by norm_num] using card_box_le_volume K c hx

lemma u_le (c : ℤ) (hx : 0 < X) (t : Fr K) : ‖uSum c X t‖ ≤ 9*(X:ℝ)^2 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (box_size c hx))
  simpa only [norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (bump_nonneg _ _ _),sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=box K c X) fun x _ => bump_le_one c X x)

lemma band_upper (c : ℤ) (Q : ℕ) (hx : 0 < X) (hp : 10*X ≤ P) :
    ∑ h ∈ band P Q X, ‖uSum c X h‖^2 ≤ 9*volume P X := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    ((uSum_parseval_le hx hp K c).trans ?_)
  rw [deg_eq,rankTwo,volume]
  exact le_of_eq (by ring)

theorem band_lower (c : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10*X ≤ P →
      δ * volume P X ≤ ∑ h ∈ band P (scale 100 X) X, ‖uSum c X h‖^2 := by
  obtain ⟨δ,hδ,he⟩ := near_uSum_lower c (0:O) 100 (by decide)
  refine ⟨δ/9,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with X hX hx P hp
  have ha := (hX P hp).1
  simp only [deg_eq,rankTwo,neg_zero,wave_zero,mul_one] at ha
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 9*(X:ℝ)^2)
  rw [sum_mul]
  refine le_trans (by unfold volume;exact le_of_eq (by ring)) (ha.trans ?_)
  rw [Complex.re_sum]
  refine sum_le_sum fun t _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (u_le _ hx _) (sq_nonneg _)

end SLEis
end
