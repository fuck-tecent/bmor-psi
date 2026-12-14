import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Model
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Regime

/-!
# Replacing the two prime sums in the major-arc product
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ : ℝ}

def core (f : Profile) (κ : ℝ) (c : ℤ) (X Y : ℕ) (h r : Fr K) :=
  ((κ^2*‖uSum c X h‖^2 : ℝ):ℂ) * factor f X Y h r

lemma product_eq (f : Profile) (κ : ℝ) (c : ℤ) (X Y : ℕ) (h r : Fr K) :
    vModel f.m f.A κ c X r h * star (vModel f.m f.B κ c X r h) *
      star (quad f X Y (r+h)) = core f κ c X Y h r := by
  rw [core,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,factor,vModel,vModel,star_mul,star_mul,
    show star (κ:ℂ) = (κ:ℂ) from Complex.conj_ofReal _]
  simp only [Complex.star_def]
  ring

lemma replace_two {a b x y z : ℂ} {E H : ℝ}
    (ha : ‖a-x‖ ≤ E) (hb : ‖b-y‖ ≤ E) (hx : ‖x‖ ≤ H) (hb' : ‖b‖ ≤ H)
    (hz : ‖z‖ ≤ 1) :
    ‖a * star b * star z - x * star y * star z‖ ≤ 2 * E * H := by
  rw [← sub_mul,norm_mul,norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) hz).trans ?_
  rw [show a * star b - x * star y = (a-x) * star b + x * star (b-y) by rw [star_sub];ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact (add_le_add (mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx))).trans (le_of_eq (by ring))

lemma replace_point (hr : Regime f D X Y Q) (hf : f.ready W) (hk : 0 < κ)
    (ha : Approx f.m κ c X Q) (hr₀ : r ∈ centers K Q) (hh : near Q X h) :
    ‖integrand f c X Y (r+h) - core f κ c X Y h r‖ ≤
      2 * vError f.m X * (amp f.m κ * (X:ℝ)^2) := by
  have hl : 1 ≤ Real.log X := by linarith [hr.log_big]
  rw [integrand,← product_eq]
  exact replace_two (mask_error hf.1 hr₀ hh ha _) (mask_error hf.1 hr₀ hh ha _)
    (mask_bounds hf.1 hr₀ hh hk hr.xpos hl ha _).2
    (mask_bounds hf.1 hr₀ hh hk hr.xpos hl ha _).1 (quad_le _ _ _ _)

end SLEis
end
