import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Profile
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSliceBilinear
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSingularBasic

/-!
# Smoothing the quadratic parameter

Average over t = x+y, retaining a nonnegative bump on xy. The
pure quadratic and linear phases enter bounded coefficients in a
bilinear form whose mixed phase is 4m² times the original frequency.
-/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace SLEis
variable {f : Profile} {X Y : ℕ} {r h : Fr K}

def square (Y : ℕ) := cube K Y ×ˢ cube K Y
def shift (f : Profile) (a : O × O) := f.val (a.1+a.2)
def smooth (X : ℕ) (a : O × O) := bump 0 X (a.1*a.2)

lemma card_square (Y : ℕ) : #(square Y) = (#(cube K Y))^2 := by
  rw [square,card_product,sq]

lemma square_pos (Y : ℕ) : 0 < #(square Y) := by
  rw [card_square,card_cube]
  positivity

def quad (f : Profile) (X Y : ℕ) (t : Fr K) :=
  (∑ a ∈ square Y, (smooth X a : ℂ) * wave t (shift f a)) / (#(square Y) : ℂ)

lemma quad_le (f : Profile) (X Y : ℕ) (t : Fr K) : ‖quad f X Y t‖ ≤ 1 := by
  rw [quad,norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _a ∈ square Y, (1:ℝ))
  · apply sum_le_sum
    intro a _
    rw [norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,
      smooth,abs_of_nonneg (bump_nonneg _ _ _)]
    exact bump_le_one _ _ _
  · simp

lemma quad_residue (hm : 0 < f.m) (hr : r ∈ tors K f.m) (h : Fr K) (X Y : ℕ) :
    quad f X Y (r+h) = wave r (f.A-f.B) * quad f X Y h := by
  unfold quad
  rw [← mul_div_assoc,mul_sum]
  apply congrArg (· / (#(square Y):ℂ))
  apply sum_congr rfl
  intro a _
  have he : wave r (shift f a) = wave r (f.A-f.B) := by
    unfold shift
    rw [← liftWave_mk ((mem_tors hm).mp hr), ← liftWave_mk ((mem_tors hm).mp hr) (f.A-f.B),
      qModMk_eq_iff.mpr (f.fixed_residue (a.1+a.2))]
  rw [wave_add_left,he]
  ring

lemma quad_expand (f : Profile) (X Y : ℕ) (t : Fr K) :
    (∑ a ∈ square Y, (smooth X a : ℂ) * wave t (shift f a)) =
    ∑ x ∈ cube K Y, ∑ y ∈ cube K Y, wave t (f.val x) *
      wave t (f.val y-(f.A-f.B)) * (bump 0 X (x*y) : ℂ) * wave (f.scaleFactor • t) (x*y) := by
  rw [square,sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [smooth,shift,f.separate,wave_add,wave_nsmul,wave_nsmul_left]
  ring

end SLEis
end
