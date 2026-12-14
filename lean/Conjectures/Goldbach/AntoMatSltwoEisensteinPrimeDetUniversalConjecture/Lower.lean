import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Major
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Rational
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Positive

/-!
# Lower bound on the complete model

We choose the small primes using only the positive fraction of
central mass and the absolute constant in the inverse estimate.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ τ ε δ : ℝ}

def gain (m : ℕ) (κ δ : ℝ) := κ^2 * weight m * (δ/8)

lemma re_lower {a b : ℂ} {u : ℝ} (he : ‖a-b‖ ≤ u) : b.re - u ≤ a.re := by
  rw [norm_sub_rev] at he
  have hh := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at hh
  linarith

lemma core_sum_lower (hr : Regime f D X Y Q) (hf : f.ready W) (hw : 81^16 ≤ W)
    (hh : near Q X h) (he : ∑ b ∈ (tors K (modulus f.m Q)).erase 0, cost b ≤ τ)
    (c : ℤ) (κ : ℝ) :
    κ^2 * weight f.m * (‖uSum c X h‖^2 * (quad f X Y h).re -
      weylC * τ * ‖uSum c X h‖^2) ≤ (∑ r ∈ centers K Q, core f κ c X Y h r).re := by
  have ha := re_lower (sum_rational hr hf hw hh he)
  rw [Complex.re_ofReal_mul,Complex.star_def,Complex.conj_re] at ha
  unfold core
  rw [← mul_sum,Complex.re_ofReal_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ κ^2 * ‖uSum c X h‖^2))

theorem main_sum_lower (hr : Regime f D X Y Q) (hf : f.ready W)
    (hw : 81^16 ≤ W) (hg : Grid X Q P)
    (he : ∑ b ∈ (tors K (modulus f.m Q)).erase 0, cost b ≤ τ)
    (ht : 0 < τ) (ht' : 9*weylC*τ ≤ δ/8) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hd : 18*ε ≤ δ) (hs : Short f X Y ε)
    (hb : δ * volume P X ≤ ∑ t ∈ band P Q X, ‖uSum c X t‖^2) (κ : ℝ) :
    gain f.m κ δ * volume P X ≤ (mainSum f κ c P Q X Y).re := by
  have hv := volume_pos hr.xpos hg.large
  have ha := positive_quad hr.xpos hg.large hε hε' hd hs hb
  have hb' := band_upper c Q hr.xpos hg.large
  have h₁ := mul_le_mul_of_nonneg_right ht' hv.le
  have h₂ := mul_le_mul_of_nonneg_left hb' (mul_pos weylC_pos ht).le
  have h₃ := weight_pos hf.1
  rw [mainSum,Complex.re_sum]
  have h₄ := sum_le_sum (s:=band P Q X)
    (fun h hh => core_sum_lower hr hf hw (mem_filter.mp hh).2 he c κ)
  rw [← mul_sum,sum_sub_distrib,← mul_sum] at h₄
  refine le_trans ?_ h₄
  rw [gain,mul_assoc (κ^2 * weight _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [ha,h₁,h₂]

end SLEis
end
