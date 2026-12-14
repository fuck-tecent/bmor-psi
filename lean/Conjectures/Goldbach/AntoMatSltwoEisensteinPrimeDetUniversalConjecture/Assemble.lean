import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Lower
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Minor

/-!
# Comparing the main term with both errors

All constants in the remaining error, including both factors of the
progression length, are fixed before the final scale tends to infinity.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ C δ ε τ : ℝ}

lemma small_errors (m : ℕ) (hm : 0 < m) (hk : 0 < κ) (hd : 0 < δ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, (majorConst m κ + minorConst m C) / Real.log X < gain m κ δ := by
  have hg : 0 < gain m κ δ := by have := weight_pos hm;unfold gain;positivity
  let T := (majorConst m κ + minorConst m C) / gain m κ δ
  filter_upwards [Minor.log_ge (T+1),Minor.log_ge 1] with X h h₁
  have he : T < Real.log X := by linarith
  exact (div_lt_iff₀ (by linarith : 0 < Real.log X)).mpr
    (by rw [mul_comm];exact (div_lt_iff₀ hg).mp he)

theorem soluble (hr : Regime f D X Y Q) (hf : f.ready W)
    (hw : 81^16 ≤ W) (hg : Grid X Q P) (hk : 0 < κ) (hq : Q = scale 100 X)
    (ha : Approx f.m κ c X Q) (hC : 0 < C)
    (hpw : ∑ t ∈ tors K P, ‖pSum c X t‖^2 ≤ C * volume P X * (Real.log X)^2)
    (he : ∑ b ∈ (tors K (modulus f.m Q)).erase 0, cost b ≤ τ)
    (ht : 0 < τ) (ht' : 9*weylC*τ ≤ δ/8) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hd : 18*ε ≤ δ) (hs : Short f X Y ε)
    (hb : δ * volume P X ≤ ∑ t ∈ band P Q X, ‖uSum c X t‖^2)
    (hsmall : (majorConst f.m κ + minorConst f.m C) / Real.log X < gain f.m κ δ) :
    f.Soluble := by
  have h₁ := main_sum_lower hr hf hw hg he ht ht' hε hε' hd hs hb κ
  have h₂ := re_lower (major_error_bound hr hf hg hk hq ha)
  have h₃ := minor_error_bound hr hf hg hC hpw
  have h₄ := (Complex.re_le_norm (-(∑ t ∈ minorSet P Q X, integrand f c X Y t))).trans
    ((norm_neg _).le.trans h₃)
  rw [Complex.neg_re,minorSet] at h₄
  have h₅ := mul_lt_mul_of_pos_right hsmall (volume_pos hr.xpos hg.large)
  rw [add_div] at h₅
  refine soluble_of_pos (c:=c) (Y:=Y) hf.1 hr.xpos hg.large (fun a h =>
    (hs a h).1.trans (mul_le_of_le_one_left (by positivity) hε')) ?_
  rw [← sum_filter_add_sum_filter_not (tors K P) (major Q X) (integrand f c X Y),
    Complex.add_re]
  linarith only [h₁,h₂,h₄,h₅]

end SLEis
end
