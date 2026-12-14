import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Regime
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMinorScale

/-!
# Realizing the scale inequalities
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

theorem expand_scale (d m : ℕ) :
    ∀ᶠ X : ℕ in atTop, m * scale d X ≤ scale (d+1) X := by
  filter_upwards [Minor.scale_large d m] with X he
  exact_mod_cast (mul_le_mul_of_nonneg_left (Minor.scale_le d X)
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)).trans he

theorem grow (hd : 0 < D) :
    Tendsto (fun Y : ℕ => D*(Y*Y)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with Y hy
  exact (Nat.le_mul_of_pos_right _ hy).trans (Nat.le_mul_of_pos_left _ hd)

lemma growth (hd : 0 < D) :
    ∀ᶠ Y : ℕ in atTop, 64*(scale 100 (D*(Y*Y)):ℝ)^6 < ((Y*Y:ℕ):ℝ) := by
  have hh := Minor.scale_growth 100 6 (by positivity : (0:ℝ) ≤ 64*D)
  filter_upwards [(grow hd).eventually hh,(grow hd).eventually (Minor.scale_small 601)]
    with Y he hs
  have he' := he.trans_lt (Nat.cast_lt.mpr hs)
  rw [Nat.cast_mul D] at he'
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ D)
  linarith only [he']

theorem get_regime (f : Profile) (hd : 0 < D) :
    ∀ᶠ Y : ℕ in atTop, Regime f D (D*(Y*Y)) Y (scale 100 (D*(Y*Y))) := by
  have htend := grow hd
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ht (1:O))),
    htend.eventually (Minor.log_ge 100),growth hd,htend.eventually (Minor.scale_large 80 2),
    htend.eventually (expand_scale 81 f.scaleFactor),htend.eventually (expand_scale 81 D),
    htend.eventually (expand_scale 81 f.m)] with Y hy hb hl hg hl' hs hd' hm
  let X := D*(Y*Y)
  let Q := scale 100 X
  have hl₁ : 1 ≤ Real.log X := by change 100 ≤ Real.log X at hl;linarith
  have hq : 1 ≤ Q := Minor.scale_pos 100 hl₁
  have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have ha : 1 ≤ scale 81 X := Minor.scale_pos 81 hl₁
  have he := Minor.scale_mono hl₁ (by decide : (82:ℕ) ≤ 100)
  have hs' : f.scaleFactor*scale 81 X ≤ Q := hs.trans he
  change 64*(Q:ℝ)^6 < ((Y*Y:ℕ):ℝ) at hg
  refine ⟨hd,hy,rfl,hb,hl,hq,?_,(Nat.le_mul_of_pos_right _ ha).trans hs',
    (Nat.le_mul_of_pos_right _ ha).trans (hm.trans he),?_,?_,hs',hd'.trans he⟩
  · suffices (8*(Q:ℝ))^2 < (Y:ℝ)^2 from (lt_of_pow_lt_pow_left₀ 2 (by positivity) this).le
    rw [Nat.cast_mul] at hg
    linarith only [hg,pow_le_pow_right₀ hq' (by decide : (2:ℕ) ≤ 6)]
  · refine lt_of_le_of_lt ?_ hg
    rw [Nat.cast_mul]
    linarith only [show (0:ℝ) ≤ (Q:ℝ)^6 by positivity]
  · rw [← pow_mul]
    exact hl'

end SLEis
end
