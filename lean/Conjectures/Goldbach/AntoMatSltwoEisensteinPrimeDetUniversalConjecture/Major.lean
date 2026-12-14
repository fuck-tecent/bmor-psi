import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Product
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Packing
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Growth

/-!
# Total cost of replacing the major-arc products

The grid packing and the center count cost at most Q⁵ after
normalization. We choose exponent 501 for the prime approximation.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ : ℝ}

def majorConst (m : ℕ) (κ : ℝ) := 256*(m:ℝ)^2 * amp m κ
def mainSum (f : Profile) (κ : ℝ) (c : ℤ) (P Q X Y : ℕ) :=
  ∑ h ∈ band P Q X, ∑ r ∈ centers K Q, core f κ c X Y h r

lemma arc_budget (hr : Regime f D X Y Q) (hg : Grid X Q P)
    (hk : 0 < κ) (hq : Q = scale 100 X) :
    (#(centers K Q):ℝ) * (#(band P Q X) *
      (2 * vError f.m X * (amp f.m κ * (X:ℝ)^2))) ≤
      majorConst f.m κ / Real.log X * volume P X := by
  have hl : 0 < Real.log X := by linarith [hr.log_big]
  have hq' : (Q:ℝ)^5 / Real.log X ^ 501 ≤ 1 / Real.log X := by
    have hh : (Q:ℝ) ≤ Real.log X ^ 100 := by rw [hq];exact Minor.scale_le 100 X
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 5
    rw [← pow_mul] at ht
    rw [show (501:ℕ) = 100*5+1 by decide,pow_succ (Real.log X) (100*5),div_le_div_iff₀ (by positivity) hl,one_mul]
    exact mul_le_mul_of_nonneg_right ht hl.le
  have hc : (#(centers K Q):ℝ) ≤ (Q:ℝ)^3 := by
    have h := centers_card_le K Q
    rw [deg_eq,rankTwo] at h
    exact_mod_cast h
  have ha : 0 ≤ amp f.m κ := by unfold amp;positivity
  have hm : 0 ≤ majorConst f.m κ := by unfold majorConst;positivity
  have hb := band_card hr hg
  calc
    _ = 4*(f.m:ℝ)^2 * amp f.m κ * ((X:ℝ)^2 / Real.log X ^ 501) *
          (#(centers K Q) * ((#(band P Q X):ℝ) * (X:ℝ)^2)) := by unfold vError; ring
    _ ≤ 4*(f.m:ℝ)^2 * amp f.m κ * ((X:ℝ)^2 / Real.log X ^ 501) *
          ((Q:ℝ)^3 * (64*(P:ℝ)^2*(Q:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc hb (by positivity) (by positivity)) (by positivity)
    _ = majorConst f.m κ * ((Q:ℝ)^5 / Real.log X ^ 501) * volume P X := by
      unfold majorConst volume
      ring
    _ ≤ majorConst f.m κ * (1/Real.log X) * volume P X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hm) (volume_pos hr.xpos hg.large).le
    _ = _ := by ring

theorem major_error_bound (hr : Regime f D X Y Q) (hf : f.ready W) (hg : Grid X Q P)
    (hk : 0 < κ) (hq : Q = scale 100 X) (ha : Approx f.m κ c X Q) :
    ‖(∑ t ∈ (tors K P).filter (major Q X), integrand f c X Y t) -
      mainSum f κ c P Q X Y‖ ≤ majorConst f.m κ / Real.log X * volume P X := by
  rw [major_sum _ (hg.pos hr.xpos) hg.cover hr.xpos hr.disjoint, mainSum,
      sum_comm (s:=band P Q X),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (arc_budget hr hg hk hq))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r hr₀
  change ‖(∑ h ∈ band P Q X, _) - _‖ ≤ _
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h hh
  exact replace_point hr hf hk ha hr₀ (mem_filter.mp hh).2

end SLEis
end
