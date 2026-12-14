import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.SliceTotal

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma near_radii {X Y : ℝ} (hx : 0 < X) (he : X ≤ Y * exp c.eps) :
    X-Y ≤ X*c.eps := by
  have h := mul_le_mul_of_nonneg_right he (exp_pos (-c.eps)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c.eps)) hx.le]

lemma radius_budget {X : ℝ} (hx : exp (L^200000 / 2) ≤ X) :
    1 ≤ √X ∧ √X ≤ X*c.eps := by
  have hm : c.eps⁻¹ ≤ √X := by
    rw [c.eps_inv,c.count]
    apply (exp_le_exp.mpr ?_).trans (sqrt_room c.hL hx)
    linarith [col_log c.large,log_le_self c.positive.le,c.hL]
  have hh : 1 ≤ √X := by
    refine le_trans ?_ hm
    rw [c.eps_inv]
    exact one_le_exp (Nat.cast_nonneg _)
  refine ⟨hh,?_⟩
  have hp := (exp_pos _).trans_le hx
  have h := mul_le_mul_of_nonneg_left hm (sqrt_nonneg X)
  rw [← sq,sq_sqrt hp.le,← div_eq_mul_inv,div_le_iff₀ c.eps_pos] at h
  exact h

lemma radius_loss {f g : Fn} (hf : B f) (hg : B g) {X Y : ℝ} (hy : 0 ≤ Y) (hle : Y ≤ X)
    (k m β : G) : ‖corr Y f g k m β - corr X f g k m β‖ ≤ 4 * (X-Y) + 20 * √X + 66 := by
  have hs : coset Y m β ⊆ coset X m β := by
    intro z hz
    exact mem_coset.mpr ⟨(mem_coset.mp hz).1.trans hle,(mem_coset.mp hz).2⟩
  rw [norm_sub_rev,corr,corr,← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_)
  · intro z _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _)).trans (hf.2.1 _)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (disk_diff hy hle)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨mem_disk.mpr (mem_coset.mp hz).1,
    fun h => hn (mem_coset.mpr ⟨mem_disk.mp h,(mem_coset.mp hz).2⟩)⟩

def avgCorr (X : ℝ) (f g : Fn) (k m β : G) := corr X f g k m β / (X:ℂ)

lemma avg_le {f g : Fn} (hf : B f) (hg : B g) {Y : ℝ} (hy : 1 ≤ Y) (k m β : G) :
    ‖avgCorr Y f g k m β‖ ≤ 47 := by
  have hy0 := zero_lt_one.trans_le hy
  rw [avgCorr,norm_div,Complex.norm_real,Real.norm_of_nonneg hy0.le,div_le_iff₀ hy0]
  exact (corr_le hf hg Y k m β).trans ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (disk_le hy))

lemma avg_diff {f g : Fn} (hf : B f) (hg : B g)
    {X Y : ℝ} (hx : exp (L^200000 / 2) ≤ X) (hy : 1 ≤ Y) (hle : Y ≤ X)
    (he : X ≤ Y * exp c.eps) (k m β : G) :
    ‖avgCorr Y f g k m β - avgCorr X f g k m β‖ ≤ 137*c.eps := by
  have hx0 := (exp_pos _).trans_le hx
  have hy0 := zero_lt_one.trans_le hy
  have heq : (avgCorr Y f g k m β - avgCorr X f g k m β) * (X:ℂ) =
      (corr Y f g k m β - corr X f g k m β) + avgCorr Y f g k m β * ((X-Y:ℝ):ℂ) := by
    unfold avgCorr
    push_cast
    have hx' : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hy' : (Y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hx0
  have h := norm_add_le (corr Y f g k m β - corr X f g k m β) (avgCorr Y f g k m β * ((X-Y:ℝ):ℂ))
  rw [← heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx0.le] at h
  refine h.trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  obtain ⟨h1,h2⟩ := c.radius_budget hx
  have hm := mul_le_mul_of_nonneg_right (avg_le hf hg hy k m β) (sub_nonneg.mpr hle)
  linarith only [h1,h2,hm,c.near_radii hx0 he,radius_loss hf hg hy0.le hle k m β]

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma trivial_portion (d : c.Label) : c.portion ∅ d = 1 := by simp [portion]
lemma trivial_rest (d : c.Label) : c.rest ∅ d = c.tuple d := by simp [rest,portion,tuple]

lemma prefactor_eq (f g : Fn) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    prefactor (q*c.tuple d) q f g =
      qmass (ratio f g) q * dmass (ratio f g) (c.tuple d) := by
  have h := (c.tuple_coprime d (c.Q_sub hq)).symm
  have h1 := c.Q_ne hq
  have h2 := (c.tuple_can d).ne_zero
  rw [prefactor,qmass,dmass,rprod,primeFactors_mul h1 h2,
    prod_union ((disjoint_primeFactors h1 h2).mpr h),N_mul]
  simp only [dmass,rprod,div_eq_mul_inv,mul_inv_rev]
  ring

lemma leading_eq (X : ℝ) (f g : Fn) (k m β : G) (j : ℤ) (d : c.Label) (q : G) :
    c.fitAt X f g k m β ∅ j d q =
      (prefactor (q*c.tuple d) q f g:ℂ) *
        avgCorr (rescale (c.scale X j) (q*c.tuple d)) f g k m β := by
  rw [fitAt,fitTerm,c.trivial_portion,c.trivial_rest,phase_one,N_one,
    prefactor,dmass,avgCorr]
  simp only [card_empty,pow_zero,one_mul,mul_one]
  push_cast
  ring

def leading (X : ℝ) (f g : Fn) (k m β : G) (_j : ℤ) (d : c.Label) (q : G) :=
  (prefactor (q*c.tuple d) q f g:ℂ) * avgCorr X f g k m β

lemma leading_sum (X : ℝ) (f g : Fn) (k m β : G) :
    c.gather (c.leading X f g k m β) =
      (c.mainMass (ratio f g):ℂ) * avgCorr X f g k m β := by
  simp only [gather,mainMass,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => sum_congr rfl fun q hq => ?_
  split_ifs
  · rw [leading,c.prefactor_eq f g d hq]
  · simp

theorem leading_bound {X : ℝ} {f g : Fn} {u : ℕ} {k m : G}
    (D : GaussDisk.Data X L f g u k m) (β : G) :
    ‖c.gather (c.fitAt X f g k m β ∅) -
      (c.mainMass (ratio f g):ℂ) * avgCorr X f g k m β‖ ≤ c.S*c.V*(137*c.eps) := by
  rw [← c.leading_sum]
  have hx : 0 < X := by linarith [D.hx]
  apply c.sum_gather _ _ (by have := c.eps_pos; positivity)
  intro j _ d q hq hb
  have hu := c.size_range hx ∅ d hq hb
  have hv := c.size_min (X_big D) ∅ d hq hb
  simp only [c.trivial_rest,c.trivial_portion,N_one,mul_one] at hu hv
  have he := c.avg_diff D.hf D.hg (X_cover D) ((one_le_exp c.positive.le).trans hv) hu.1 hu.2 k m β
  rw [c.leading_eq,leading,← mul_sub,norm_mul]
  exact mul_le_mul (prefactor_bound D.hf D.hg q (c.tuple d)) he (norm_nonneg _) (charge_nn _ _)
