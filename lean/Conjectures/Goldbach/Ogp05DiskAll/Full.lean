import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Leading
import Conjectures.Goldbach.Ogp05DiskAll.SliceTotal

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma choices_cost {S : Finset c.Choices} :
    (S.card:ℝ) * gain L (-3/100) ≤ c.eps := by
  have he : (S.card:ℝ) ≤ 2^c.J := by
    have := card_le_univ S
    simpa only [Choices,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le.mpr this : (S.card : ℝ) ≤ Fintype.card c.Choices)
  apply (mul_le_mul_of_nonneg_right ((he.trans c.two_pow).trans c.cols_gain)
    (gain_pos _ _).le).trans
  rw [gain_add]
  exact (gain_le c.large (by norm_num : (1:ℝ)/100 + -3/100 ≤ -1/100)).trans c.tiny_eps

lemma choice_sum {C : ℝ} (hC : 0 ≤ C) (S : Finset c.Choices) (F : c.Choices → ℂ)
    (hf : ∀ I ∈ S, ‖F I‖ ≤ C * (c.S*c.V) * gain L (-3/100)) :
    ‖∑ I ∈ S, F I‖ ≤ C * (c.S*c.V) * c.eps := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left c.choices_cost (mul_nonneg hC c.sv_pos.le)

lemma solution_bound {C D : ℝ} (hC : 0 ≤ C) (F T : c.Choices → ℂ) (M : ℂ)
    (hf : ‖∑ I, F I‖ ≤ D*(c.S*c.V)*c.eps)
    (he : ∀ I, ‖F I - T I‖ ≤ c.S*c.V*(18988*gain L (-99)))
    (hu : ∀ I, I ≠ ∅ → ‖T I‖ ≤ C*(c.S*c.V)*gain L (-3/100))
    (hm : ‖T ∅ - M‖ ≤ c.S*c.V*(137*c.eps)) :
    ‖M‖ ≤ (D+18988+C+137)*(c.S*c.V)*c.eps := by
  have h1 : ‖(∑ I, F I) - (∑ I, T I)‖ ≤ 18988 * (c.S*c.V)*c.eps := by
    rw [← sum_sub_distrib]
    apply c.choice_sum (by norm_num)
    intro I _
    refine (he I).trans ?_
    rw [mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain_le c.large (by norm_num))
      (mul_nonneg (by norm_num) c.sv_pos.le)
  have h2 : ‖(∑ I, T I) - T ∅‖ ≤ C*(c.S*c.V)*c.eps := by
    rw [← sum_erase_eq_sub (mem_univ ∅)]
    exact c.choice_sum hC _ _ (fun I hi => hu I (mem_erase.mp hi).1)
  have h3 := norm_le_norm_add_norm_sub' M (T ∅)
  have h4 := norm_le_norm_add_norm_sub' (T ∅) (∑ I, T I)
  have h5 := norm_le_norm_add_norm_sub' (∑ I, T I) (∑ I, F I)
  rw [norm_sub_rev] at h3 h4 h5
  linarith only [h3,h4,h5,hf,h1,h2,hm]

theorem normalized_main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      ∀ (f g : Fn) (u : ℕ) (k m β : G), GaussDisk.Data X L f g u k m →
      ∀ c : Columns L, c.Regular →
      ‖(c.mainMass (ratio f g):ℂ) * avgCorr X f g k m β‖ ≤ C * (c.S*c.V) * c.eps := by
  obtain ⟨C,hC,hu⟩ := nonempty_bound
  obtain ⟨D,hD,hd⟩ := restricted_bound
  refine ⟨D+18988+C+137,by positivity,?_⟩
  filter_upwards [hu,hd] with L h1 h2
  intro X f g u k m β t c hc
  have hm : SmallShift L m :=
    ⟨t.mod0,t.small.trans (Real.rpow_le_self_of_one_le t.large.le b_le)⟩
  have hn := h2 c k m β (eta_le t) hm.1 _ (align_bound f g) X (X_cover t) f g t.hf t.hg
  rw [c.expanded hc X f g k m β hm] at hn
  exact c.solution_bound hC (fun I => c.gather (c.rawAt X f g k m β I))
    (fun I => c.gather (c.fitAt X f g k m β I)) _ hn
    (c.error_gather hc t.hf t.hg (X_big t) k m β)
    (h1 X f g u k m β t c hc) (c.leading_bound t β)

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma rate_slack : 12 * b ≤ a := by
  have := W_pos
  rw [a,b]
  field_simp
  norm_num

lemma eps_rate : c.eps ≤ exp 1 * (L^(-11*b) * decay L) := by
  refine c.eps_bound.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [decay, ← Real.rpow_add c.positive]
  exact Real.rpow_le_rpow_of_exponent_le c.large (by linarith [rate_slack])

lemma normalize {C X : ℝ} (hC : 0 ≤ C) (hx : 0 < X) {r : G → ℝ} {z : ℂ}
    (hm : L^(-11*b) * (c.S*c.V) / 2 ≤ c.mainMass r)
    (hz : ‖(c.mainMass r:ℂ) * (z / (X:ℂ))‖ ≤ C * (c.S*c.V) * c.eps) :
    ‖z‖ ≤ 2 * C * exp 1 * X * decay L := by
  have hs := c.sv_pos
  have hr := Real.rpow_pos_of_pos c.positive (-11*b)
  have hu : 0 < L^(-11*b) * (c.S*c.V) / 2 := by positivity
  have h0 := hu.trans_le hm
  rw [norm_mul,norm_div, Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h0.le,Real.norm_of_nonneg hx.le] at hz
  apply le_of_mul_le_mul_left _ hu
  have hh := (mul_le_mul_of_nonneg_right hm (div_nonneg (norm_nonneg z) hx.le)).trans
    (hz.trans (mul_le_mul_of_nonneg_left c.eps_rate (mul_nonneg hC hs.le)))
  rw [← mul_div_assoc,div_le_iff₀ hx] at hh
  exact hh.trans_eq (by ring)

end Columns

theorem dense : DenseGoal := by
  obtain ⟨C,hC,hb⟩ := Columns.normalized_main
  refine ⟨2*C*exp 1,by positivity,?_⟩
  filter_upwards [hb] with L hu
  intro X f g j η q β D c hc hm
  exact c.normalize hC (by linarith [D.hx] : 0 < X) hm (hu X f g j η q β D c hc)

theorem disk_bound : LargeDisk := reduce_dense dense
