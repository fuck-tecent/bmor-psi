import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Fresh104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Price104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

open UniqueFactorizationMonoid

def chosen (j : ℕ) : Finset Cl := if j < 310 then univ else neutral true

theorem mem_chosen (j : ℕ) (C : Cl) :
    C ∈ chosen j ↔ j < 310 ∨ C ∈ neutral true := by
  rw [chosen];split <;> simp_all

theorem chosen_rate (h6 : Six) (j : ℕ) :
    ((chosen j).card:ℝ) * density + density = shareR j := by
  rw [h6.eq,chosen,shareR,share]
  by_cases hj : j < 310
  · rw [ite_eq_left hj,card_univ,show Fintype.card Cl = 6 from h6,
      show Nat.blt j 310 = true from Nat.blt_eq.mpr hj]
    norm_num
  rw [ite_eq_right hj,neutral_card,
    show Nat.blt j 310 = false from Bool.eq_false_iff.mpr (fun h => hj (Nat.blt_eq.mp h))]
  norm_num [hsize]

theorem fresh_split (hl : 0 < L) (hj : j ∈ Ico 250 1325) :
    (∑ p ∈ fresh L j, weight L p) =
      (∑ C ∈ chosen j, ∑ p ∈ qBand L j with cl p = C, invN p) +
      ∑ p ∈ qBand L j with cl p = 1, invN p := by
  have hm : (fresh L j).filter (fun p => cl p = 1) =
      (qBand L j).filter (fun p => cl p = 1) := by
    ext p
    simp only [fresh,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨hp,he⟩
    exact ⟨⟨hp,Or.inr (he.symm ▸ neutral_one true)⟩,he⟩
  rw [sum_fibers _ _ cl,← hm]
  have he : (qBand L j).filter (fun p => cl p ∈ chosen j) = fresh L j := by
    simp only [fresh,mem_chosen]
  rw [he,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := (bin_bounds hl hj (mem_filter.mp hp).1).2.1
  simp only [weight,dual,not_le.mpr h,false_or,g]
  split <;> ring

def ratio (j : ℕ) : ℝ := log ((((j:ℝ)+1)/250) / ((j:ℝ)/250))

theorem fresh_limit (h6 : Six) (hj : j ∈ Ico 250 1325) :
    Tendsto (fun L => ∑ p ∈ fresh L j, weight L p) atTop (𝓝 (shareR j * ratio j)) := by
  have h₁ := (mem_Ico.mp hj).1
  have hp : 0 < j := by omega
  have ht (C : Cl) := class_band C (by positivity : (0:ℝ) < (j:ℝ)/250)
    (by linarith : (j:ℝ)/250 ≤ ((j:ℝ)+1)/250)
  have he := (tendsto_finsetSum (chosen j) (fun C _ => ht C)).add (ht 1)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← add_mul,chosen_rate h6] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact (fresh_split hl hj).symm

theorem ratio_bounds (hj : 0 < j) :
    1/((j:ℝ)+1) ≤ ratio j ∧ ratio j ≤ 1/(j:ℝ) := by
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr hj
  rw [ratio,div_div_div_cancel_right₀ (by norm_num : (250:ℝ) ≠ 0)]
  constructor
  · have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(j:ℝ)/(j+1))
    rw [← inv_div,log_inv] at h
    have he : (j:ℝ)/(j+1) - 1 = -(1/((j:ℝ)+1)) := by field_simp;ring
    rw [inv_div,he] at h
    linarith
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<((j:ℝ)+1)/j)
  exact h.trans_eq (by field_simp;ring)

theorem clean_loss (hl : 0 < L) (hi : Rich L I) (hj : j ∈ Ico 250 1325) :
    (∑ p ∈ fresh L j, weight L p) - 10 * exp (-L) ≤ ∑ p ∈ clean L I j, weight L p := by
  let E := (fresh L j).filter (fun p => p ∣ I)
  have hc : E ⊆ (normalizedFactors I).toFinset := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff hi.1.1).mpr
      ⟨(mem_band.mp (mem_filter.mp h₁).1).1,h₂⟩)
  have hcard : (E.card:ℝ) ≤ 5 := by
    exact_mod_cast (card_le_card hc).trans ((Multiset.toFinset_card_le _).trans (hi.card_le hl))
  have h₀ : (∑ p ∈ E, weight L p) ≤ ∑ _p ∈ E, 2 * exp (-L) := by
    apply sum_le_sum
    intro p hp
    exact (wt_le L p).trans (max_g (bin_pool hl hj (mem_filter.mp (mem_filter.mp hp).1).1))
  rw [sum_const,nsmul_eq_mul] at h₀
  have he : (∑ p ∈ E, weight L p) + (∑ p ∈ clean L I j, weight L p) =
      ∑ p ∈ fresh L j, weight L p := sum_filter_add_sum_filter_not _ _ _
  linarith only [h₀,he,mul_le_mul_of_nonneg_right hcard (exp_pos (-L)).le]

structure Weighed (L : ℝ) : Prop where
  upper : ∀ j ∈ Ico 250 1325, (∑ p ∈ fresh L j, weight L p) ≤ highR j
  lower : ∀ j ∈ Ico 250 1325, ∀ I, Rich L I → lowR j ≤ ∑ p ∈ clean L I j, weight L p

theorem weighed (h6 : Six) : ∀ᶠ L in atTop, Weighed L := by
  have h : ∀ᶠ L in atTop, ∀ j ∈ Ico 250 1325,
      (∑ p ∈ fresh L j, weight L p) ≤ highR j ∧
      lowR j ≤ (∑ p ∈ fresh L j, weight L p) - 10*exp (-L) := by
    rw [eventually_all_finset]
    intro j hj
    have ht := fresh_limit h6 hj
    have hb := (bounds hj).2
    have hr := ratio_bounds (j := j) (by have := (mem_Ico.mp hj).1;omega)
    have hp : 0 ≤ shareR j := by unfold shareR;positivity
    have hu : shareR j * ratio j < highR j := by
      have hx := mul_le_mul_of_nonneg_left hr.2 hp
      rw [mul_one_div] at hx
      exact hx.trans_lt hb.2
    have hd : lowR j < shareR j * ratio j := by
      have hx := mul_le_mul_of_nonneg_left hr.1 hp
      rw [mul_one_div] at hx
      exact hb.1.trans_le hx
    have hs := ht.sub (tendsto_exp_neg_atTop_nhds_zero.const_mul 10)
    rw [mul_zero,sub_zero] at hs
    filter_upwards [ht.eventually_lt_const hu,hs.eventually_const_lt hd] with L h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with L ht hl
  exact ⟨fun j hj => (ht j hj).1, fun j hj _ hi => (ht j hj).2.trans (clean_loss hl hi hj)⟩

end Disc104.Fine
end
