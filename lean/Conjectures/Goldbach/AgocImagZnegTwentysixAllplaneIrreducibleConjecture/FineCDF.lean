import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Euler104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Mine41 Real
noncomputable section
namespace Disc104.Fine

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

theorem tail_exp (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hw' : (∑ i ∈ s, g i * w i) ≤ 211/10) :
    avg g s (fun d => bit (50 < wt w d)) ≤ 1/100000 := by
  apply (mul_le_mul_iff_right₀ (exp_pos 50)).mp
  rw [← avg_mul]
  refine le_trans ?_ ((avg_exp hg hw).trans ?_)
  · refine avg_mono hg fun d _ => ?_
    by_cases h : 50 < wt w d
    · rw [bit_yes h,mul_one]
      exact exp_le_exp.mpr h.le
    rw [bit_no h,mul_zero]
    exact (exp_pos _).le
  apply le_trans (exp_le_exp.mpr (show 7/4 * ∑ i ∈ s, g i * w i ≤ 37 by linarith))
  rw [show (50:ℝ) = 37 + (13:ℕ)*1 by norm_num,exp_add,exp_nat_mul,mul_assoc]
  have h : (2.7:ℝ)^13 ≤ exp 1 ^13 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  exact le_mul_of_one_le_right (exp_pos 37).le (by linarith)


variable {k : ι → ℕ} {n : ℕ}

theorem cdf_discrete (hg : Regular g s) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1)
    (hc' : (∑ i ∈ s, g i * c i) ≤ 211/10)
    {D M u : ℝ} (hd : 0 < D) (hm : 0 ≤ M)
    (hw : ∀ i ∈ s, D * w i ≤ ((k i:ℝ) + c i) * M)
    (hn : ((n:ℝ)+50)*M ≤ D*u) :
    (∑ t ∈ range (n+1), pmf g s k t) - 1/100000 ≤ cdf g w s u := by
  rw [sub_le_iff_le_add,pmf_sum,cdf_avg]
  apply le_trans _ (add_le_add le_rfl (tail_exp hg hc hc'))
  rw [← avg_add]
  refine avg_mono hg fun d hs => ?_
  by_cases he : idx k d ≤ n
  · rw [bit_yes he]
    by_cases h : 50 < wt c d
    · rw [bit_yes h]
      exact le_add_of_nonneg_left (bit_nonneg _)
    have h₁ : D * wt w d ≤ ((idx k d:ℝ) + wt c d) * M := by
      rw [idx,Nat.cast_sum,wt,wt,mul_sum,← sum_add_distrib,sum_mul]
      exact sum_le_sum fun i hi => hw i (hs hi)
    have h₂ : wt w d ≤ u :=
      (mul_le_mul_iff_right₀ hd).mp (h₁.trans ((mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_le.mpr he) (le_of_not_gt h)) hm).trans hn))
    rw [bit_yes h₂]
    exact le_add_of_nonneg_right (bit_nonneg _)
  rw [bit_no he]
  exact add_nonneg (bit_nonneg _) (bit_nonneg _)


end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert
open SieveCertificate (hsum hsum_zero)

def edge (j : ℕ) : ℝ := exp (hsum j - hsum 7500)
theorem edge_pos (j : ℕ) : 0 < edge j := exp_pos _
theorem edge_last : edge 7500 = 1 := by rw [edge,sub_self,exp_zero]

theorem edge_ratio (j : ℕ) : edge (j+1) / edge j = exp (1 / ((j:ℝ)+1)) := by
  have hh : hsum (j+1) = hsum j + 1/((j:ℝ)+1) := sum_range_succ _ _
  rw [edge,edge,← exp_sub,hh]
  congr 1
  ring

theorem edge_mono : Monotone edge := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← one_le_div (edge_pos j),edge_ratio,one_le_exp_iff]
  positivity

theorem edge_le {j : ℕ} (hj : j ≤ 7500) : 7500 * edge j ≤ (j:ℝ)+1 := by
  have h : Monotone (fun i : ℕ => edge i / ((i:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    have h₁ := add_one_le_exp (1 / ((i:ℝ)+1))
    rw [← edge_ratio] at h₁
    have hp := edge_pos i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    field_simp at h₁
    linarith
  have hh := h hj
  dsimp only at hh
  rw [edge_last,div_le_div_iff₀ (by positivity) (by positivity)] at hh
  push_cast at hh
  linarith [edge_pos j]

def label (M : ℝ) (p : Idl) : ℕ :=
  if h : ∃ j : ℕ, ell p ≤ edge j * M then Nat.find h else 0

theorem label_spec (hp : ell p ≤ M) :
    ell p ≤ edge (label M p) * M ∧
    ∀ j, ell p ≤ edge j * M → label M p ≤ j := by
  have h : ∃ j : ℕ, ell p ≤ edge j * M := ⟨7500,by rw [edge_last,one_mul]; exact hp⟩
  rw [label,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ he => Nat.find_min' h he⟩

theorem label_le (hp : ell p ≤ M) : label M p ≤ 7500 :=
  (label_spec hp).2 7500 (by rw [edge_last,one_mul];exact hp)

theorem label_le_iff (hp : ell p ≤ M) (hm : 0 ≤ M) (j : ℕ) :
    label M p ≤ j ↔ ell p ≤ edge j * M :=
  ⟨fun h => (label_spec hp).1.trans (mul_le_mul_of_nonneg_right (edge_mono h) hm),
    (label_spec hp).2 j⟩

theorem label_zero (hp : ell p ≤ M) (hm : 0 ≤ M) :
    label M p = 0 ↔ ell p ≤ edge 0 * M := by
  simpa only [Nat.le_zero] using label_le_iff hp hm 0

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert
open SieveCertificate (hsum hsum_zero)

theorem label_pos (hp : ell p ≤ M) (hm : 0 ≤ M) :
    0 < label M p ↔ edge 0 * M < ell p := by
  rw [← not_le,← not_le,label_le_iff hp hm]

theorem label_succ (hp : ell p ≤ M) (hm : 0 ≤ M) (j : ℕ) :
    label M p = j+1 ↔ edge j * M < ell p ∧ ell p ≤ edge (j+1)*M := by
  rw [← not_le,← label_le_iff hp hm,← label_le_iff hp hm]
  omega

theorem edge_large : ∀ᶠ M in atTop, 0 < M ∧ 2 ≤ edge 0 * M := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop (edge_pos 0)).eventually (eventually_ge_atTop 2)] with M h h'
  exact ⟨h,h'⟩

theorem pos_set (hm : 0 < M) (hd : 2 ≤ edge 0 * M) :
    (band 2 M).filter (fun p => 0 < label M p) = band (edge 0 * M) M := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,hh⟩
    exact ⟨hp,(label_pos h₂ hm.le).mp hh,h₂⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,hd.trans_lt h₁,h₂⟩,(label_pos h₂ hm.le).mpr h₁⟩

theorem zero_set (hm : 0 < M) :
    (band 2 M).filter (fun p => label M p = 0) = band 2 (edge 0 * M) := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  have he : edge 0 * M ≤ M := mul_le_of_le_one_left hm.le
    ((edge_mono (Nat.zero_le 7500)).trans_eq edge_last)
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,hh⟩
    exact ⟨hp,h₁,(label_zero h₂ hm.le).mp hh⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,h₁,h₂.trans he⟩,(label_zero (h₂.trans he) hm.le).mpr h₂⟩

theorem succ_set (hm : 0 < M) (hd : 2 ≤ edge 0 * M) {j : ℕ} (hj : j+1 ≤ 7500) :
    (band 2 M).filter (fun p => label M p = j+1) = band (edge j*M) (edge (j+1)*M) := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  have he : edge (j+1)*M ≤ M := mul_le_of_le_one_left hm.le
    ((edge_mono hj).trans_eq edge_last)
  have hh : 2 ≤ edge j * M := hd.trans (mul_le_mul_of_nonneg_right
    (edge_mono (Nat.zero_le j)) hm.le)
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,ha⟩
    exact ⟨hp,(label_succ h₂ hm.le j).mp ha⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,hh.trans_lt h₁,h₂.trans he⟩,(label_succ (h₂.trans he) hm.le j).mpr ⟨h₁,h₂⟩⟩

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert
open SieveCertificate (hsum hsum_zero)

theorem first_mass :
    ∀ᶠ M in atTop, A 0 ≤ pmf g (band 2 M) (label M) 0 := by
  have hl := log_band_limit (edge_pos 0) (edge_mono (Nat.zero_le 7500))
  have he : log (edge 0) = -hsum 7500 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at hl
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hl.neg
  rw [← neg_mul] at ht
  filter_upwards [edge_large,ht.eventually_const_lt start_lt] with M hm h
  rw [pmf_zero (reg le_rfl M),pos_set hm.1 hm.2]
  dsimp only [Function.comp_apply] at h
  rw [one_mul,neg_neg,exp_log (factor_pos hm.2 M)] at h
  exact h.le

theorem bin_mass (j : ℕ) (hj : j ∈ Icc 1 7500) :
    Tendsto (fun M => (j:ℝ)*(∑ p ∈ band 2 M with label M p = j, g p))
      atTop (𝓝 2) := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  cases j with
  | zero => omega
  | succ j =>
    have ht := (g_band (edge_pos j) (edge_mono (Nat.le_succ j))).const_mul ((j+1:ℕ):ℝ)
    rw [edge_ratio,log_exp,Nat.cast_add,Nat.cast_one,show
      ((j:ℝ)+1) * (2 * (1 / (j+1:ℝ))) = 2 by field_simp] at ht
    apply ht.congr'
    filter_upwards [edge_large] with M hm
    rw [succ_set hm.1 hm.2 hj₂,Nat.cast_succ]

set_option maxRecDepth 64000 in
theorem masses :
    ∀ᶠ M in atTop, ∀ n ≤ 60000, A n ≤ pmf g (band 2 M) (label M) n := by
  refine pmf_eventually A_minorant (Eventually.of_forall (reg le_rfl)) first_mass bin_mass
    (shrink (edge_pos 0)) ?_
  filter_upwards [edge_large] with M hm p hp h
  have hx : p ∈ band (edge 0 * M) M := by rw [← pos_set hm.1 hm.2]; exact mem_filter.mpr ⟨hp,h⟩
  exact max_g hx

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert
open SieveCertificate (hsum hsum_zero)

def rent (M : ℝ) (p : Idl) : ℝ := if label M p = 0 then 7500 * ell p / M else 1

theorem rent_bounds (hm : 0 < M) (hp : p ∈ band 2 M) :
    0 ≤ rent M p ∧ rent M p ≤ 1 ∧ 7500*ell p ≤ ((label M p:ℝ) + rent M p) * M := by
  have hw := (mem_band.mp hp).2.2
  have he := ell_pos (mem_band.mp hp).1
  have h : 7500*ell p ≤ ((label M p:ℝ) + 1)*M := by
    have hu := mul_le_mul_of_nonneg_right (edge_le (label_le hw)) hm.le
    linarith [(label_spec hw).1]
  unfold rent
  split_ifs with hh
  · rw [hh,Nat.cast_zero,zero_add,div_mul_cancel₀ _ hm.ne']
    rw [hh,Nat.cast_zero,zero_add,one_mul] at h
    exact ⟨by positivity,(div_le_one hm).mpr h,le_rfl⟩
  exact ⟨zero_le_one,le_rfl,h⟩

set_option maxRecDepth 120000 in
theorem rent_large : ∀ᶠ M in atTop, (∑ p ∈ band (edge 0 * M) M, g p) ≤ 1901/100 := by
  have ht := g_band (edge_pos 0) (edge_mono (Nat.zero_le 7500))
  have he : log (edge 0) = -hsum 7500 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at ht
  have hh : 2 * hsum 7500 < 1901/100 := (mul_le_mul_of_nonneg_left hsum_7500 (by norm_num : (0:ℝ) ≤ 2)).trans_lt (by norm_num)
  apply (ht.eventually_lt_const hh).mono
  intro M h
  rw [one_mul] at h
  exact h.le

theorem rent_small :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 (edge 0 * M), g p * (7500 * ell p / M)) ≤ 201/100 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_id.const_mul_atTop
    (edge_pos 0)).eventually (weighted_band 2)] with M hm h
  change (∑ p ∈ band 2 (edge 0 * M), ell p * g p) ≤ 201/100 * (edge 0 * M) at h
  rw [show (∑ p ∈ band 2 (edge 0 * M), g p * (7500 * ell p / M)) =
      (7500 * ∑ p ∈ band 2 (edge 0 * M), ell p * g p) / M by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun p _ => by ring,div_le_iff₀ hm]
  have ht := edge_le (Nat.zero_le 7500)
  norm_num at ht
  linarith [mul_le_mul_of_nonneg_right ht hm.le]

theorem rent_total :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 M, g p * rent M p) ≤ 211/10 := by
  filter_upwards [edge_large,rent_large,rent_small] with M hm large small
  rw [← sum_filter_add_sum_filter_not _ (fun p => label M p = 0)]
  have hu : (∑ p ∈ band 2 M with label M p = 0, g p * rent M p) ≤ 201/100 := by
    rw [← zero_set hm.1] at small
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_left (mem_filter.mp hp).2])) small
  have hv : (∑ p ∈ band 2 M with ¬ label M p = 0, g p * rent M p) ≤ 1901/100 := by
    rw [← pos_set hm.1 hm.2] at large
    have he : (band 2 M).filter (fun p => ¬ label M p = 0) =
        (band 2 M).filter (fun p => 0 < label M p) := by
      ext p
      simp [Nat.pos_iff_ne_zero]
    rw [he]
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_right (mem_filter.mp hp).2.ne',mul_one])) large
  linarith

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open FineCert
open SieveCertificate (hsum hsum_zero)

def Cumulative (M : ℝ) : Prop :=
  ∀ B : ℝ, 2 ≤ B → ∀ n : ℕ, n ≤ 60000 → ∀ u : ℝ, ((n:ℝ)+50)*M ≤ 7500*u →
    F n ≤ cdf g ell (band B M) u

theorem cumulative : ∀ᶠ M in atTop, Cumulative M := by
  filter_upwards [masses,rent_total,eventually_gt_atTop (0:ℝ)] with M hm hr hp
  intro B hb n hn u hu
  apply le_trans _ (cdf_sub (reg (le_refl 2) M) (weights_nn _ _) (band_subset hb le_rfl) u)
  have h := cdf_discrete (reg (le_refl 2) M)
    (fun p h => ⟨(rent_bounds hp h).1,(rent_bounds hp h).2.1⟩)
    hr (by norm_num : (0:ℝ) < 7500) hp.le (fun p h => (rent_bounds hp h).2.2) hu
  rw [F_eq]
  exact le_trans (sub_le_sub_right (by
    exact sum_le_sum fun i hi => hm i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn)) _)
    h


end Disc104.Fine
end
