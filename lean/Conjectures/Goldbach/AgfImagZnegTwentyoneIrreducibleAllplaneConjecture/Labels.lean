import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Dimension
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.ProbabilityTable

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Labels.lean.
open Finset Filter Topology
noncomputable section
namespace Irred21.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

-- Harmonic bins and the rounding error follow SieveCertificate.
def edge (j : ℕ) : ℝ := exp (hsum j - hsum 615)
theorem edge_pos (j : ℕ) : 0 < edge j := exp_pos _
theorem edge_last : edge 615 = 1 := by rw [edge,sub_self,exp_zero]

theorem edge_ratio (j : ℕ) : edge (j+1) / edge j = exp (1 / ((j:ℝ)+1)) := by
  rw [edge,edge,← exp_sub,hsum,sum_range_succ]
  unfold hsum
  congr 1
  ring

theorem edge_mono : Monotone edge := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← one_le_div (edge_pos j),edge_ratio,one_le_exp_iff]
  positivity

theorem edge_le {j : ℕ} (hj : j ≤ 615) : 615 * edge j ≤ (j:ℝ)+1 := by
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
  have h : ∃ j : ℕ, ell p ≤ edge j * M := ⟨615,by rw [edge_last,one_mul]; exact hp⟩
  rw [label,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ he => Nat.find_min' h he⟩

theorem label_le (hp : ell p ≤ M) : label M p ≤ 615 :=
  (label_spec hp).2 615 (by rw [edge_last,one_mul];exact hp)

theorem label_le_iff (hp : ell p ≤ M) (hm : 0 ≤ M) (j : ℕ) :
    label M p ≤ j ↔ ell p ≤ edge j * M :=
  ⟨fun h => (label_spec hp).1.trans (mul_le_mul_of_nonneg_right (edge_mono h) hm),
    (label_spec hp).2 j⟩

theorem label_zero (hp : ell p ≤ M) (hm : 0 ≤ M) :
    label M p = 0 ↔ ell p ≤ edge 0 * M := by
  simpa only [Nat.le_zero] using label_le_iff hp hm 0

end Irred21.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred21.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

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
    ((edge_mono (Nat.zero_le 615)).trans_eq edge_last)
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,hh⟩
    exact ⟨hp,h₁,(label_zero h₂ hm.le).mp hh⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,h₁,h₂.trans he⟩,(label_zero (h₂.trans he) hm.le).mpr h₂⟩

theorem succ_set (hm : 0 < M) (hd : 2 ≤ edge 0 * M) {j : ℕ} (hj : j+1 ≤ 615) :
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

end Irred21.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred21.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

end Irred21.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred21.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

def rent (M : ℝ) (p : Idl) : ℝ := if label M p = 0 then 615 * ell p / M else 1

theorem rent_bounds (hm : 0 < M) (hp : p ∈ band 2 M) :
    0 ≤ rent M p ∧ rent M p ≤ 1 ∧ 615*ell p ≤ ((label M p:ℝ) + rent M p) * M := by
  have hw := (mem_band.mp hp).2.2
  have he := ell_pos (mem_band.mp hp).1
  have h : 615*ell p ≤ ((label M p:ℝ) + 1)*M := by
    have hu := mul_le_mul_of_nonneg_right (edge_le (label_le hw)) hm.le
    linarith [(label_spec hw).1]
  unfold rent
  split_ifs with hh
  · rw [hh,Nat.cast_zero,zero_add,div_mul_cancel₀ _ hm.ne']
    rw [hh,Nat.cast_zero,zero_add,one_mul] at h
    exact ⟨by positivity,(div_le_one hm).mpr h,le_rfl⟩
  exact ⟨zero_le_one,le_rfl,h⟩

set_option maxRecDepth 8192 in
theorem rent_large : ∀ᶠ M in atTop, (∑ p ∈ band (edge 0 * M) M, g p) ≤ 1401/100 := by
  have ht := g_band (edge_pos 0) (edge_mono (Nat.zero_le 615))
  have he : log (edge 0) = -hsum 615 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at ht
  have hh : 2 * hsum 615 < 1401/100 := by linarith only [hsum_615]
  apply (ht.eventually_lt_const hh).mono
  intro M h
  rw [one_mul] at h
  exact h.le

theorem rent_small :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 (edge 0 * M), g p * (615 * ell p / M)) ≤ 201/100 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_id.const_mul_atTop
    (edge_pos 0)).eventually (weighted_band 2)] with M hm h
  change (∑ p ∈ band 2 (edge 0 * M), ell p * g p) ≤ 201/100 * (edge 0 * M) at h
  rw [show (∑ p ∈ band 2 (edge 0 * M), g p * (615 * ell p / M)) =
      (615 * ∑ p ∈ band 2 (edge 0 * M), ell p * g p) / M by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun p _ => by ring,div_le_iff₀ hm]
  have ht := edge_le (Nat.zero_le 615)
  norm_num at ht
  linarith [mul_le_mul_of_nonneg_right ht hm.le]

theorem rent_total :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 M, g p * rent M p) ≤ 161/10 := by
  filter_upwards [edge_large,rent_large,rent_small] with M hm large small
  rw [← sum_filter_add_sum_filter_not _ (fun p => label M p = 0)]
  have hu : (∑ p ∈ band 2 M with label M p = 0, g p * rent M p) ≤ 201/100 := by
    rw [← zero_set hm.1] at small
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_left (mem_filter.mp hp).2])) small
  have hv : (∑ p ∈ band 2 M with ¬ label M p = 0, g p * rent M p) ≤ 1401/100 := by
    rw [← pos_set hm.1 hm.2] at large
    have he : (band 2 M).filter (fun p => ¬ label M p = 0) =
        (band 2 M).filter (fun p => 0 < label M p) := by
      ext p
      simp [Nat.pos_iff_ne_zero]
    rw [he]
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_right (mem_filter.mp hp).2.ne',mul_one])) large
  linarith

end Irred21.Sieve
