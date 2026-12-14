import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramAvg
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramCS
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramInv
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscSmooth

/-! Bound the coincident columns by counting and average the distinct columns
over the bins of the row index. -/

open Finset
namespace Slope.Data
variable {p : Data}

private theorem counted {S : Finset ℕ} {A : ℕ → ℝ} {R B : ℝ}
    (hS : (S.card : ℝ) ≤ R) (hb : 0 ≤ B) (ha : ∀ s ∈ S, A s ≤ B) :
    (∑ s ∈ S, A s) ≤ R * B := by
  refine (sum_le_card_nsmul S A B ha).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hS hb

private theorem atom_le_one (hp : p.OK) {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S)
    (f u y : ℕ) (h : ℤ) : ‖p.atom f u y s t h‖ ≤ 1 := by
  have h1 : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  have hunit (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  rw [atom, norm_mul, phase, invPhase, hunit, mul_one]
  exact (weight_bound hp hs ht _ _ _).trans
    (div_le_self (by norm_num) (one_le_pow₀ h1))

private theorem cross_diag (hp : p.OK) (f : ℕ) (h : ℤ) :
    (∑ y ∈ p.Y, ∑ s ∈ p.S, ‖p.cross f y s s h‖) ≤ 16 * p.X^51083 := by
  have hx : 0 ≤ p.X := (by norm_num : (0:ℝ) ≤ 1000000).trans hp.big
  calc
    _ ≤ 2*p.X^20000 * (2*p.X^10080 * (2*p.X^10923 * (2*p.X^10080 * 1))) := by
      refine counted hp.Y_card (by positivity) fun y _ =>
        counted hp.S_card (by positivity) fun s hs => ?_
      have hr : p.rows f y s s ⊆ p.U := filter_subset _ _
      have hc : p.cols y s s ⊆ p.S := fun _ ht =>
        (mem_filter.mp (mem_erase.mp (mem_erase.mp ht).2).2).1
      have hr' : ((p.rows f y s s).card : ℝ) ≤ 2*p.X^10923 :=
        (Nat.cast_le.mpr (card_le_card hr)).trans hp.U_card
      have hc' : ((p.cols y s s).card : ℝ) ≤ 2*p.X^10080 :=
        (Nat.cast_le.mpr (card_le_card hc)).trans hp.S_card
      unfold cross
      refine (norm_sum_le _ _).trans (counted hr' (by positivity) fun u _ =>
        (norm_sum_le _ _).trans (counted hc' zero_le_one fun t ht => ?_))
      rw [norm_mul, norm_star]
      have ha := atom_le_one hp hs (hc ht) f u y h
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ha
    _ = 16 * (p.X^20000 * (p.X^10080 * (p.X^10923 * p.X^10080))) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]

private theorem cross_split (hp : p.OK) (f y s r : ℕ) (h : ℤ) :
    p.cross f y s r h = ∑ j ∈ p.js, p.subcross f j y s r h := by
  unfold cross subcross
  exact (sum_fiberwise_of_maps_to (g := p.bin)
    (fun u (hu : u ∈ p.rows f y s r) => bin_mem hp (mem_filter.mp hu).1) _).symm

private theorem bin_count (hp : p.OK) : (p.js.card : ℝ) ≤ 3 * p.X^210 := by
  have h1 : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  rw [js, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  have h₁ : 1 ≤ p.X^210 := one_le_pow₀ h1
  have h₂ := Nat.floor_le (show 0 ≤ 2*p.X^210 by positivity)
  linarith only [h₁, h₂]

private theorem cross_distinct (hp : p.OK) (f : ℕ) (h : ℤ)
    (ha : ∀ j : ℕ, (∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s,
      ‖p.subcross f j y s r h‖) ≤ p.X^60320) :
    (∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s, ‖p.cross f y s r h‖) ≤
      3 * p.X^60530 := by
  have hx : 0 ≤ p.X := (by norm_num : (0:ℝ) ≤ 1000000).trans hp.big
  calc
    _ ≤ ∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s, ∑ j ∈ p.js,
        ‖p.subcross f j y s r h‖ := by
      refine sum_le_sum fun y _ => sum_le_sum fun s _ => sum_le_sum fun r _ => ?_
      rw [cross_split hp]
      exact norm_sum_le _ _
    _ = ∑ j ∈ p.js, ∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s,
        ‖p.subcross f j y s r h‖ := by
      rw [sum_comm (s := p.js)]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm (s := p.js)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 3 * p.X^210 * p.X^60320 := counted (bin_count hp) (by positivity) (fun j _ => ha j)
    _ = _ := by rw [mul_assoc, ← pow_add]

private theorem gram_bound (hp : p.OK) (f : ℕ) (h : ℤ)
    (ha : ∀ j : ℕ, (∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s,
      ‖p.subcross f j y s r h‖) ≤ p.X^60320) :
    p.gram f h ≤ 19 * p.X^60530 := by
  have h1 : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  calc
    _ ≤ ‖(p.gram f h : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S, ‖p.cross f y s r h‖ := by
      rw [gram_eq]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))
    _ = (∑ y ∈ p.Y, ∑ s ∈ p.S, ‖p.cross f y s s h‖) +
        ∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s, ‖p.cross f y s r h‖ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s hs => (add_sum_erase p.S (fun r => ‖p.cross f y s r h‖) hs).symm
    _ ≤ 16 * p.X^60530 + 3 * p.X^60530 := by
      exact add_le_add ((cross_diag hp f h).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by norm_num)))
          (cross_distinct hp f h ha)
    _ = _ := by ring

private theorem osc_bound_of (hp : p.OK) (f : ℕ) (h : ℤ)
    (ha : ∀ j : ℕ, (∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S.erase s,
      ‖p.subcross f j y s r h‖) ≤ p.X^60320) :
    ‖p.osc f h‖ ≤ p.X^50770 := by
  have h1 : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  have h152 : 152 ≤ p.X^7 :=
    ((by norm_num : (152:ℝ) ≤ 1000000).trans hp.big).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 7))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ 8*p.X^41003 * (19 * p.X^60530) := (osc_sq hp f h).trans
      (mul_le_mul_of_nonneg_left (gram_bound hp f h ha) (by positivity))
    _ = 152*(p.X^41003*p.X^60530) := by ring
    _ ≤ p.X^7 * (p.X^41003*p.X^60530) := mul_le_mul_of_nonneg_right h152 (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul]

theorem osc_bound (hp : p.OK) (f : ℕ) {h : ℤ} (hh : h ∈ freq ⌊p.X^180⌋₊) :
    ‖p.osc f h‖ ≤ p.X^50770 := by
  exact osc_bound_of hp f h fun j => subcross_avg hp f j hh

end Slope.Data
