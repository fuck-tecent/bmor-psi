import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Mass104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {a : Bool} {C : Cl} {r : ℕ}

theorem atom_middle (h : Sparse L) (hr : r ∈ Ico 250 j) (hj : j < 1326)
    (ih : ∀ t < j, 0 < t → ∀ D, D ∉ neutral a → massSum a L t D ≤ stepR a t) :
    (∑ q ∈ sliceQ L r, contribution a L j C q) ≤
      ((possible a C).card:ℝ) * density * stepR a (j-r) := by
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  have hv := sum_le_sum (s := possible a C) (fun D _ => h.2 r
    (mem_Ico.mpr ⟨hr₁,hr₂.trans hj⟩) D)
  rw [sum_const,nsmul_eq_mul] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (step_nonneg _ _))
  unfold loadOf
  rw [sum_fibers _ _ (fun q => cl (value q)),sum_mul,sum_filter]
  exact sum_le_sum fun q hq => per_atom h hq hr₂ ih

theorem reverse_step (j : ℕ) (a : Bool) :
    (∑ r ∈ Icc (start a) j, stepR a (j-r)) = ∑ t ∈ range (j+1-start a), stepR a t := by
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  intro i hi
  rfl

theorem master_bound (h : Sparse L) (hj : j ∈ Ico (start a) 1326) {e : ℝ}
    (he : (∑ q ∈ sliceQ L j, contribution a L j C q) ≤ e)
    (ih : ∀ t < j, 0 < t → ∀ D, D ∉ neutral a → massSum a L t D ≤ stepR a t) :
    (j:ℝ) * massSum a L j C ≤ e + ((possible a C).card:ℝ) * density *
      (∑ t ∈ range (j+1-start a), stepR a t) := by
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  refine (atom_range a h.1 C j).trans ?_
  calc
    _ ≤ ∑ r ∈ Icc (start a) j, ((if r = j then e else 0) +
        ((possible a C).card:ℝ) * density * stepR a (j-r)) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hr
      rcases hb.eq_or_lt with rfl|hlt
      · rw [if_pos rfl]
        exact he.trans (le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) density_pos.le) (step_nonneg _ _)))
      rw [if_neg hlt.ne,zero_add]
      exact atom_middle h (mem_Ico.mpr ⟨(start_range a).1.trans ha,hlt⟩) hj₂ ih
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',if_pos (mem_Icc.mpr ⟨hj₁,le_rfl⟩),← mul_sum,reverse_step]

theorem Sparse.outside (h : Sparse L) (h6 : Six) (a : Bool) :
    ∀ j < 1326, 0 < j → ∀ C, C ∉ neutral a → massSum a L j C ≤ stepR a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hp C hc
    by_cases ht : j < start a
    · rw [tiny_mass h.1 C hp ht]
      exact step_nonneg _ _
    have he : j ∈ Ico (start a) 1326 := mem_Ico.mpr ⟨le_of_not_gt ht,hj⟩
    have hx := master_bound h he (atom_endpoint h C
      (mem_Ico.mpr ⟨(start_range a).1.trans (le_of_not_gt ht),hj⟩) a)
      (fun t ht => ih t ht (ht.trans hj))
    rw [possible_card h6,if_neg hc,h6.eq,← div_eq_mul_one_div] at hx
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hp : (0:ℝ) < j)).mp
      (hx.trans (recurrence a he).1)

def NoSquares (L : ℝ) : Prop :=
  ∀ j ∈ Ico 250 1326, squareLoad L j ≤ 1/100000000000

theorem noSquares : ∀ᶠ L in atTop, NoSquares L :=
  (eventually_all_finset _).mpr (fun j _ => squares_small j)

theorem Sparse.inside (h : Sparse L) (h6 : Six) (hsq : NoSquares L)
    (hj : j ∈ Ico (start a) 1326) (hc : C ∈ neutral a) :
    massSum a L j C ≤ doneR a j := by
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have ha := (start_range a).1.trans hj₁
  have hx := master_bound h hj ((neutral_endpoint h.1 hc j).trans
    (hsq j (mem_Ico.mpr ⟨ha,hj₂⟩))) (fun t ht => h.outside h6 a t (ht.trans hj₂))
  rw [possible_card h6,if_pos hc,h6.eq,← div_eq_mul_one_div] at hx
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (by omega : 0 < j) : (0:ℝ) < j)).mp
    (hx.trans (recurrence a (mem_Ico.mpr ⟨hj₁,hj₂⟩)).2)


end Disc104.Fine
end
