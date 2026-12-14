import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Inventory

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Allowed.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def Favor (u : Bool) (J : Idl) : Prop :=
  J = 1 ∨ (Prime J ∧ cl J ≠ 1 ∧ (u = true ∨ cl J ≠ cl ram)) ∨
    (u = true ∧ ∃ p q : Idl, Prime p ∧ Prime q ∧ p*q=J ∧
      cl p ≠ 1 ∧ cl q ≠ 1 ∧ cl J ≠ 1)

def core (L : ℝ) (u : Bool) := (lot L).filter (fun I => Favor u I ∧ ell I ≤ 693/100*L)
def allowance (u : Bool) : ℝ := if u then 36/100 else 57/100

namespace Sums

variable {i j n : ℕ} {C : Cl} {u : Bool}

def clear (C : Cl) := (univ.erase (1 : Cl)).erase C

theorem clear_mass (C : Cl) : 1/2 ≤ ∑ _A ∈ clear C, density := by
  have he := add_sum_erase (univ : Finset Cl) (fun _ => density) (mem_univ (1:Cl))
  rw [total_density] at he
  unfold clear
  by_cases h : C ∈ univ.erase (1:Cl)
  · have hx := add_sum_erase (univ.erase (1:Cl)) (fun _ => density) h
    linarith [density_le]
  rw [erase_eq_of_notMem h]
  linarith [density_le]

theorem clear_one : 3/4 ≤ ∑ _A ∈ clear 1, density := by
  have he := add_sum_erase (univ : Finset Cl) (fun _ => density) (mem_univ (1:Cl))
  rw [total_density] at he
  rw [clear,erase_idem]
  linarith [density_le]

def choiceSet (L : ℝ) (C : Cl) (N : Finset ℕ) :=
  (stock L).filter fun p => bucket L p ∈ N ∧ cl p ∈ clear C

variable {N : Finset ℕ}

theorem mem_choice : p ∈ choiceSet L C N ↔
    p ∈ stock L ∧ bucket L p ∈ N ∧ cl p ≠ C ∧ cl p ≠ 1 := by
  simp [choiceSet,clear]

theorem Sound.single (h : Sound L) (hj : j ∈ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) :
    b * share j ≤ ∑ p ∈ shelf L j with cl p ∈ clear C, invN p := by
  apply (mul_le_mul_of_nonneg_right hc (share_pos _).le).trans
  rw [sum_mul,← sum_fibers (shelf L j) (clear C) cl invN]
  exact sum_le_sum fun A _ => h.floor j hj A

theorem Sound.choice (h : Sound L) (hN : N ⊆ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) (f : ℕ → ℝ) (hf : ∀ i ∈ N, 0 ≤ f i) :
    b * (∑ i ∈ N, share i * f i) ≤
       ∑ p ∈ choiceSet L C N, invN p * f (bucket L p) := by
  rw [mul_sum,← sum_fibers_eq _ N (bucket L) _ (fun _ hp => (mem_choice.mp hp).2.1)]
  refine sum_le_sum fun i hi => ?_
  have he : ((choiceSet L C N).filter fun p => bucket L p = i) =
      ((shelf L i).filter fun p => cl p ∈ clear C) := by
    ext p
    simp only [choiceSet,shelf,mem_filter]
    constructor
    · exact fun ⟨⟨hp,_,hc⟩,he⟩ => ⟨⟨hp,he⟩,hc⟩
    exact fun ⟨⟨hp,he⟩,hc⟩ => ⟨⟨hp,he.symm ▸ hi,hc⟩,he⟩
  rw [he,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (h.single (hN hi) hc) (hf i hi)).trans
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp (mem_filter.mp hp).1).2]

theorem Sound.choices (h : Sound L) (hN : N ⊆ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) :
    b * (∑ i ∈ N, share i) ≤ ∑ p ∈ choiceSet L C N, invN p := by
  simpa only [mul_one] using h.choice hN hc (fun _ => 1) (fun _ _ => zero_le_one)

theorem shelf_cost (hl : 0 < L) (hp : p ∈ stock L) :
    ell p ≤ ((bucket L p:ℝ)+1)/100*L :=
  ((bucket_eq hl (mem_band.mp hp).2.1 _) |>.mp rfl).2

theorem single_core (hl : 0 < L) (hp : p ∈ choiceSet L (if u then 1 else cl ram) (Ico 100 693)) :
    p ∈ core L u ∧ Prime p := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_choice.mp hp
  have hq := (mem_band.mp ha).1
  have hh : (bucket L p:ℝ) ≤ 692 := by exact_mod_cast Nat.le_of_lt_succ (mem_Ico.mp hb).2
  have hu : ell p ≤ 693/100*L := by nlinarith [shelf_cost hl ha]
  refine ⟨mem_filter.mpr ⟨?_,Or.inr (Or.inl ⟨hq,hd,?_⟩),hu⟩,hq⟩
  · have he : md {p} = p := prod_singleton (fun x => x) p
    rw [← he]
    exact into_lot hl (singleton_subset_iff.mpr ha) (by rw [he];linarith)
  · cases u
    · exact Or.inr hc
    exact Or.inl rfl

theorem Sound.singles (h : Sound L) (u : Bool) :
    (if u then 3/4 else 1/2) * (19315/10000) ≤ ∑ p ∈ core L u with Prime p, invN p := by
  have hc : (if u then 3/4 else 1/2) ≤ ∑ _A ∈ clear (if u then 1 else cl ram), density := by
    cases u
    · exact clear_mass _
    exact clear_one
  have hN : Ico 100 693 ⊆ Icc (100:ℕ) 694 := fun i hi => by
    rw [mem_Ico] at hi;rw [mem_Icc];omega
  have hu := (mul_le_mul_of_nonneg_left first_sum
    (show (0:ℝ) ≤ if u then 3/4 else 1/2 by split <;> norm_num)).trans (h.choices hN hc)
  exact hu.trans (sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_filter.mpr (single_core h.pos hp)) (fun _ _ _ => invN_nonneg _))

end Sums
end Irred21
