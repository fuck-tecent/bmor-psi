import Mathlib

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {s : Finset α} {R : α → α → Prop}

def StrictOn (s : Finset α) (R : α → α → Prop) : Prop :=
  (∀ i ∈ s, ¬ R i i) ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, R i j → R j k → R i k

def chains (s : Finset α) (R : α → α → Prop) : Finset (Finset α) :=
  s.powerset.filter (fun C => (C : Set α).Pairwise (fun i j => R i j ∨ R j i))

theorem mem_chains {C : Finset α} :
    C ∈ chains s R ↔ C ⊆ s ∧ (C : Set α).Pairwise (fun i j => R i j ∨ R j i) := by
  simp only [chains, mem_filter, mem_powerset]

@[simp] theorem empty_mem_chains : ∅ ∈ chains s R := by
  simp [mem_chains]

@[simp] theorem singleton_mem_chains {i : α} (hi : i ∈ s) : {i} ∈ chains s R := by
  simp [mem_chains, hi]

theorem mem_chains_of_subset {C D : Finset α} (hC : C ∈ chains s R) (h : D ⊆ C) :
    D ∈ chains s R :=
  mem_chains.mpr ⟨h.trans (mem_chains.mp hC).1, (mem_chains.mp hC).2.mono h⟩

structure IsLaw (s : Finset α) (π : α → ℝ) : Prop where
  pos : ∀ i ∈ s, 0 < π i
  total : ∑ i ∈ s, π i = 1

theorem IsLaw.nonempty {π : α → ℝ} (hπ : IsLaw s π) : s.Nonempty := by
  by_contra hs
  have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
  have h := hπ.total
  simp [he] at h

structure Feasible (s : Finset α) (R : α → α → Prop) (a : α → ℝ) : Prop where
  pos : ∀ i ∈ s, 0 < a i
  bound : ∀ C ∈ chains s R, ∑ i ∈ C, a i ≤ 1

theorem Feasible.le_one {a : α → ℝ} (ha : Feasible s R a) {i : α} (hi : i ∈ s) : a i ≤ 1 := by
  simpa using ha.bound {i} (singleton_mem_chains hi)

def cost (s : Finset α) (π a : α → ℝ) : ℝ :=
  ∑ i ∈ s, π i * (-Real.log (a i))

def marginal (s : Finset α) (R : α → α → Prop) (q : Finset α → ℝ) (i : α) : ℝ :=
  ∑ C ∈ chains s R, if i ∈ C then q C else 0

structure OptimalLaw (s : Finset α) (R : α → α → Prop) (π a : α → ℝ)
    (q : Finset α → ℝ) : Prop where
  feasible : Feasible s R a
  minimal : ∀ u : α → ℝ, Feasible s R u → cost s π a ≤ cost s π u
  nonneg : ∀ C ∈ chains s R, 0 ≤ q C
  total : ∑ C ∈ chains s R, q C = 1
  marginal_eq : ∀ i ∈ s, π i = a i * marginal s R q i
  tight : ∀ C ∈ chains s R, 0 < q C → ∑ i ∈ C, a i = 1

theorem sum_mul_marginal (q : Finset α → ℝ) (u : α → ℝ) :
    ∑ i ∈ s, u i * marginal s R q i = ∑ C ∈ chains s R, q C * ∑ i ∈ C, u i := by
  unfold marginal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C hC => ?_
  calc
    ∑ i ∈ s, u i * (if i ∈ C then q C else 0) =
        ∑ i ∈ s, if i ∈ C then q C * u i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [mul_comm]
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : s.filter (fun i => i ∈ C) = C := by
        ext i
        simp only [mem_filter]
        exact ⟨fun hi => hi.2, fun hi => ⟨(mem_chains.mp hC).1 hi, hi⟩⟩
      rw [h]

theorem cost_nonneg {π a : α → ℝ} (hπ : IsLaw s π) (ha : Feasible s R a) :
    0 ≤ cost s π a := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hπ.pos i hi).le (neg_nonneg.mpr (Real.log_nonpos (ha.pos i hi).le (ha.le_one hi)))

theorem const_feasible {H : ℕ} (hH : 0 < H) (hh : ∀ C ∈ chains s R, C.card ≤ H) :
    Feasible s R (fun _ => (H : ℝ)⁻¹) := by
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  refine ⟨fun _ _ => inv_pos.mpr hHr, ?_⟩
  intro C hC
  simpa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, (div_le_one hHr)] using
    (show (C.card : ℝ) ≤ H by exact_mod_cast hh C hC)

theorem OptimalLaw.cost_le_log_height {π a : α → ℝ} {q : Finset α → ℝ} {H : ℕ}
    (h : OptimalLaw s R π a q) (hπ : IsLaw s π) (hH : 0 < H)
    (hh : ∀ C ∈ chains s R, C.card ≤ H) : cost s π a ≤ Real.log (H : ℝ) := by
  have h' := h.minimal _ (const_feasible hH hh)
  simpa only [cost, Real.log_inv, neg_neg, ← Finset.sum_mul, hπ.total, one_mul] using h'

end Erdos838.Poset
