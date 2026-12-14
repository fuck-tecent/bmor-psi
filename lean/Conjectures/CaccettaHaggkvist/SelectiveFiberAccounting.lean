import Mathlib

noncomputable section
namespace T345
open Finset
open scoped Classical in
lemma fibreSum (k : ℕ) (V : Type) [Fintype V] (z : V → ℚ) (U : Finset V)
    {R : Type} [AddCommMonoid R] (g : V → R) :
    (∑ p ∈ (univ : Finset (V × Fin (k+1))).filter
      (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0)), g p.1) =
    ∑ i ∈ univ.filter (fun i => 0 < z i), if i ∈ U then g i else (k+1) • g i := by
  classical
  rw [sum_filter,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro i _
  have hz (j : Fin (k+1)) : j.val = 0 ↔ j = 0 := by
    exact ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  by_cases h : 0 < z i
  · by_cases hi : i ∈ U
    · simp [h,hi,hz]
    · simp [h,hi]
  · simp [h]

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Clone : Type := V × Fin (k+1)
    let Fib : Vec → Finset V → Finset Clone := fun z U => Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
    let Share : Vec → Finset V → Clone → ℚ := fun z U p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    (∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (Fib z U).card = (Pos z).card + k * (Pos z \ U).card ∧ ∀ S : Finset V, (∑ p ∈ (Fib z U).filter (fun p => p.1 ∈ S), Share z U p) = Mass z S)
) := by
  classical
  intro k V inst ne Vec Mass Clone Fib Share Pos z hn U
  constructor
  · have a : (Fib z U).card = ∑ i ∈ Pos z, if i ∈ U then 1 else k+1 := by
      rw [card_eq_sum_ones]
      simpa only [smul_eq_mul,mul_one] using fibreSum k V z U (fun _ => (1 : ℕ))
    have dif : Pos z \ U = (Pos z).filter (fun i => i ∉ U) := by
      ext i
      rw [mem_sdiff]
      symm
      exact mem_filter
    have count : (Pos z \ U).card = ∑ i ∈ Pos z, if i ∉ U then (1 : ℕ) else 0 := by
      rw [dif,card_eq_sum_ones]
      exact sum_filter (fun i : V => i ∉ U) (fun _ => (1 : ℕ))
    rw [a,count,card_eq_sum_ones,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      by_cases hi : i ∈ U <;> simp [hi,add_comm]
  · intro S
    let g := fun i => if i ∈ S then (if i ∈ U then z i else z i / ((k : ℚ)+1)) else 0
    rw [sum_filter]
    change (∑ p ∈ Fib z U, g p.1) = Mass z S
    refine (fibreSum k V z U g).trans ?_
    have rhs : Mass z S = ∑ i ∈ Pos z, if i ∈ S then z i else 0 := by
      have e : Mass z S = ∑ i : V, if i ∈ S then z i else 0 := by
        rw [← sum_filter]
        simp [Mass]
      rw [e]
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have zero := le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))) (hn i)
      simp [zero]
    rw [rhs]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ S
    · by_cases hi : i ∈ U
      · simp [g,h,hi]
      · simp [g,h,hi,nsmul_eq_mul]
        field_simp
    · simp [g,h]

end T345
end

theorem Conjectures.CaccettaHaggkvist.SelectiveFiberAccounting : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Clone : Type := V × Fin (k+1)
    let Fib : Vec → Finset V → Finset Clone := fun z U => Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
    let Share : Vec → Finset V → Clone → ℚ := fun z U p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    (∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (Fib z U).card = (Pos z).card + k * (Pos z \ U).card ∧ ∀ S : Finset V, (∑ p ∈ (Fib z U).filter (fun p => p.1 ∈ S), Share z U p) = Mass z S)
) := by
  classical
  exact T345.bound
