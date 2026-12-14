import Mathlib

open Finset
open scoped BigOperators

namespace Dot.SML

theorem progression_union_normal_form (Z : Set ℕ) (F : Finset ℕ)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2)
    (h : Z = ↑F ∪ ⋃ p ∈ (↑P : Set (ℕ × ℕ)), {n | ∃ t : ℕ, n = p.1 + p.2 * t}) :
    ∃ (G : Finset ℕ) (N M : ℕ) (R : Finset ℕ), 0 < M ∧ (∀ r ∈ R, r < M) ∧
      ∀ n : ℕ, n ∈ Z ↔ (n ∈ G ∨ (N ≤ n ∧ n % M ∈ R)) := by
  classical
  let N := P.sup Prod.fst
  let M := ∏ p ∈ P, p.2
  have hM : 0 < M := Finset.prod_pos hP
  let R := (Finset.range M).filter (fun r => ∃ p ∈ P, Nat.ModEq p.2 p.1 r)
  let G := F ∪ (Finset.range N).filter (fun r => r ∈ Z)
  have hZ (n : ℕ) : n ∈ Z ↔ (n ∈ F ∨ ∃ p ∈ P, ∃ t : ℕ, n = p.1 + p.2 * t) := by
    rw [h]
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  have hprog {n : ℕ} (hn : N ≤ n) :
      n % M ∈ R ↔ ∃ p ∈ P, ∃ t : ℕ, n = p.1 + p.2 * t := by
    have hm (p : ℕ × ℕ) (hp : p ∈ P) : Nat.ModEq p.2 (n % M) n :=
      Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem Prod.snd hp)
    have hle (p : ℕ × ℕ) (hp : p ∈ P) : p.1 ≤ n :=
      (Finset.le_sup (f := Prod.fst) hp).trans hn
    constructor
    · intro hh
      obtain ⟨p,hp,hEq⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨p,hp,(Nat.modEq_iff_exists_eq_add (hle p hp)).mp (hEq.trans (hm p hp))⟩
    · rintro ⟨p,hp,t,ht⟩
      have hEq := (Nat.modEq_iff_exists_eq_add (hle p hp)).2 ⟨t,ht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),
        ⟨p,hp,hEq.trans (hm p hp).symm⟩⟩
  refine ⟨G,N,M,R,hM,fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1,?_⟩
  intro n
  constructor
  · intro hz
    by_cases hN : N ≤ n
    · rcases (hZ n).mp hz with hf | hp
      · exact Or.inl (Finset.mem_union_left _ hf)
      · exact Or.inr ⟨hN,(hprog hN).2 hp⟩
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hN),hz⟩))
  · rintro (hG | ⟨hn,hR⟩)
    · rcases Finset.mem_union.mp hG with hf | hE
      · exact (hZ n).2 (Or.inl hf)
      · exact (Finset.mem_filter.mp hE).2
    · exact (hZ n).2 (Or.inr ((hprog hn).1 hR))

end Dot.SML
