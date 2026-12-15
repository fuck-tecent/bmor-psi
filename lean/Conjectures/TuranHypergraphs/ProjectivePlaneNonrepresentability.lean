import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PlaneCert

-- The triples on the 13 translates of the difference set {0,1,3,9}.
-- Bit (2^a + 2^b + 2^c) records membership of {a,b,c}.
-- Multiplication by 2 modulo 8191 rotates a 13-bit incidence vector.
private def orbit (b : ℕ) : ℕ :=
  ((List.range 13).map fun i => (2 : ℕ) ^ (b * 2^i % 8191)).sum

-- The four masks are the triples obtained by deleting one point of the line.
private def table : ℕ := orbit 11 + orbit 515 + orbit 521 + orbit 522

private def hit (e : Finset (Fin 13)) : Bool :=
  table.testBit (∑ x ∈ e, 2^x.val)

private def blocks : Finset (Finset (Fin 13)) :=
  ((Finset.univ : Finset (Fin 13)).powersetCard 3).filter (fun e => hit e = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem size : blocks.card = 52 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem four : ∀ Q ∈ (Finset.univ : Finset (Fin 13)).powersetCard 4, ((Q.powersetCard 3).filter (fun e => hit e = true)).card ≠ 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem five : ∀ S ∈ (Finset.univ : Finset (Fin 13)).powersetCard 5, ∃ e ∈ S.powersetCard 3, hit e = true := by decide +kernel

open scoped Classical

private theorem three {G : Fin 13 → Fin 13 → Prop}
    (symm : ∀ x y, G x y → G y x)
    (he : blocks = ((Finset.univ : Finset (Fin 13)).powersetCard 3).filter (fun e =>
      (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v)))
    (a b c : Fin 13) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Finset (Fin 13)) ∈ blocks ↔ ((G a b ↔ G a c) ∧ (G a b ↔ G b c)) := by
  classical
  rw [he, Finset.mem_filter]
  have hm : ({a,b,c} : Finset (Fin 13)) ∈ (Finset.univ : Finset (Fin 13)).powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [hab,hac,hbc]⟩
  rw [and_iff_right hm]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have sab : G b a ↔ G a b := ⟨symm _ _, symm _ _⟩
  have sac : G c a ↔ G a c := ⟨symm _ _, symm _ _⟩
  have sbc : G c b ↔ G b c := ⟨symm _ _, symm _ _⟩
  grind only

-- The restriction to six points already obstructs every graph.
set_option maxHeartbeats 1500000 in
private theorem obstruction (G : Fin 13 → Fin 13 → Prop)
    (symm : ∀ x y, G x y → G y x)
    (he : blocks = ((Finset.univ : Finset (Fin 13)).powersetCard 3).filter (fun e =>
      (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))) :
    False := by
  classical
  have h013 := (three symm he 0 1 3 (by decide) (by decide) (by decide)).mp (by decide +kernel)
  have h045 := (three symm he 0 4 5 (by decide) (by decide) (by decide)).mp (by decide +kernel)
  have h124 := (three symm he 1 2 4 (by decide) (by decide) (by decide)).mp (by decide +kernel)
  have h235 := (three symm he 2 3 5 (by decide) (by decide) (by decide)).mp (by decide +kernel)
  have h014 := mt (three symm he 0 1 4 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h034 := mt (three symm he 0 3 4 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h035 := mt (three symm he 0 3 5 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h123 := mt (three symm he 1 2 3 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h134 := mt (three symm he 1 3 4 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h135 := mt (three symm he 1 3 5 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h145 := mt (three symm he 1 4 5 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h234 := mt (three symm he 2 3 4 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h245 := mt (three symm he 2 4 5 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  have h345 := mt (three symm he 3 4 5 (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  clear he symm
  grind only

end PlaneCert

open PlaneCert in
theorem Conjectures.TuranHypergraphs.ProjectivePlaneNonrepresentability : (by
  classical
  exact ∃ C : Finset (Finset (Fin 13)),
    C ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 3 ∧
    (∀ S ∈ (Finset.univ : Finset (Fin 13)).powersetCard 5, ∃ e ∈ C, e ⊆ S) ∧
    C.card = 52 ∧
    (∀ Q ∈ (Finset.univ : Finset (Fin 13)).powersetCard 4, (Q.powersetCard 3 ∩ C).card ≠ 3) ∧
    (∀ G : Fin 13 → Fin 13 → Prop,
      (∀ x, ¬ G x x) →
      (∀ x y, G x y → G y x) →
      C ≠ ((Finset.univ : Finset (Fin 13)).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v)))) := by
  classical
  refine ⟨blocks, Finset.filter_subset _ _, ?_, size, ?_, ?_⟩
  · intro S hS
    obtain ⟨e,he,hb⟩ := five S hS
    obtain ⟨hes,hc⟩ := Finset.mem_powersetCard.mp he
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ e,hc⟩,hb⟩,hes⟩
  · intro Q hQ
    have h : Q.powersetCard 3 ∩ blocks = (Q.powersetCard 3).filter (fun e => hit e = true) := by
      ext e
      simp only [blocks, Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      grind only
    rw [h]
    exact four Q hQ
  · intro G _ symm he
    exact obstruction G symm he
