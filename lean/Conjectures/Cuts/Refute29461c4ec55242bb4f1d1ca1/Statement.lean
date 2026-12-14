import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.AuditB

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Statement.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! Equivalence between the maximum and the bound for each admissible set. -/

open Finset Filter
noncomputable section
namespace IndependentPowerAudit

theorem squares_exact {N : ℕ} {A : Finset ℕ} :
    A ⊆ squares N ↔ ∀ x ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ j^2 = x := by
  constructor
  · intro h x hx
    obtain ⟨j,hj,he⟩ := mem_image.mp (h hx)
    exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,he⟩
  · intro h x hx
    obtain ⟨j,hl,hu,he⟩ := h x hx
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hl,hu⟩,he⟩

theorem extremal_exact (N : ℕ) :
    (∃ A : Finset ℕ, A ⊆ squares N ∧ Sidon A ∧ F N = A.card) ∧
    (∀ A : Finset ℕ, A ⊆ squares N → Sidon A → A.card ≤ F N) := by
  classical
  let S := (squares N).powerset.filter Sidon
  have hs : S.Nonempty := ⟨∅,by simp [S,Sidon]⟩
  obtain ⟨A,hA,hmax⟩ := exists_mem_eq_sup S hs Finset.card
  obtain ⟨hh,h'⟩ := mem_filter.mp hA
  refine ⟨⟨A,mem_powerset.mp hh,h',hmax⟩,?_⟩
  intro B hB hsid
  have hmem : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hB,hsid⟩
  exact Finset.le_sup (f:=Finset.card) hmem

theorem target_exact : Target ↔ Explicit773 := by
  constructor
  · intro h
    obtain ⟨N₀,hN⟩ := eventually_atTop.1 h
    refine ⟨N₀,fun N hn A hs hd => ?_⟩
    have hc := (extremal_exact N).2 A (squares_exact.mpr hs) hd
    exact lt_of_le_of_lt (Nat.cast_le.mpr hc) (hN N hn)
  · rintro ⟨N₀,h⟩
    refine eventually_atTop.2 ⟨N₀,fun N hn => ?_⟩
    obtain ⟨A,hs,hd,hc⟩ := (extremal_exact N).1
    rw [hc]
    exact h N hn A (squares_exact.mp hs) hd


end IndependentPowerAudit
