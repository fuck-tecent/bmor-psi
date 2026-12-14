import Mathlib

theorem Conjectures.TuranHypergraphs.ComplementDuality : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Free : Fam → Prop := fun F => (∀ e ∈ F, e.card = 3) ∧ ∀ S : Block, S.card = 5 → ¬ S.powersetCard 3 ⊆ F
    let Cost : ℕ := 2*n.choose 3
    ((∀ F, Free F → F.card ≤ n^2*(n-1)) ↔ (∀ C, Cover C → Cost ≤ C.card))) := by
  intro n V Block Fam All Wins Cover Free Cost
  have eq3 (x : ℕ) : 6 * x.choose 3 = x * (x-1) * (x-2) := by
    calc
      6 * x.choose 3 = 2 * (x.choose (2+1) * (2+1)) := by ring
      _ = (x.choose (1+1) * (1+1)) * (x-2) := by
        rw [Nat.choose_succ_right_eq x 2]
        ring
      _ = _ := by rw [Nat.choose_succ_right_eq x 1, Nat.choose_one_right]
  have arith (k : ℕ) : (2*k).choose 3 = 2*k.choose 3 + k^2*(k-1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    rw [eq3, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 6 2, Nat.mul_assoc 2 6, eq3]
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ m =>
        rw [show 2*(m+1+1)-1 = 2*m+3 by omega, show 2*(m+1+1)-2 = 2*m+2 by omega,
          show m+1+1-1 = m+1 by omega, show m+1+1-2 = m by omega]
        ring
  have total : All.card = Cost + n^2*(n-1) := by
    unfold All Block V Cost
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, arith]
  constructor
  · intro bound C hc
    have hf : Free (All \ C) := by
      constructor
      · intro e he
        exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
      · intro S hs sub
        obtain ⟨e,he,hes⟩ := hc.2 S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩)
        have ec := (Finset.mem_powersetCard.mp (hc.1 he)).2
        exact (Finset.mem_sdiff.mp (sub (Finset.mem_powersetCard.mpr ⟨hes,ec⟩))).2 he
    have hle := bound _ hf
    have hsum := Finset.card_sdiff_add_card_eq_card hc.1
    omega
  · intro bound F hf
    have hs : F ⊆ All := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf.1 e he⟩
    have hc : Cover (All \ F) := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro S hS
      obtain ⟨e,he,hn⟩ := Finset.not_subset.mp (hf.2 S (Finset.mem_powersetCard.mp hS).2)
      obtain ⟨hes,ec⟩ := Finset.mem_powersetCard.mp he
      exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ec⟩, hn⟩, hes⟩
    have hle := bound _ hc
    have hsum := Finset.card_sdiff_add_card_eq_card hs
    omega
