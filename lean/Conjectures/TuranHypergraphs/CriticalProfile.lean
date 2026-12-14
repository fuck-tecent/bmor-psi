import Mathlib
import Conjectures.TuranHypergraphs.UnitDefect
import Conjectures.TuranHypergraphs.TightDegreeConsequences
import Conjectures.TuranHypergraphs.OppositeHoleExclusion
import Conjectures.TuranHypergraphs.CommonPairExclusion
import Conjectures.TuranHypergraphs.JobOverlapIdentity
import Conjectures.TuranHypergraphs.HeavyResource
import Conjectures.TuranHypergraphs.GlobalUnmarkedBudget

theorem Conjectures.TuranHypergraphs.CriticalProfile : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    let Unmarked : Block → Block → Fam → Block → ℕ := fun A B X h => ((Opp A B h) \ Marks (Opp A B h) X h).card
    let Unsum : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, Unmarked A B X h
    let Primary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (First (Opp A B h) X h).card
    let Secondary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (Second (Opp A B h) X h).card
    let Profile : Block → Block → Fam → Fam → Prop := fun A B H X => n+1 ≤ H.card ∧ (∃ x ∈ X, n.choose 2 < Room A B H x) ∧ (∑ x ∈ X, Room A B H x) = H.card * n.choose 2 + Overlap A B H X ∧ n * H.card ≤ Primary A B H X + Unsum A B H X ∧ Unsum A B H X ^ 2 ≤ H.card * (2 * Secondary A B H X + Unsum A B H X)
    (∀ A B H X, Core A B H X → Profile A B H X)) := by
  classical
  intro n
  dsimp only
  intro A B H X hCore
  have hFloor : 4 ≤ n ∧ n + 1 ≤ H.card := by
    have hUnit := Conjectures.TuranHypergraphs.UnitDefect n A B H X hCore
    have hEq : H.card = X.card + 1 := hUnit.1.2
    have hLeg := hCore.1.1
    rcases hLeg with ⟨⟨⟨hDisj, hUnion, hAcard, hBcard⟩, hHsub, hXsub⟩, hCov1, hCov2⟩
    have hLegBA : ((Disjoint B A ∧ B ∪ A = Finset.univ ∧ B.card = n ∧ A.card = n) ∧
        H ⊆ B.powersetCard 3 ∪ A.powersetCard 3 ∧
        X ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 \ (B.powersetCard 3 ∪ A.powersetCard 3)) ∧
        ((B.powersetCard 3 ∪ A.powersetCard 3) \ H ∪ X ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 ∧
        ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5, ∃ e ∈ (B.powersetCard 3 ∪ A.powersetCard 3) \ H ∪ X, e ⊆ S) := by
      refine ⟨⟨⟨hDisj.symm, by rw [Finset.union_comm]; exact hUnion, hBcard, hAcard⟩,
        by rw [Finset.union_comm]; exact hHsub,
        by rw [Finset.union_comm]; exact hXsub⟩,
        by rw [Finset.union_comm (B.powersetCard 3) (A.powersetCard 3)]; exact hCov1,
        fun S hS => by rw [Finset.union_comm (B.powersetCard 3) (A.powersetCard 3)]; exact hCov2 S hS⟩
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨h₀, hh₀H⟩ := hHne
    have hn3 : 3 ≤ n := by
      rcases Finset.mem_union.mp (hHsub hh₀H) with hA | hB
      · rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
        have := Finset.card_le_card hsub; omega
      · rcases Finset.mem_powersetCard.mp hB with ⟨hsub, hcard⟩
        have := Finset.card_le_card hsub; omega
    have hTightEq : X.card + 1 ≤ n → X.card + 1 = n := by
      intro hle
      rcases Finset.mem_union.mp (hHsub hh₀H) with hA | hB
      · exact (Conjectures.TuranHypergraphs.TightDegreeConsequences n A B H X hCore.1.1 h₀ hh₀H
          (Finset.mem_powersetCard.mp hA).1 hle).2.1
      · exact (Conjectures.TuranHypergraphs.TightDegreeConsequences n B A H X hLegBA h₀ hh₀H
          (Finset.mem_powersetCard.mp hB).1 hle).2.1
    have hn4 : 4 ≤ n := by
      by_contra hlt
      have hn_eq : n = 3 := by omega
      have hHle2 : H.card ≤ 2 := by
        calc
          H.card ≤ (A.powersetCard 3 ∪ B.powersetCard 3).card := Finset.card_le_card hHsub
          _ ≤ (A.powersetCard 3).card + (B.powersetCard 3).card := Finset.card_union_le _ _
          _ = Nat.choose n 3 + Nat.choose n 3 := by rw [Finset.card_powersetCard, Finset.card_powersetCard, hAcard, hBcard]
          _ = 2 := by rw [hn_eq]; decide
      have hXeq := hTightEq (by omega)
      omega
    refine ⟨hn4, ?_⟩
    by_contra hHlt
    have hXle : X.card + 1 ≤ n := by omega
    have hXeq := hTightEq hXle
    have hNoOpp := Conjectures.TuranHypergraphs.OppositeHoleExclusion n hn4 A B H X hCore.1.1 hXle
    by_cases hSA : (H.filter (fun h => h ⊆ A)).Nonempty
    · have hSB_empty : ¬ (H.filter (fun h => h ⊆ B)).Nonempty := fun hSB => hNoOpp ⟨hSA, hSB⟩
      have hSideA : H.filter (fun h => h ⊆ A) = H := by
        refine Finset.filter_true_of_mem fun h hh => ?_
        rcases Finset.mem_union.mp (hHsub hh) with hA | hB
        · exact (Finset.mem_powersetCard.mp hA).1
        · exact (hSB_empty ⟨h, Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hB).1⟩⟩).elim
      have hCap := Conjectures.TuranHypergraphs.CommonPairExclusion n hn3 A B H X hCore.1.1 hSideA ⟨h₀, hh₀H⟩ hXle
      omega
    · have hSideB : H.filter (fun h => h ⊆ B) = H := by
        refine Finset.filter_true_of_mem fun h hh => ?_
        rcases Finset.mem_union.mp (hHsub hh) with hA | hB
        · exact (hSA ⟨h, Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hA).1⟩⟩).elim
        · exact (Finset.mem_powersetCard.mp hB).1
      have hCap := Conjectures.TuranHypergraphs.CommonPairExclusion n hn3 B A H X hLegBA hSideB ⟨h₀, hh₀H⟩ hXle
      omega
  have hHeavy := Conjectures.TuranHypergraphs.HeavyResource n A B H X hCore.1 (by omega : 2 ≤ n)
  have hOverlap := Conjectures.TuranHypergraphs.JobOverlapIdentity n A B H X hCore.1.1
  have hBudget := Conjectures.TuranHypergraphs.GlobalUnmarkedBudget n A B H X hCore.1.1
  exact ⟨hFloor.2, hHeavy, hOverlap, hBudget.1, hBudget.2⟩
