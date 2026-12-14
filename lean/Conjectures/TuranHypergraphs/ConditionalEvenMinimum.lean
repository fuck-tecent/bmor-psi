import Mathlib
import Conjectures.TuranHypergraphs.BalancedBaseline
import Conjectures.TuranHypergraphs.MinimumHoleReduction
import Conjectures.TuranHypergraphs.CriticalSizeFloor
import Conjectures.TuranHypergraphs.BalancedSwitchStability
import Conjectures.TuranHypergraphs.AggregateSwitchCap
import Conjectures.TuranHypergraphs.StrictRepairPrice
import Conjectures.TuranHypergraphs.ExposurePressure
import Conjectures.TuranHypergraphs.PrivateNoCommonHole
import Conjectures.TuranHypergraphs.WideWindowPenalty
import Conjectures.TuranHypergraphs.NarrowOwnershipBudget
import Conjectures.TuranHypergraphs.CriticalIncidenceSystem
import Conjectures.TuranHypergraphs.JobOverlapIdentity
import Conjectures.TuranHypergraphs.HeavyResource
import Conjectures.TuranHypergraphs.GlobalUnmarkedBudget

theorem Conjectures.TuranHypergraphs.ConditionalEvenMinimum : (by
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
    let Cost : ℕ := 2*n.choose 3
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    let Incidence : Block → Block → Fam → Fam → Prop := fun A B H X => Exact A B H X ∧ Tight A B H X ∧ Touch A B H X ∧ Augment A B H X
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
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    let Exchange : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ a ∈ A, ∀ b ∈ B, Degree H a + Degree H b + (Enter A X a b).card + (Enter B X b a).card ≤ 2*(n-1).choose 2
    let Average : Fam → Fam → Prop := fun H X => 3*n*H.card + (n-2)*X.card ≤ 2*n^2*(n-1).choose 2
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let HasWide : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∨ Wide B A H X x D b
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    let Scar : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∧ n + (Miss B X x D b).card ≤ X.card
    let Narrow : Block → Block → Fam → Fam → Prop := fun A B H X => ¬ HasWide A B H X ∧ (∀ x ∈ X, ∃ j ∈ Own A B H X x, ∃ l ∈ Own A B H X x, j.1 ≠ l.1) ∧ 2 * X.card + Overlap A B H X ≤ 8 * (Jobs A B H).card
    let Screen : Block → Block → Fam → Fam → Prop := fun A B H X => 4 ≤ n ∧ Legal A B H X ∧ Incidence A B H X ∧ Exchange A B H X ∧ Average H X ∧ Pressure A B H X ∧ Profile A B H X
    let CoverMinimum : Prop := IsLeast {m : ℕ | ∃ C, Cover C ∧ C.card = m} Cost
    ((∀ A B H X, Screen A B H X → Narrow A B H X → False) → (∀ A B H X, Screen A B H X → (Scar A B H X ∨ Scar B A H X) → False) → CoverMinimum)) := by
  classical
  intro n
  dsimp only
  intro hNoNarrow hNoScar
  constructor
  · obtain ⟨⟨A₀, B₀, hP₀⟩, hBase⟩ := Conjectures.TuranHypergraphs.BalancedBaseline n
    exact ⟨A₀.powersetCard 3 ∪ B₀.powersetCard 3, hBase A₀ B₀ hP₀⟩
  · rintro m ⟨C, hCovC, rfl⟩
    by_contra hlt
    have hlt' : C.card < 2 * n.choose 3 := Nat.lt_of_not_ge hlt
    obtain ⟨A, B, H, X, hCore⟩ := Conjectures.TuranHypergraphs.MinimumHoleReduction n ⟨C, hCovC, hlt'⟩
    have hFloor := Conjectures.TuranHypergraphs.CriticalSizeFloor n A B H X hCore
    have hn4 : 4 ≤ n := hFloor.1
    have hHfloor : n + 1 ≤ H.card := hFloor.2
    have hLeg := hCore.1.1
    have hInc := Conjectures.TuranHypergraphs.CriticalIncidenceSystem n A B H X hCore
    have hExch := Conjectures.TuranHypergraphs.BalancedSwitchStability n A B H X hCore
    have hAvg := Conjectures.TuranHypergraphs.AggregateSwitchCap n (by omega) A B H X hLeg.1 hExch
    have hRes := Conjectures.TuranHypergraphs.StrictRepairPrice n A B H X hCore
    have hPres := Conjectures.TuranHypergraphs.ExposurePressure n A B H X hLeg hRes
    have hHeavy := Conjectures.TuranHypergraphs.HeavyResource n A B H X hCore.1 (by omega)
    have hOverlap := Conjectures.TuranHypergraphs.JobOverlapIdentity n A B H X hLeg
    have hBudget := Conjectures.TuranHypergraphs.GlobalUnmarkedBudget n A B H X hLeg
    have hProf := And.intro hHfloor (And.intro hHeavy (And.intro hOverlap (And.intro hBudget.1 hBudget.2)))
    have hScreen := And.intro hn4 (And.intro hLeg (And.intro hInc (And.intro hExch (And.intro hAvg (And.intro hPres hProf)))))
    by_cases hW : ∃ x D b,
        (D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ X.filter (fun y => y ⊆ insert b D) = {x}) ∨
        (D ∈ B.powersetCard 4 ∧ b ∈ A ∧ D.powersetCard 3 ⊆ H ∧ X.filter (fun y => y ⊆ insert b D) = {x})
    · obtain ⟨x, D, b, hW1 | hW2⟩ := hW
      · exact hNoScar A B H X hScreen (Or.inl ⟨x, D, b, hW1, Conjectures.TuranHypergraphs.WideWindowPenalty n A B H X x D b hLeg hW1⟩)
      · rcases hLeg with ⟨⟨⟨hDisj, hUnion, hAcard, hBcard⟩, hHsub, hXsub⟩, hCov1, hCov2⟩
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
        exact hNoScar A B H X hScreen (Or.inr ⟨x, D, b, hW2, Conjectures.TuranHypergraphs.WideWindowPenalty n B A H X x D b hLegBA hW2⟩)
    · have hExcl := Conjectures.TuranHypergraphs.PrivateNoCommonHole n A B H X hRes
      exact hNoNarrow A B H X hScreen (Conjectures.TuranHypergraphs.NarrowOwnershipBudget n A B H X hLeg hPres hExcl hW)
