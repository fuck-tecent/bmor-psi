import Mathlib
import Conjectures.TuranHypergraphs.BalancedBaseline
import Conjectures.TuranHypergraphs.MinimumHoleReduction
import Conjectures.TuranHypergraphs.ComplementDuality
import Conjectures.TuranHypergraphs.GraphDerivedCoverElimination
import Conjectures.TuranHypergraphs.RouteZeroFloorUpgrade
import Conjectures.TuranHypergraphs.FiveCliqueOrderEightAndDeCaen

open Finset

-- The mixed triples of two equal parts are exactly the complement of
-- the baseline cover. Clear the denominator in both binomial coefficients.
private theorem evenTripleCount (n : ℕ) :
    (2*n).choose 3 = 2*n.choose 3 + n^2*(n-1) := by
  have triples (a : ℕ) : 6 * a.choose 3 = a * (a-1) * (a-2) := by
    have h := Nat.choose_succ_right_eq a 2
    have g := Nat.choose_succ_right_eq a 1
    rw [Nat.choose_one_right] at g
    change a.choose 2 * 2 = a * (a-1) at g
    change a.choose 3 * 3 = a.choose 2 * (a-2) at h
    rw [← g,show 6 * a.choose 3 = 2 * (a.choose 3 * 3) by ring,h]
    ring
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [triples,mul_add,mul_left_comm 6 2,triples]
  rcases n with _|(_|n)
  · decide
  · decide
  · rw [show 2*(n+2)-1=2*n+3 by omega,show 2*(n+2)-2=2*n+2 by omega,
        show n+2-1=n+1 by omega,show n+2-2=n by omega]
    ring

set_option maxHeartbeats 2500000 in

theorem Conjectures.TuranHypergraphs.EvenFiveCliqueEndpoint : (by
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
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    let Screen : Block → Block → Fam → Fam → Prop := fun A B H X => 4 ≤ n ∧ Legal A B H X ∧ Incidence A B H X ∧ Exchange A B H X ∧ Average H X ∧ Pressure A B H X ∧ Profile A B H X
    let HasWide : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∨ Wide B A H X x D b
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    let Narrow : Block → Block → Fam → Fam → Prop := fun A B H X => ¬ HasWide A B H X ∧ (∀ x ∈ X, ∃ j ∈ Own A B H X x, ∃ l ∈ Own A B H X x, j.1 ≠ l.1) ∧ 2 * X.card + Overlap A B H X ≤ 8 * (Jobs A B H).card
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    let Scar : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∧ n + (Miss B X x D b).card ≤ X.card
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    let Free : Fam → Prop := fun F => (∀ e ∈ F, e.card = 3) ∧ ∀ S : Block, S.card = 5 → ¬ S.powersetCard 3 ⊆ F
    (∃ F, Free F ∧ F.card = n ^ 2 * (n - 1)) ∧
    (n ≤ 4 → ∀ F, Free F → F.card ≤ n ^ 2 * (n - 1)) ∧
    (∀ G : V → V → Prop, (∀ x, ¬ G x x) → (∀ x y, G x y → G y x) →
      let Mono : Fam := All.filter (fun e =>
        (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
      Cover Mono → 2 * n.choose 3 ≤ Mono.card) ∧
    (∀ F, Free F → n ^ 2 * (n - 1) < F.card →
      5 ≤ n ∧
      36 * F.card ≤ (2 * n) * (2 * n - 1) * (10 * n - 8) ∧
      ∃ A B H X, Core A B H X ∧ 6 ≤ H.card ∧ Screen A B H X ∧
        (Narrow A B H X ∨ Scar A B H X ∨ Scar B A H X))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Marks First Second Opp Adj Neigh Back Hall Exact Tight Touch Reach Augment Incidence Side Jobs Load Room Overlap Unmarked Unsum Primary Secondary Profile Degree Enter Exchange Average Risk Wide Pressure Screen HasWide Own Narrow Shared Miss Scar Fail Core Free
  -- A violation on the free-family side produces a minimal hole configuration.
  have reduce (F : Fam) (hf : Free F) (big : n ^ 2 * (n - 1) < F.card) :
      ∃ A B H X, Core A B H X := by
    apply Conjectures.TuranHypergraphs.MinimumHoleReduction n
    by_contra none
    apply big.not_ge
    refine (Conjectures.TuranHypergraphs.ComplementDuality n).mpr ?_ F hf
    exact fun C hc => le_of_not_gt (fun small => none ⟨C,hc,small⟩)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨⟨A,B,part⟩,base⟩ := Conjectures.TuranHypergraphs.BalancedBaseline n
    obtain ⟨hc,sz⟩ := base A B part
    refine ⟨All \ Base A B, ⟨?_,?_⟩,?_⟩
    · intro e he
      exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2
    · intro S hs sub
      obtain ⟨e,he,es⟩ := hc.2 S (mem_powersetCard.mpr ⟨subset_univ _,hs⟩)
      exact (mem_sdiff.mp (sub (mem_powersetCard.mpr ⟨es,(mem_powersetCard.mp (hc.1 he)).2⟩))).2 he
    · have q : (Base A B).card = 2 * n.choose 3 := sz
      rw [card_sdiff_of_subset (show Base A B ⊆ All from hc.1),q]
      have count : All.card = (2*n).choose 3 := by simp [All,Block,V]
      rw [count, evenTripleCount, Nat.add_sub_cancel_left]
  · intro hn F hf
    by_contra! big
    obtain ⟨A,B,H,X,core⟩ := reduce F hf big
    exact (Conjectures.TuranHypergraphs.RouteZeroFloorUpgrade n A B H X core).1.not_gt
      (Nat.lt_succ_of_le hn)
  · intro G loop symm Mono
    exact (Conjectures.TuranHypergraphs.GraphDerivedCoverElimination n G loop symm).2
  · intro F hf big
    obtain ⟨A,B,H,X,core⟩ := reduce F hf big
    obtain ⟨hn,hs,rest⟩ := Conjectures.TuranHypergraphs.RouteZeroFloorUpgrade n A B H X core
    refine ⟨hn,?_,A,B,H,X,core,hs,rest⟩
    have d := (Conjectures.TuranHypergraphs.FiveCliqueOrderEightAndDeCaen.2.2
      (2*n) F hf.1 hf.2).2
    rw [show 10*n = 5*(2*n) by ring]
    exact d
