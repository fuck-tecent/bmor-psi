import Mathlib
import Conjectures.TuranHypergraphs.BalancedBaseline

private theorem TUCritical.restore : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    (∀ A B H X, Legal A B H X → ∀ D ⊆ H, Legal A B D (Neigh A B X D))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal First Second Opp Adj Neigh
    A B H X legal D sub
  have part := legal.1.1
  have base : Cover (Base A B) :=
    ((Conjectures.TuranHypergraphs.BalancedBaseline n).2 A B part).1
  have keep : Neigh A B X D ⊆ X := by
    intro x hx
    obtain ⟨h,_,hadj⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hadj with hf|hs
    · exact (Finset.mem_filter.mp hf).1
    · exact (Finset.mem_filter.mp hs).1
  refine ⟨⟨part,sub.trans legal.1.2.1,keep.trans legal.1.2.2⟩,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hi|hm
    · exact base.1 (Finset.mem_sdiff.mp hi).1
    · exact (Finset.mem_sdiff.mp (legal.1.2.2 (keep hm))).1
  intro S hS
  by_cases restored : ∃ h ∈ Base A B \ D, h ⊆ S
  · obtain ⟨h,hh,hs⟩ := restored
    exact ⟨h,Finset.mem_union_left _ hh,hs⟩
  have hole (h) (hb : h ∈ Base A B) (hs : h ⊆ S) : h ∈ D := by
    by_contra hn
    exact restored ⟨h,Finset.mem_sdiff.mpr ⟨hb,hn⟩,hs⟩
  obtain ⟨x,hx,xs⟩ := legal.2.2 S hS
  have hX : x ∈ X := by
    rcases Finset.mem_union.mp hx with hi|hm
    · obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
      exact (hn (sub (hole x hb xs))).elim
    · exact hm
  obtain ⟨xa,nb⟩ := Finset.mem_sdiff.mp (legal.1.2.2 hX)
  have cx : x.card = 3 := (Finset.mem_powersetCard.mp xa).2
  refine ⟨x,Finset.mem_union_right _ ?_,xs⟩
  have orient (L R : Block) (hd : Disjoint L R) (hu : L ∪ R = Finset.univ)
      (bl : L.powersetCard 3 ⊆ Base A B) (br : R.powersetCard 3 ⊆ Base A B)
      (opp : ∀ h ∈ L.powersetCard 3, Opp A B h = R)
      (large : 3 ≤ (S ∩ L).card) : x ∈ Neigh A B X D := by
    have xl : x ∩ L ⊆ x := Finset.inter_subset_left
    have xr : x ∩ R ⊆ x := Finset.inter_subset_left
    have small : (x ∩ L).card ≤ 3 := (Finset.card_le_card xl).trans cx.le
    obtain ⟨h,inc,mid,ch⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_inter (xl.trans xs) Finset.inter_subset_right) small large
    have hi : h ∈ L.powersetCard 3 := Finset.mem_powersetCard.mpr
      ⟨mid.trans Finset.inter_subset_right,ch⟩
    have hD := hole h (bl hi) (mid.trans Finset.inter_subset_left)
    refine Finset.mem_biUnion.mpr ⟨h,hD,?_⟩
    dsimp only [Adj]
    rw [opp h hi]
    have join : x ∩ L ∪ x ∩ R = x := by
      rw [← Finset.inter_union_distrib_left,hu,Finset.inter_univ]
    have dis : Disjoint (x ∩ L) (x ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd
    have tot := Finset.card_union_of_disjoint dis
    rw [join,cx] at tot
    have left : (x ∩ L).card ≠ 3 := by
      intro eq
      apply nb
      rw [← Finset.eq_of_subset_of_card_le xl (by omega)]
      exact bl (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,eq⟩)
    have right : (x ∩ R).card ≠ 3 := by
      intro eq
      apply nb
      rw [← Finset.eq_of_subset_of_card_le xr (by omega)]
      exact br (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,eq⟩)
    rcases show (x ∩ R).card = 1 ∨ (x ∩ L).card = 1 by omega with one|one
    · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp one
      have mem : b ∈ R := (Finset.mem_inter.mp (show b ∈ x ∩ R by rw [hb]; exact Finset.mem_singleton_self _)).2
      rw [hb,Finset.union_singleton] at join
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hX,b,mem,x ∩ L,
        Finset.mem_powersetCard.mpr ⟨inc,by omega⟩,join.symm⟩)
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
      have mem : a ∈ h := inc (by rw [ha]; exact Finset.mem_singleton_self _)
      rw [ha,Finset.singleton_union] at join
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX,a,mem,x ∩ R,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,by omega⟩,join.symm⟩)
  obtain ⟨t,bt,ts⟩ := base.2 S hS
  rcases Finset.mem_union.mp bt with ta|tb
  · obtain ⟨subA,ct⟩ := Finset.mem_powersetCard.mp ta
    exact orient A B part.1 part.2.1 Finset.subset_union_left Finset.subset_union_right
      (fun h hh => ite_eq_left (Finset.mem_powersetCard.mp hh).1)
      (ct.ge.trans (Finset.card_le_card (Finset.subset_inter ts subA)))
  · obtain ⟨subB,ct⟩ := Finset.mem_powersetCard.mp tb
    apply orient B A part.1.symm ((Finset.union_comm B A).trans part.2.1)
      Finset.subset_union_right Finset.subset_union_left _
      (ct.ge.trans (Finset.card_le_card (Finset.subset_inter ts subB)))
    intro h hh
    obtain ⟨hb,ch⟩ := Finset.mem_powersetCard.mp hh
    apply ite_eq_right
    intro ha
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < h.card by omega)
    exact Finset.disjoint_left.mp part.1 (ha hi) (hb hi)

private theorem TUUnit.hall : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    (∀ A B H X, Core A B H X → Hall A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core First Second Opp Adj
    Neigh Hall A B H X core D sub proper
  by_contra! lt
  have legal := TUCritical.restore n A B H X core.1.1 D sub
  have low := core.2 A B D _ ⟨legal,lt⟩
  exact (Finset.card_lt_card (show D ⊂ H from ⟨sub,fun rev => proper (Finset.Subset.antisymm sub rev)⟩)).not_ge low

theorem Conjectures.TuranHypergraphs.UnitDefect : (by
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
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    (∀ A B H X, Core A B H X → Exact A B H X ∧ ∀ h ∈ H, Neigh A B X (H.erase h) = X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core First Second Opp Adj
    Neigh Hall Exact A B H X core
  have hall : Hall A B H X := TUUnit.hall n A B H X core
  have smaller : X.card < H.card := core.1.2
  have lower (h) (hh : h ∈ H) : H.card - 1 ≤ (Neigh A B X (H.erase h)).card := by
    rw [← Finset.card_erase_of_mem hh]
    exact hall _ (Finset.erase_subset _ _) (fun eq =>
      Finset.notMem_erase h H (by rw [eq]; exact hh))
  have sub (D) : Neigh A B X D ⊆ X := by
    intro x hx
    obtain ⟨h,_,hadj⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hadj with hf|hs
    · exact (Finset.mem_filter.mp hf).1
    · exact (Finset.mem_filter.mp hs).1
  refine ⟨⟨hall,?_⟩,?_⟩
  · obtain ⟨h,hh⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    have bound := (lower h hh).trans (Finset.card_le_card (sub _))
    omega
  · intro h hh
    exact Finset.eq_of_subset_of_card_le (sub _) (le_trans (by omega : X.card ≤ H.card - 1) (lower h hh))
