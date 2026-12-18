import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination
import Conjectures.CaccettaHaggkvist.IndependenceTwoElimination
import Conjectures.CaccettaHaggkvist.OutdegreeFourElimination
import Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold
import Conjectures.CaccettaHaggkvist.IndependenceThreeConditionalEliminator
import Conjectures.CaccettaHaggkvist.HhkCklsTriangleThreshold
import Conjectures.CaccettaHaggkvist.IndegreeCyclicOutNeighborhood
import Conjectures.CaccettaHaggkvist.ThreeCliqueTriangleStructure
import Conjectures.CaccettaHaggkvist.ThreeCliqueFourFreeElimination
import Conjectures.CaccettaHaggkvist.AlphaThreeGirthFiveForcing
import Conjectures.CaccettaHaggkvist.FourFreeLowSecondNeighborhoodCycle

-- Adapted from the verified OutdegreeThreeElimination (see commit for source).
-- Use shortWalk from the same Shen layers as the degree-four proof.
section
namespace VerticalDegreeThree
open Finset Shen
open scoped Classical
variable {V : Type} {S : Finset V} {R : V → Finset V} {L : ℕ}

lemma twoBall (h : Nice S R L) (od : ∀ v ∈ S, 3 ≤ (R v).card) (hl : 3 ≤ L)
    (x : V) (hx : x ∈ S) : 7 ≤ (ball S R x 2).card := by
  obtain ⟨T, sub, ct⟩ := exists_subset_card_eq (od x hx)
  have ts : T ⊆ S := sub.trans (h.2.2.1 x hx)
  have sink : ∃ y ∈ T, ¬ (R y ∩ T).Nonempty := by
    by_contra! all
    have := (h.subset ts (card_pos.mp (by omega)) all).growth
    omega
  obtain ⟨y, hy, none⟩ := sink
  have dis : Disjoint T (R y) :=
    disjoint_left.mpr (fun _ a b => none ⟨_,mem_inter.mpr ⟨b,a⟩⟩)
  have a : Near R 1 x y := ⟨1,le_rfl,edge (sub hy)⟩
  have apart : x ∉ T ∪ R y := by
    intro e
    rcases mem_union.mp e with ux|ux
    · exact h.2.2.2 x hx 1 (by decide) (by omega) (edge (sub ux))
    · exact h.2.2.2 x hx 2 (by decide) (by omega) ((edge (sub hy)).join (edge ux))
  have ub : insert x (T ∪ R y) ⊆ ball S R x 2 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ballX _ hx _
    rcases mem_union.mp hz with hz | hz
    · exact mem_filter.mpr ⟨ts hz,1,by decide,edge (sub hz)⟩
    · exact mem_filter.mpr ⟨h.2.2.1 y (ts hy) hz,a.step hz⟩
  have b := card_le_card ub
  rw [card_insert_of_notMem apart,card_union_of_disjoint dis,ct] at b
  have := od y (ts hy)
  omega

lemma count (h : Nice S R L) (od : ∀ v ∈ S, 3 ≤ (R v).card)
    (p k : ℕ) (hp : p+1 ≤ L) (hb : ∀ x ∈ S, k ≤ (ball S R x p).card) :
    k + 3 ≤ S.card := by
  have low := sum_le_sum (s := S) (fun x hx =>
    Nat.add_le_add (hb x hx) (show 4 ≤ (ball S R x 1).card by
      obtain ⟨h0,h1⟩ := headBall h hx (by omega)
      rw [numShell S R x 0,h1,h0]
      have := od x hx
      omega))
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sums S R 1] at low
  have up := sum_le_sum (s := S) (fun x hx => cross h hx hp)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at up
  have := Nat.le_of_mul_le_mul_left (low.trans up) (card_pos.mpr h.1)
  omega

end VerticalDegreeThree

open Finset Shen VerticalDegreeThree

private theorem vertical3 : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r =>
      ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    ∀ A, Prem A 3 → Target A 3) := by
  classical
  intro V inst ne
  dsimp only
  intro A prem
  let R := fun v => univ.filter (A v)
  let L := (Fintype.card V + 3 - 1) / 3
  obtain ⟨_,nl,od⟩ := prem
  have free : ∀ x, x ∉ R x := fun x hx => nl x (mem_filter.mp hx).2
  have out : ∀ v ∈ (univ : Finset V), 3 ≤ (R v).card := fun v _ => od v
  have g : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_cases big : 10 ≤ Fintype.card V
    · exact shortWalk univ R univ_nonempty (fun _ _ => subset_univ _) out
        (by decide) (by dsimp [L]; omega) (by rw [card_univ]; dsimp [L]; omega)
    by_contra no
    have h : Nice univ R L := by
      refine ⟨univ_nonempty,fun v hv => card_pos.mp ((show 0 < 3 by decide).trans_le (out v hv)),
        fun _ _ => subset_univ _,?_⟩
      exact fun x _ d hd dl w => no ⟨d,hd,dl,x,w⟩
    obtain ⟨x,hx⟩ := h.1
    have l2 : 2 ≤ L := by
      have a := card_le_card (subset_univ (insert x (R x)))
      rw [card_univ,card_insert_of_notMem (free x)] at a
      have := out x hx
      dsimp [L]
      omega
    have base := count h out 1 4 l2 (by
      intro v hv
      obtain ⟨h0,h1⟩ := headBall h hv (by omega)
      rw [numShell _ _ v 0,h1,h0]
      have := out v hv
      omega)
    rw [card_univ] at base
    have l3 : 3 ≤ L := by dsimp [L]; omega
    have step := count h out 2 7 l3 (twoBall h out l3)
    rw [card_univ] at step
    omega
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R g free
  exact ⟨m,hm,ml,f,hf,fun i => (mem_filter.mp (hw i)).2⟩

end

set_option maxHeartbeats 2600000 in
theorem Conjectures.CaccettaHaggkvist.IndependenceThreeVerticalAssembly : (by
  classical
  let TargetK3 : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let In : Rel → V → Finset V := fun A v => Finset.univ.filter (fun u => A u v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      let IndepEq : Rel → ℕ → Prop := fun A a =>
        (∀ S : Finset V, IndepSet A S → S.card ≤ a) ∧ ∃ S : Finset V, IndepSet A S ∧ S.card = a
      let CyclicOut : Rel → V → Prop := fun A v =>
        ∃ m, 4 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let ThreeCliques : Rel → Prop := fun A =>
        ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
          ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
      let StructuredThreeClique : Rel → ℕ → Prop := fun A r =>
        ∃ (C : Fin 3 → Finset V) (s : Fin 3 → V),
          (∀ i, IsClique A (C i)) ∧
          (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
          (∀ v : V, ∃ i, v ∈ C i) ∧
          (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card ∧
          (∀ i, s i ∈ C i ∧ ∀ u ∈ C i, u ≠ s i → A u (s i)) ∧
          (∀ i j, i ≠ j → ¬ A (s i) (s j)) ∧
          (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
            let p : ℕ := (Out A (s k) ∩ C i).card
            let q : ℕ := (Out A (s k) ∩ C j).card
            let ov : ℕ := (Out A (s i) ∩ Out A (s j) ∩ C k).card
            4 * ov ≤ r ∧ 7 * r ≤ 4 * ((C i).card + (C j).card) ∧
            (2 * r ≤ (C i).card + (C j).card ∨
              (1 ≤ p ∧ 1 ≤ q ∧
                2 * r + 2 * p + q ≤ 2 * ((C i).card + (C j).card) ∧
                2 * r + p + 2 * q ≤ 2 * ((C i).card + (C j).card)))) ∧
          (Out A (s 1) ∩ Out A (s 2) ∩ C 0).card = 0 ∧
          3 ≤ (Out A (s 0) ∩ Out A (s 2) ∩ C 1).card + (Out A (s 0) ∩ Out A (s 1) ∩ C 2).card ∧
          r ≤ 2 * (C 0).card ∧ (C 0).card < r ∧ r < (C 2).card ∧ 4 * (C 2).card ≤ 5 * r
      ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → IndepEq A 3 → 5 ≤ r →
        1000 * r < 353 * Fintype.card V → Fintype.card V ≤ 3 * r → Cycle A 4 →
        (∃ v0, r ≤ (In A v0).card ∧ CyclicOut A v0) →
        (ThreeCliques A → 10 ≤ r ∧ StructuredThreeClique A r) → False
  let TargetK4 : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let OutTwo : Rel → V → Finset V := fun A v =>
        Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let FourFree : Rel → Prop := fun A =>
        (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ ¬ Cycle A 4
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      let IndepEq : Rel → ℕ → Prop := fun A a =>
        (∀ S : Finset V, IndepSet A S → S.card ≤ a) ∧ ∃ S : Finset V, IndepSet A S ∧ S.card = a
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let ThreeCliques : Rel → Prop := fun A =>
        ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
          ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
      let OutCycle567 : Rel → V → Prop := fun A v =>
        ∃ m, 5 ≤ m ∧ m ≤ 7 ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ A r, FourFree A → Prem A r → IndepEq A 3 → ¬ ThreeCliques A → 5 ≤ r →
        100000 * r < 28866 * Fintype.card V → 3 * r < Fintype.card V → Fintype.card V ≤ 4 * r →
        Cycle A 5 → (∃ v0, (OutTwo A v0).card < r ∧ OutCycle567 A v0) → False
  exact TargetK3 → TargetK4 →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      let IndepLe : Rel → ℕ → Prop := fun A a =>
        ∀ S : Finset V, IndepSet A S → S.card ≤ a
      ∀ A r, Prem A r → IndepLe A 3 → Target A r) := by
  classical
  intro TK3 TK4 hK3 hK4
  refine Conjectures.CaccettaHaggkvist.IndependenceThreeConditionalEliminator ?_
  intro V inst ne Rel Out Cycle Prem Target IndepSet IndepLe A r hp hi hn
  have hr := hp.1
  have base := Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases V A r hp
  by_contra bad
  have h5 : 5 ≤ r := by
    by_contra! hs
    apply bad
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl
    · exact base.2.1 rfl
    · exact Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination V A hp
    · exact vertical3 V A hp
    · exact Conjectures.CaccettaHaggkvist.OutdegreeFourElimination V A hp
  let v := Classical.choice ne
  have hs : Out A v ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun h => hp.2.1 v ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_univ v))).2
  have hsize : r < Fintype.card V :=
    (hp.2.2 v).trans_lt ((Finset.card_lt_card hs).trans_eq (Finset.card_univ))
  have h2 : 2*r < Fintype.card V := by
    by_contra! h
    exact bad ⟨2,le_rfl,(Nat.le_div_iff_mul_le hr).mpr (by omega),base.2.2 h⟩
  have nc2 : ¬ Cycle A 2 := fun h => bad ⟨2,le_rfl,(Nat.le_div_iff_mul_le hr).mpr (by omega),h⟩
  have nc3 : ¬ Cycle A 3 := fun h => bad ⟨3,by decide,(Nat.le_div_iff_mul_le hr).mpr (by omega),h⟩
  have hw : ∃ S : Finset V, IndepSet A S ∧ S.card = 3 := by
    by_contra hw
    apply bad
    apply Conjectures.CaccettaHaggkvist.IndependenceTwoElimination V A r hp
    intro x y z hxy hyz hxz
    by_contra! h
    have hs : IndepSet A {x,y,z} := by
      intro a ha b hb hab
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> tauto
    exact hw ⟨_,hs,by simp [hxy,hxz,hyz]⟩
  by_cases h3 : Fintype.card V ≤ 3*r
  · have hd : 1000*r < 353*Fintype.card V := by
      by_contra! h
      exact (Conjectures.CaccettaHaggkvist.HhkCklsTriangleThreshold V A r hp h).elim nc2 nc3
    have h4 : Cycle A 4 := by
      rcases Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold V A r hp (by omega) with h|h|h
      · exact (nc2 h).elim
      · exact (nc3 h).elim
      exact h
    exact hK3 V A r hp nc2 nc3 ⟨hi,hw⟩ h5 hd h3 h4 (Conjectures.CaccettaHaggkvist.IndegreeCyclicOutNeighborhood V A r hp nc2 nc3 h3).2
      (Conjectures.CaccettaHaggkvist.ThreeCliqueTriangleStructure V A r hp nc2 nc3 h3)
  have nc4 : ¬ Cycle A 4 := fun h => bad ⟨4,by decide,(Nat.le_div_iff_mul_le hr).mpr (by omega),h⟩
  have hd : 100000*r < 28866*Fintype.card V := by
    by_contra! h
    exact (Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold V A r hp h).elim nc2 (fun hh => hh.elim nc3 nc4)
  have c5 : Cycle A 5 := by
    rcases Conjectures.CaccettaHaggkvist.AlphaThreeGirthFiveForcing V A r hp hi hn with h|h|h|h
    · exact (nc2 h).elim
    · exact (nc3 h).elim
    · exact (nc4 h).elim
    exact h
  refine hK4 V A r ⟨hp.2.1,nc2,nc3,nc4⟩ hp ⟨hi,hw⟩ ?_ h5 hd (by omega) hn c5
    (Conjectures.CaccettaHaggkvist.FourFreeLowSecondNeighborhoodCycle V A r ⟨hp.2.1,nc2,nc3,nc4⟩ hp hi hn)
  intro h
  have := Conjectures.CaccettaHaggkvist.ThreeCliqueFourFreeElimination V A r hp ⟨hp.2.1,nc2,nc3,nc4⟩ h
  omega
