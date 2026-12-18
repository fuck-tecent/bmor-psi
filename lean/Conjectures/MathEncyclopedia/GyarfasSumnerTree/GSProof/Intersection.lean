import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Overlap

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r h n K B E σ k d t c : ℕ} {p : Blocks g r} {X : Set g.V}
  {w : ℕ → ℕ} {F : Graph → Prop}

 
theorem hitting (q : Proxy p) (u : Record p h n K B E X) (y : g.V) (t : ℕ)
    (low : ∀ i, (next q u.C u.R i).ν (p.support y) ≤ t) :
    ∃ H : Finset u.A, H.card ≤ r*t*B ∧
      ∀ z ∈ u.C, Disjoint (u.R z) H → q.ν (p.support z ∩ p.support y) ≤ r*t := by
  let E := fun i => heavy q u.C i (p.support y) t
  have num (i) : mat u.R (E i) ≤ t := (score_le _ _ _ _ _ t).mp (low i)
  choose D hd eq using fun i => matWitness u.R (E i)
  let M := Finset.univ.biUnion D
  have bd : M.card ≤ r*t := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (D i).card) t
      (fun i _ => (eq i).le.trans (num i))
  refine ⟨M.biUnion u.R, (RoundData.sizeUnion _ _ _ u.lengths.1).trans
    (Nat.mul_le_mul_right _ bd),?_⟩
  intro z hz dis
  have avoid (i) : q.ν (p.support y ∩ p.slice i z) ≤ t := by
    by_contra! high
    have fresh : z ∉ D i := by
      intro mem
      have own := (u.owns z z).mpr rfl
      exact Finset.disjoint_left.mp dis own (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,own⟩)
    have valid : Eligible u.R (E i) (insert z (D i)) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|mx
        · exact ⟨hz,high⟩
        · exact (hd i).1 mx
      · have sub (x) (hx : x ∈ D i) : u.R x ⊆ M.biUnion u.R :=
          Finset.subset_biUnion_of_mem _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
        intro x hx v hv ne
        rcases Finset.mem_insert.mp hx with rfl|mx <;> rcases Finset.mem_insert.mp hv with rfl|mv
        · exact (ne rfl).elim
        · exact dis.mono_right (sub v mv)
        · exact (dis.mono_right (sub x mx)).symm
        · exact (hd i).2 x mx v mv ne
    have b := matBound _ valid
    rw [Finset.card_insert_of_notMem fresh,eq] at b
    omega
  let U := fun S : Finset (Fin r) => {v | v ∈ p.support y ∧ ∃ i ∈ S, v ∈ p.slice i z}
  have aux (S) : q.ν (U S) ≤ S.card*t := by
    induction S using Finset.induction_on with
    | empty =>
      exact (q.dom _).trans ((p.card _).trans (by simp [U]))
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      refine le_trans (q.mono ?_) ((q.add _ _).trans (Nat.add_le_add ih (avoid i)))
      rintro v ⟨hy,j,hj,hv⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr ⟨hy,hv⟩
      · exact Or.inl ⟨hy,j,hj,hv⟩
  have b := aux Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at b
  refine le_trans (q.mono ?_) b
  rintro v ⟨⟨i,hv⟩,hy⟩
  exact ⟨hy,i,Finset.mem_univ _,hv⟩

theorem stableRows (q : Proxy p) (X : Set g.V) (a b : ℕ)
    (big : Fintype.card (Fin r → Bool)*b < χ g.G X) :
    ∃ Y ⊆ X, b < χ g.G Y ∧ ∀ i, (∀ x ∈ Y, a < q.ν (p.slice i x)) ∨
      (∀ x ∈ Y, q.ν (p.slice i x) ≤ a) := by
  let test := fun x (i : Fin r) => decide (a < q.ν (p.slice i x))
  let Z := fun f => {x | x ∈ X ∧ test x = f}
  by_cases small : ∀ f, χ g.G (Z f) ≤ b
  · have le := chi_cover g.G Finset.univ Z b (fun f _ => small f)
    rw [Finset.card_univ] at le
    refine (big.not_ge ((chi_mono _ ?_).trans le)).elim
    exact fun x hx => ⟨test x,Finset.mem_univ _,hx,rfl⟩
  push Not at small
  obtain ⟨f,hf⟩ := small
  refine ⟨Z f,fun _ hx => hx.1,hf,?_⟩
  intro i
  by_cases h : f i = true
  · exact Or.inl fun x hx => of_decide_eq_true ((congrFun hx.2 i).trans h)
  · exact Or.inr fun x hx => le_of_not_gt fun gt =>
      h ((congrFun hx.2 i).symm.trans (decide_eq_true gt))

variable {s : FailedC F d h r σ k w} {L : Finset (Fin r)}
    {H : ∀ i, Set (s.g i).V → Prop}

def Long (s : FailedC F d h r σ k w) (L : Finset (Fin r)) (t : ℕ)
    (H : ∀ i, Set (s.g i).V → Prop) (n K B E l : ℕ) :=
  ∀ a, ∃ j W X Y q, Chain (s.p j) h n K B E a l q X ∧ Y ⊆ X ∧ Y ⊆ (s.p j).X ∧
    TwoLists (s.p j) W Y (lost (s.p j) L) t ∧ (∀ Z ⊆ Y, H j Z) ∧
    (∀ y ∈ Y, a < q.ν ((s.p j).support y)) ∧ a < (s.p j).κ W Y

theorem weaken {l a b} {q : Proxy p} (ch : Chain p h n K B E a l q X) (le : b ≤ a) :
    Chain p h n K B E b l q X := by
  induction ch with
  | start Y sub => exact .start Y sub
  | step prev sub u i big ih => exact .step ih sub u i (fun _ hx => le.trans_lt (big _ hx))

theorem longest (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ l, Long s L t H n K B E l ∧ ¬ Long s L t H n K B E (l+1) := by
  have zero : Long s L t H n K B E 0 := by
    intro a
    obtain ⟨i,W,U,sub,ls,big,hi⟩ := rich a
    obtain ⟨Y,sy,yb,ys⟩ := ((s.p i).kappa_large _ _ _).mp big
    exact ⟨i,W,U,Y,base _,.start U sub,sy,sy.trans sub,
      Positions.restrictLists ls (Set.Subset.refl _) sy,fun Z sz => hi _ (sz.trans sy),
      fun y hy => (ys y hy).trans_le ((s.p i).mono Set.inter_subset_right),
      ((s.p i).kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,yb,ys⟩⟩
  by_contra! no
  obtain ⟨l,a,hl⟩ := stop
  have all : ∀ b, Long s L t H n K B E b := Nat.rec zero no
  obtain ⟨i,W,X,Y,q,ch,sy,_,_,_,large,big⟩ := all l a
  obtain ⟨Z,sz,gt,_⟩ := ((s.p i).kappa_large _ _ _).mp big
  exact gt.not_ge ((chi_mono _ sz).trans (hl i q X ch Y sy large))

 

theorem claim16 (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ c, ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K B E c ∧
      (∀ x ∈ U, k+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U := by
  obtain ⟨l,long,no⟩ := longest rich stop
  unfold Long at no
  push Not at no
  obtain ⟨a,ha⟩ := no
  refine ⟨r*a,?_⟩
  intro b
  let M := a + b + k+n*(r*a) + Fintype.card (Fin r → Bool)*b
  obtain ⟨i,W,X,Y,q,ch,xy,sub,ls,dom,large,big⟩ := long M
  obtain ⟨Z,zy,zbig,cost⟩ := ((s.p i).kappa_large _ _ _).mp big
  obtain ⟨U,uz,ub,flat⟩ := stableRows q Z a b (lt_of_le_of_lt (by dsimp [M]; omega) zbig)
  have uy := uz.trans zy
  have keep (V) (sv : V ⊆ U) := Positions.restrictLists ls (Set.Subset.refl _) (sv.trans uy)
  have mass (x) (hx : x ∈ U) := cost x (uz hx)
  refine ⟨i,W,U,q,uy.trans sub,keep U (Set.Subset.refl _),fun V sv => dom _ (sv.trans uy),?_,
    fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (large x (uy hx)),
    ((s.p i).kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,ub,
      fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x hx)⟩⟩
  intro V vu recd
  have sy := recd.rows.trans (recd.sub.trans vu)
  let R := fun j => next q recd.C recd.R j
  let bad := fun j => {y | y ∈ recd.Y ∧ a < (R j).ν ((s.p i).support y)}
  have low (j) : χ (s.g i).G (bad j) ≤ a := by
    rcases flat j with hi|lo
    · have hq : Chain (s.p i) h n K B E a (l+1) (R j) recd.Y :=
        .step (weaken ch (by dsimp [M]; omega)) (vu.trans (uy.trans xy)) recd j
          (fun x hx => hi _ (vu hx))
      have u : bad j ⊆ U := fun _ hy => sy hy.1
      have small := ha i W recd.Y (bad j) (R j) hq (fun _ hy => hy.1)
        (u.trans (uy.trans sub)) (keep _ u) (fun S ss => dom _ (ss.trans (u.trans uy)))
        (fun _ hy => hy.2)
      exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large _ _ _).mpr
        ⟨_,Set.Subset.refl _,gt,fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x (u hx))⟩)
    · have emp : bad j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro y ⟨_,gt⟩
        obtain ⟨D,sz,_,good⟩ := (options _ _ _ _ _ _).mp gt
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt sz)
        have u := vu (recd.sub (recd.adm.sub (good z hz).1))
        exact (good z hz).2.not_ge ((q.mono Set.inter_subset_right).trans (lo _ u))
      simp [emp,chi_zero]
  let Y' := {y | y ∈ recd.Y ∧ ∀ j, (R j).ν ((s.p i).support y) ≤ a}
  refine ⟨Y',fun _ hy => hy.1,?_,?_⟩
  · have bound := chi_cover (s.g i).G Finset.univ bad a (fun j _ => low j)
    rw [Finset.card_univ,Fintype.card_fin] at bound
    refine (chi_mono _ ?_).trans bound
    rintro y ⟨hy,hn⟩
    have ex : ¬ ∀ j, (R j).ν ((s.p i).support y) ≤ a := fun he => hn ⟨hy,he⟩
    push Not at ex
    obtain ⟨j,hj⟩ := ex
    exact ⟨j,Finset.mem_univ _,hy,hj⟩
  · choose! H hH hsmall using fun y (hy : y ∈ Y') => hitting q recd y a hy.2
    refine ⟨fun y => if y ∈ Y' then H y else ∅,?_,?_⟩
    · intro y
      dsimp only
      split
      · exact hH y ‹_›
      · simp
    · intro z hz y hy
      dsimp only
      rw [ite_eq_left hy]
      exact hsmall y hy z hz

end
end GS.Overlap
