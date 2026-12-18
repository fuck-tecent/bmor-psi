import Conjectures.WrittenOnTheWall.EvenShellTraceability.Defs

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u









namespace Graph189Conditions
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}
abbrev Traceable [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian
abbrev ConnectedAfterDeletion (G : SimpleGraph V) : Prop :=
  ∀ c : V, (G.induce {x | x ≠ c}).Connected
abbrev LongestThrough (G : SimpleGraph V) (v : V) (l : List V) : Prop :=
  ∀ r : List V, r.Nodup → r.IsChain G.Adj → v ∈ r → r.length ≤ l.length
variable [Fintype V] [DecidableEq V]
abbrev EvenBound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree
abbrev EvenBoundRight (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.distEven v ≤ G.secondSmallestDegree + 1
abbrev MaxEvenBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree
end Graph189Conditions
open Graph189Conditions

section
namespace Graph189AtomCounts
theorem atom_count {ac atc ad sc st sd bc bt bd s a : ℕ}
    (size : a = ac+atc+ad) (row : s = sc+st+sd) (col : s = atc+st+bt)
    (cSize : a ≤ ac+sc+bc) (dSize : a ≤ ad+sd+bd)
    (cCorner : 0 < ac → s < atc+st+sc) (dCorner : 0 < ad → s < atc+st+sd)
    (cOpp : 0 < bc → s ≤ bt+st+sc) (dOpp : 0 < bd → s ≤ bt+st+sd) :
    ac = 0 ∧ ad = 0 ∧ 2*a ≤ s := by
  have first : ac = 0 := by
    by_cases pos : ac = 0
    · exact pos
    have split := cCorner (by omega)
    by_cases opposite : 0 < bd
    · have := dOpp opposite
      omega
    · omega
  have last : ad = 0 := by
    by_cases pos : ad = 0
    · exact pos
    have split := dCorner (by omega)
    by_cases opposite : 0 < bc
    · have := cOpp opposite
      omega
    · omega
  have c : a ≤ sc := by
    by_cases h : 0 < bc
    · have := cOpp h
      omega
    · omega
  have d : a ≤ sd := by
    by_cases h : 0 < bd
    · have := dOpp h
      omega
    · omega
  exact ⟨first,last,by omega⟩
end Graph189AtomCounts
end

section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end

section
namespace Graph189CutCorner
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S C D T : Finset V}
omit [Fintype V] in
theorem three_parts (l : Graph189CutSides.CutSides G A B S) (X : Finset V) :
    (X ∩ A).card + (X ∩ S).card + (X ∩ B).card = X.card := by
  have dis (P Q : Finset V) (h : Disjoint P Q) : Disjoint (X ∩ P) (X ∩ Q) :=
    Finset.disjoint_left.mpr (fun _ i j => Finset.disjoint_left.mp h (mem_inter.mp i).2 (mem_inter.mp j).2)
  have full : (X ∩ A) ∪ (X ∩ S) ∪ (X ∩ B) = X := by
    ext u
    simp only [mem_union,mem_inter]
    rcases l.cover u with hu | hu | hu <;> tauto
  rw [← card_union_of_disjoint (dis _ _ l.left_cut),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨dis _ _ l.apart,dis _ _ l.right_cut.symm⟩),full]
def boundary (A S C T : Finset V) := ((A ∩ T) ∪ (S ∩ T)) ∪ (S ∩ C)
omit [Fintype V] in
theorem boundary_card (l : Graph189CutSides.CutSides G A B S)
    (r : Graph189CutSides.CutSides G C D T) :
    (boundary A S C T).card = (A ∩ T).card + (S ∩ T).card + (S ∩ C).card := by
  have x : Disjoint (A ∩ T) (S ∩ T) := Finset.disjoint_left.mpr (fun _ p q =>
    Finset.disjoint_left.mp l.left_cut (mem_inter.mp p).1 (mem_inter.mp q).1)
  have y : Disjoint (A ∩ T) (S ∩ C) := Finset.disjoint_left.mpr (fun _ p q =>
    Finset.disjoint_left.mp l.left_cut (mem_inter.mp p).1 (mem_inter.mp q).1)
  have z : Disjoint (S ∩ T) (S ∩ C) := Finset.disjoint_left.mpr (fun _ p q =>
    Finset.disjoint_left.mp r.left_cut (mem_inter.mp q).2 (mem_inter.mp p).2)
  rw [boundary,card_union_of_disjoint (disjoint_union_left.mpr ⟨y,z⟩),card_union_of_disjoint x]
theorem corner (l : Graph189CutSides.CutSides G A B S) (r : Graph189CutSides.CutSides G C D T)
    (nonempty : (A ∩ C).Nonempty) :
    ∃ F, Graph189CutSides.CutSides G (A ∩ C) F (boundary A S C T) := by
  classical
  let U := A ∩ C
  let K := boundary A S C T
  let F := univ \ (U ∪ K)
  have bk {v} (hv : v ∈ B) : v ∉ K := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp l.apart (mem_inter.mp h).1 hv
      · exact Finset.disjoint_left.mp l.right_cut hv (mem_inter.mp h).1
    · exact Finset.disjoint_left.mp l.right_cut hv (mem_inter.mp h).1
  obtain ⟨b,hb⟩ := l.right_nonempty
  have bu : b ∉ U := fun h => Finset.disjoint_left.mp l.apart (mem_inter.mp h).1 hb
  have ff : b ∈ F := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim bu (bk hb)⟩
  have uk : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro v huv hkv
    obtain ⟨a,c⟩ := mem_inter.mp huv
    rcases mem_union.mp hkv with h | h
    · rcases mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp r.left_cut c (mem_inter.mp h).2
      · exact Finset.disjoint_left.mp l.left_cut a (mem_inter.mp h).1
    · exact Finset.disjoint_left.mp l.left_cut a (mem_inter.mp h).1
  refine ⟨F,⟨nonempty,⟨b,ff⟩,?_,uk,?_,?_,?_⟩⟩
  · exact Finset.disjoint_left.mpr (fun _ hu hf => (mem_sdiff.mp hf).2 (mem_union_left _ hu))
  · exact Finset.disjoint_left.mpr (fun _ hf hk => (mem_sdiff.mp hf).2 (mem_union_right _ hk))
  · intro v
    by_cases hu : v ∈ U
    · exact Or.inl hu
    by_cases hk : v ∈ K
    · exact Or.inr (Or.inr hk)
    exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hu hk⟩))
  · intro u hu v hv edge
    obtain ⟨ua,uc⟩ := mem_inter.mp hu
    have no := (mem_sdiff.mp hv).2
    rcases l.cover v with va | vb | vs
    · rcases r.cover v with vc | vd | vt
      · exact no (mem_union_left _ (mem_inter.mpr ⟨va,vc⟩))
      · exact r.no_cross u uc v vd edge
      · exact no (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨va,vt⟩))))
    · exact l.no_cross u ua v vb edge
    · rcases r.cover v with vc | vd | vt
      · exact no (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨vs,vc⟩)))
      · exact r.no_cross u uc v vd edge
      · exact no (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨vs,vt⟩))))
end Graph189CutCorner
end

section
open Finset SimpleGraph
namespace Graph189Atom
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S C D T : Finset V}
theorem in_cut (l : Graph189CutSides.CutSides G A B S) (r : Graph189CutSides.CutSides G C D T)
    (same : T.card = S.card)
    (minCut : ∀ {U W K : Finset V}, Graph189CutSides.CutSides G U W K → S.card ≤ K.card)
    (atom : ∀ {U W K : Finset V}, Graph189CutSides.CutSides G U W K →
      K.card = S.card → A.card ≤ U.card)
    (meet : (A ∩ T).Nonempty) : A ⊆ T ∧ 2*A.card ≤ S.card := by
  classical
  have floor {U W L M : Finset V} (left : Graph189CutSides.CutSides G U W S)
      (right : Graph189CutSides.CutSides G L M T) (h : 0 < (U ∩ L).card) :
      S.card ≤ (U ∩ T).card+(S ∩ T).card+(S ∩ L).card := by
    obtain ⟨F,c⟩ := Graph189CutCorner.corner left right (card_pos.mp h)
    simpa only [← Graph189CutCorner.boundary_card left right] using minCut c
  have strict {L M : Finset V} (right : Graph189CutSides.CutSides G L M T)
      (h : 0 < (A ∩ L).card) (hlt : (A ∩ L).card < A.card) :
      S.card < (A ∩ T).card+(S ∩ T).card+(S ∩ L).card := by
    obtain ⟨F,c⟩ := Graph189CutCorner.corner l right (card_pos.mp h)
    have lower := minCut c
    have diff : (Graph189CutCorner.boundary A S L T).card ≠ S.card :=
      fun eq => (not_lt_of_ge (atom c eq)) hlt
    rw [← Graph189CutCorner.boundary_card l right]
    omega
  have aSize := Graph189CutCorner.three_parts r A
  have sSize := Graph189CutCorner.three_parts r S
  have tSize := Graph189CutCorner.three_parts l T
  have cSize := Graph189CutCorner.three_parts l C
  have dSize := Graph189CutCorner.three_parts l D
  simp only [inter_comm T A,inter_comm T S,inter_comm T B] at tSize
  simp only [inter_comm C A,inter_comm C S,inter_comm C B] at cSize
  simp only [inter_comm D A,inter_comm D S,inter_comm D B] at dSize
  have met := card_pos.mpr meet
  obtain ⟨lac,lad,half⟩ := Graph189AtomCounts.atom_count aSize.symm sSize.symm
    (tSize.trans same).symm (cSize ▸ atom r same) (dSize ▸ atom r.swap same)
    (fun h => strict r h (by omega)) (fun h => strict r.swap h (by omega))
    (floor l.swap r) (floor l.swap r.swap)
  refine ⟨?_,half⟩
  intro x hx
  rcases r.cover x with c | d | t
  · have h := card_pos.mpr (show (A ∩ C).Nonempty from ⟨x,mem_inter.mpr ⟨hx,c⟩⟩)
    omega
  · have h := card_pos.mpr (show (A ∩ D).Nonempty from ⟨x,mem_inter.mpr ⟨hx,d⟩⟩)
    omega
  · exact t
end Graph189Atom
end

section
open Finset SimpleGraph
namespace Graph189Removable
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_in_side {A B S : Finset V} (l : Graph189CutSides.CutSides G A B S)
    {v : V} (hv : v ∈ A) : G.degree v + 1 ≤ A.card + S.card := by
  classical
  have incl : G.neighborFinset v ⊆ A.erase v ∪ S := by
    intro y hy
    have edge := (G.mem_neighborFinset _ _).mp hy
    rcases l.cover y with h | h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,h⟩)
    · exact (l.no_cross v hv y h edge).elim
    · exact mem_union_right _ h
  have h := (card_le_card incl).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at h
  have e := card_erase_of_mem hv
  have pos := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
  omega
theorem exists_outside_every_min_cut {s : ℕ}
    (hasCut : ∃ A B S : Finset V, S.card = s ∧ Graph189CutSides.CutSides G A B S)
    (minCut : ∀ {U W K : Finset V}, Graph189CutSides.CutSides G U W K → s ≤ K.card)
    (degree : 3*s < 2*(G.minDegree+1)) :
    ∃ v : V, ∀ {C D T : Finset V}, Graph189CutSides.CutSides G C D T → T.card = s → v ∉ T := by
  classical
  let family : Finset (Finset V) := univ.filter fun X =>
    ∃ B S : Finset V, S.card = s ∧ Graph189CutSides.CutSides G X B S
  obtain ⟨A0,B0,S0,hs0,l0⟩ := hasCut
  have h0 : A0 ∈ family := mem_filter.mpr ⟨mem_univ _,B0,S0,hs0,l0⟩
  obtain ⟨A,hA,hmin⟩ := family.exists_min_image Finset.card ⟨A0,h0⟩
  obtain ⟨B,S,hs,l⟩ := (mem_filter.mp hA).2
  obtain ⟨v,hv⟩ := l.left_nonempty
  have d := degree_in_side l hv
  have mv := G.minDegree_le_degree v
  refine ⟨v,?_⟩
  intro C D T r ht vin
  have meet : (A ∩ T).Nonempty := ⟨v,mem_inter.mpr ⟨hv,vin⟩⟩
  have atom {U W K : Finset V} (q : Graph189CutSides.CutSides G U W K)
      (eq : K.card = S.card) : A.card ≤ U.card :=
    hmin U (mem_filter.mpr ⟨mem_univ _,W,K,eq.trans hs,q⟩)
  have bound {U W K : Finset V} (q : Graph189CutSides.CutSides G U W K) : S.card ≤ K.card :=
    hs ▸ minCut q
  have half := (Graph189Atom.in_cut l r (ht.trans hs.symm) bound atom meet).2
  omega
end Graph189Removable
end

section
namespace Graph189UniversalCycle
open SimpleGraph
variable {V : Type*} {G K : SimpleGraph V}
def completeAt (G : SimpleGraph V) (z : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = z ∨ b = z) ∧ a ≠ b
  symm := by
    constructor
    rintro a b (h|⟨hz,hn⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hz.symm,hn.symm⟩
  loopless := by
    constructor
    intro a h
    rcases h with h|⟨_,h⟩
    · exact G.loopless.irrefl a h
    · exact h rfl
theorem transfer_walk {z a b : V}
    (away : ∀ a b, a ≠ z → b ≠ z → G.Adj a b → K.Adj a b)
    (p : G.Walk a b) (avoid : z ∉ p.support) :
    ∃ q : K.Walk a b, q.support = p.support ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons a b c hab p ih =>
    have rest : z ∉ p.support := fun h => avoid (by simp [h])
    obtain ⟨q,hq,hl⟩ := ih rest
    have ax : a ≠ z := by rintro rfl; exact avoid (by simp)
    have bx : b ≠ z := by rintro rfl; exact rest p.start_mem_support
    exact ⟨q.cons (away a b ax bx hab), by simp [hq], by simp [hl]⟩
theorem close_path {z a b : V} (hz : ∀ v, v ≠ z → K.Adj z v)
    (p : K.Walk a b) (hp : p.IsPath) (avoid : z ∉ p.support) (pos : 0 < p.length) :
    ∃ c : K.Walk z z, c.IsCycle ∧ c.length = p.length + 2 := by
  have ha := hz a (fun h => avoid (h ▸ p.start_mem_support))
  have hb := hz b (fun h => avoid (h ▸ p.end_mem_support))
  refine ⟨.cons ha (p.concat hb.symm),?_,by simp [Nat.add_assoc]⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simp only [Walk.length_cons,Walk.length_concat]; omega⟩
  rw [Walk.tail_cons]
  exact (Walk.isPath_copy _ _ _).mpr (hp.concat avoid hb.symm)
theorem open_cycle {z : V} (c : K.Walk z z) (hc : c.IsCycle) :
    ∃ a b, ∃ p : K.Walk a b, p.IsPath ∧ z ∉ p.support ∧
      p.length + 2 = c.length ∧ ∀ v, v ∈ p.support ↔ v ≠ z ∧ v ∈ c.support := by
  cases c with
  | nil => exact (hc.not_nil Walk.Nil.nil).elim
  | @cons _ a _ hza r =>
    have path := ((Walk.cons_isCycle_iff r hza).mp hc).1
    have rn := Walk.not_nil_of_isCycle_cons hc
    have split : r.support = r.dropLast.support ++ [z] := by
      rw [r.support_dropLast rn]
      have ne := r.support_ne_nil
      conv_lhs => rw [←List.dropLast_append_getLast ne]
      congr 1
      simp
    have nd := path.support_nodup
    rw [split,List.nodup_append] at nd
    have avoid : z ∉ r.dropLast.support := fun hz => nd.2.2 z hz z (by simp) rfl
    refine ⟨a,r.penultimate,r.dropLast,Walk.IsPath.mk' nd.1,avoid,?_,?_⟩
    · have := r.length_dropLast_add_one rn
      simp only [Walk.length_cons]
      omega
    · intro v
      rw [Walk.support_cons,split]
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
      constructor
      · intro hv
        exact ⟨fun h => avoid (h ▸ hv),Or.inr (Or.inl hv)⟩
      · rintro ⟨hne,h|h|h⟩
        · exact (hne h).elim
        · exact h
        · exact (hne h).elim
theorem longest_cycle_transfer (z : V) (hz : ∀ v, v ≠ z → K.Adj z v)
    (same : ∀ a b, a ≠ z → b ≠ z → (K.Adj a b ↔ G.Adj a b))
    {v : V} (c : K.Walk v v) (hc : c.IsCycle)
    (maximal : ∀ v (r : K.Walk v v), r.IsCycle → r.length ≤ c.length) :
    z ∈ c.support ∧ ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ z ∉ p.support ∧
      p.length + 2 = c.length ∧ (∀ v, v ∈ p.support ↔ v ≠ z ∧ v ∈ c.support) ∧
      ∀ a' b' (q : G.Walk a' b'), q.IsPath → z ∉ q.support → q.length ≤ p.length := by
  classical
  have belongs : z ∈ c.support := by
    by_contra h
    have path : c.dropLast.IsPath := by
      apply Walk.IsPath.mk'
      rw [c.support_dropLast hc.not_nil]
      exact c.tail_support_perm_dropLast_support.nodup_iff.mp hc.support_nodup
    have av : z ∉ c.dropLast.support := by
      rw [c.support_dropLast hc.not_nil]
      exact fun hz' => h (List.mem_of_mem_dropLast hz')
    have len := c.length_dropLast_add_one hc.not_nil
    have sz := hc.three_le_length
    obtain ⟨r,hr,l⟩ := close_path hz c.dropLast path av (by omega)
    have := maximal z r hr
    omega
  refine ⟨belongs,?_⟩
  obtain ⟨a,b,q,hq,avoid,sz,vertices⟩ := open_cycle (c.rotate z belongs) (hc.rotate belongs)
  obtain ⟨p,hp,pl⟩ := transfer_walk (fun a b ha hb => (same a b ha hb).mp) q avoid
  rw [Walk.length_rotate] at sz
  refine ⟨a,b,p,Walk.IsPath.mk' (by rw [hp]; exact hq.support_nodup),(by rw [hp]; exact avoid),by omega,?_,?_⟩
  · intro y
    rw [hp,vertices,Walk.mem_support_rotate_iff]
  · intro x y t ht av
    by_cases zero : t.length = 0
    · omega
    obtain ⟨r,rs,rl⟩ := transfer_walk (fun a b ha hb => (same a b ha hb).mpr) t av
    have hr : r.IsPath := Walk.IsPath.mk' (by rw [rs]; exact ht.support_nodup)
    obtain ⟨cycle,hcy,le⟩ := close_path hz r hr (by rw [rs]; exact av) (by omega)
    have := maximal z cycle hcy
    omega
theorem completeAt_longest (G : SimpleGraph V) (z : V) {v : V}
    (c : (completeAt G z).Walk v v) (hc : c.IsCycle)
    (maximal : ∀ v (r : (completeAt G z).Walk v v), r.IsCycle → r.length ≤ c.length) :
    z ∈ c.support ∧ ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ z ∉ p.support ∧
      p.length + 2 = c.length ∧ (∀ v, v ∈ p.support ↔ v ≠ z ∧ v ∈ c.support) ∧
      ∀ a' b' (q : G.Walk a' b'), q.IsPath → z ∉ q.support → q.length ≤ p.length := by
  apply longest_cycle_transfer z _ _ c hc maximal
  · exact fun v h => Or.inr ⟨Or.inl rfl,h.symm⟩
  · intro a b ha hb
    change (G.Adj a b ∨ (a = z ∨ b = z) ∧ a ≠ b) ↔ G.Adj a b
    simp [ha,hb]
theorem longest_in_deletion (G : SimpleGraph V) (z : V) {v : V}
    (c : (completeAt G z).Walk v v) (hc : c.IsCycle)
    (maximal : ∀ v (r : (completeAt G z).Walk v v), r.IsCycle → r.length ≤ c.length) :
    ∃ a b, ∃ p : (G.induce {u | u ≠ z}).Walk a b, p.IsPath ∧ p.length+2 = c.length ∧
      (∀ u, u ∈ p.support ↔ u.val ∈ c.support) ∧
      ∀ a' b' (q : (G.induce {u | u ≠ z}).Walk a' b'), q.IsPath → q.length ≤ p.length := by
  classical
  obtain ⟨_,a,b,p,hp,avoid,sz,verts,longest⟩ := completeAt_longest G z c hc maximal
  let S : Set V := {u | u ≠ z}
  have sub : ∀ u ∈ p.support, u ∈ S := by
    intro u hu eq
    exact avoid (eq ▸ hu)
  let q := p.induce S sub
  let f := (Embedding.induce (G:=G) S).toHom
  have mapQ : q.map f = p := Walk.map_induce p sub
  have qp : q.IsPath := (Walk.isPath_map_iff_of_injective
    (f:=f) Subtype.val_injective).mp (by rw [mapQ]; exact hp)
  have ql : q.length = p.length := by
    calc
      q.length = (q.map f).length := (Walk.length_map _ _).symm
      _ = p.length := congrArg (fun walk : G.Walk a b => walk.length) mapQ
  refine ⟨_,_,q,qp,by omega,?_,?_⟩
  · intro u
    have supp : List.map Subtype.val q.support = p.support := by
      calc
        List.map Subtype.val q.support = (q.map f).support := (Walk.support_map f q).symm
        _ = p.support := congrArg (fun walk : G.Walk a b => walk.support) mapQ
    constructor
    · intro hu
      have hh : u.val ∈ p.support := by
        rw [←supp]
        exact List.mem_map.mpr ⟨u,hu,rfl⟩
      exact ((verts u.val).mp hh).2
    · intro hu
      have hh := (verts u.val).mpr ⟨u.property,hu⟩
      rw [←supp] at hh
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hh
      have et : t = u := Subtype.ext eq
      exact et ▸ ht
  · intro a' b' r path
    have avoid' : z ∉ (r.map f).support := by
      rw [Walk.support_map]
      intro hz
      obtain ⟨t,_,eq⟩ := List.mem_map.mp hz
      exact t.property eq
    have pr : (r.map f).IsPath := (Walk.isPath_map_iff_of_injective
      (f:=f) Subtype.val_injective).mpr path
    have h := longest _ _ (r.map f) pr avoid'
    simpa only [Walk.length_map,ql] using h
end Graph189UniversalCycle
end

section
open Finset SimpleGraph
namespace Graph189SeparatorCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem first_step_cover (hc : G.Connected) (x : V) (B S R : Finset V)
    (hroot : x ∉ B) (outside : ∀ u ∈ R, u ∉ B)
    (edge : ∀ u ∈ R, G.Adj x u)
    (through : ∀ b ∈ B, ∃ a ∈ S, G.dist x b = G.dist x a + G.dist a b)
    (steps : ∀ a ∈ S, ∃ u ∈ R, G.dist x a = G.dist u a + 1)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    B.card ≤ (R.card+1)*k := by
  classical
  let E (v : V) := (univ.filter (fun w => Even (G.dist v w))).erase v
  have ecap (v : V) : (E v).card ≤ k := by
    have hv : v ∈ univ.filter (fun w => Even (G.dist v w)) := by simp
    have hsize := Finset.card_erase_of_mem hv
    change ((univ.filter (fun w => Even (G.dist v w))).erase v).card ≤ k
    have h := cap v
    change (univ.filter (fun w => Even (G.dist v w))).card ≤ k+1 at h
    omega
  have member {v b : V} (h : b ≠ v) (p : Even (G.dist v b)) : b ∈ E v :=
    Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  have covered : B ⊆ E x ∪ R.biUnion E := by
    intro b hb
    by_cases p : Even (G.dist x b)
    · exact mem_union_left _ (member (fun eq => hroot (eq ▸ hb)) p)
    obtain ⟨a,ha,route⟩ := through b hb
    obtain ⟨u,hu,shorter⟩ := steps a ha
    have hi := hc.dist_triangle (u:=u) (v:=a) (w:=b)
    have lo := hc.dist_triangle (u:=x) (v:=u) (w:=b)
    rw [dist_eq_one_iff_adj.mpr (edge u hu)] at lo
    have e : Even (G.dist u b) := by rw [Nat.even_iff] at p ⊢; omega
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,member (fun eq => outside u hu (eq ▸ hb)) e⟩)
  calc B.card ≤ (E x ∪ R.biUnion E).card := card_le_card covered
       _ ≤ (E x).card + (R.biUnion E).card := card_union_le _ _
       _ ≤ k + ∑ u ∈ R, (E u).card := Nat.add_le_add (ecap x) Finset.card_biUnion_le
       _ ≤ k + ∑ _u ∈ R, k := Nat.add_le_add_left (Finset.sum_le_sum (fun u _ => ecap u)) k
       _ = (R.card + 1)*k := by
         simp [Nat.add_mul, Nat.add_comm]
theorem of_walk_separator (hc : G.Connected) (x : V) (B S R : Finset V)
    (hroot : x ∉ B) (outside : ∀ u ∈ R, u ∉ B) (edge : ∀ u ∈ R, G.Adj x u)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    (steps : ∀ a ∈ S, ∃ u ∈ R, G.dist x a = G.dist u a + 1)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) : B.card ≤ (R.card+1)*k := by
  classical
  apply first_step_cover hc x B S R hroot outside edge _ steps k cap
  intro b hb
  obtain ⟨p,hp⟩ := (hc x b).exists_walk_length_eq_dist
  obtain ⟨a,ha,hmem⟩ := cut b hb p
  refine ⟨a,ha,?_⟩
  have split : (p.takeUntil a hmem).append (p.dropUntil a hmem) = p := Walk.take_spec p hmem
  have lengths := congrArg SimpleGraph.Walk.length split
  rw [SimpleGraph.Walk.length_append] at lengths
  have hleft := G.dist_le (p.takeUntil a hmem)
  have hright := G.dist_le (p.dropUntil a hmem)
  have triangle := hc.dist_triangle (u:=x) (v:=a) (w:=b)
  omega
end Graph189SeparatorCover
end

section
open SimpleGraph Finset
namespace Graph189CrossPort
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem pair_bound (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (through : ∀ x ∈ A, ∀ y ∈ B, ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    A.card * B.card ≤ A.card * k + ∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
       (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card) := by
  classical
  let EvenRow (x : V) := B.filter (fun y => Even (G.dist x y))
  let Cross (i : V) :=
    (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2)) ∪
    (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1))
  have even_count (x : V) (hx : x ∈ A) : (EvenRow x).card ≤ k := by
    let E := Finset.univ.filter (fun y => Even (G.dist x y))
    have inE : x ∈ E := by simp [E]
    have hcap := cap x
    change E.card ≤ k+1 at hcap
    have sub : EvenRow x ⊆ E.erase x := by
      intro y hy
      obtain ⟨hyB, h⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rintro rfl
      exact Finset.disjoint_left.mp separate hx hyB
    have hle := card_le_card sub
    rw [card_erase_of_mem inE] at hle
    omega
  have covered : A ×ˢ B ⊆ (A.biUnion (fun x => {x} ×ˢ EvenRow x)) ∪ S.biUnion Cross := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    by_cases parity : Even (G.dist x y)
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hy,parity⟩⟩⟩
    · obtain ⟨i,hi,route⟩ := through x hx y hy
      have left : G.dist x i ≠ 0 := fun eq => Finset.disjoint_left.mp source hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hi)
      have right : G.dist i y ≠ 0 := fun eq => Finset.disjoint_left.mp target hy ((hc.dist_eq_zero_iff.mp eq) ▸ hi)
      have hd := diam x hx y hy
      rw [Nat.even_iff] at parity
      have routeChoices : (G.dist x i = 1 ∧ G.dist i y = 2) ∨
          (G.dist x i = 2 ∧ G.dist i y = 1) := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rcases routeChoices with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
  rw [← card_product]
  apply le_trans (card_le_card covered)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans card_biUnion_le
    calc (∑ x ∈ A, (({x} : Finset V) ×ˢ EvenRow x).card)
        ≤ ∑ _ ∈ A, k := by
          apply Finset.sum_le_sum
          intro x hx
          simpa using even_count x hx
      _ = A.card * k := by simp
  · apply le_trans card_biUnion_le
    apply Finset.sum_le_sum
    intro i hi
    simpa only [Cross, card_product] using
      (card_union_le
        (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2))
        (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1)))
end Graph189CrossPort
end

section
open SimpleGraph Finset
namespace Graph189CrossPort
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem cut_product (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (cut : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, ∃ i ∈ S, i ∈ p.support)
    (wa : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ A ∧ ∀ v ∈ A, ¬G.Adj w v)
    (wb : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ B ∧ ∀ v ∈ B, ¬G.Adj w v)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    A.card * B.card ≤ A.card * k + S.card * (k*k) := by
  classical
  let E (w : V) := (univ.filter (fun v => Even (G.dist w v))).erase w
  have quota (w : V) : (E w).card ≤ k := by
    have mem : w ∈ univ.filter (fun v => Even (G.dist w v)) := by simp
    have h := cap w
    change (univ.filter (fun v => Even (G.dist w v))).card ≤ k+1 at h
    unfold E
    rw [card_erase_of_mem mem]
    omega
  have pairQuota (i : V) (T : Finset V)
      (witness : ∃ w, G.Adj w i ∧ w ∉ T ∧ ∀ v ∈ T, ¬G.Adj w v) :
      (T.filter (fun v => G.dist i v = 1)).card ≤ k := by
    obtain ⟨w,hwi,hw,hn⟩ := witness
    apply (card_le_card (t := E w) ?_).trans (quota w)
    intro v hv
    obtain ⟨hm,hiv⟩ := mem_filter.mp hv
    have bound := hc.dist_triangle (u:=w) (v:=i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hwi, hiv] at bound
    have distinct : v ≠ w := fun e => hw (e ▸ hm)
    have nz : G.dist w v ≠ 0 := fun e => distinct (hc.dist_eq_zero_iff.mp e).symm
    have noedge : G.dist w v ≠ 1 := fun e => hn v hm (dist_eq_one_iff_adj.mp e)
    have hd : G.dist w v = 2 := by omega
    exact mem_erase.mpr ⟨distinct, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
  have through (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y := by
    obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
    obtain ⟨i,hi,hm⟩ := cut x hx y hy p
    refine ⟨i,hi,?_⟩
    have eq := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
    rw [Walk.length_append] at eq
    have h₁ := G.dist_le (p.takeUntil i hm)
    have h₂ := G.dist_le (p.dropUntil i hm)
    have h₃ := hc.dist_triangle (u:=x) (v:=i) (w:=y)
    omega
  apply (pair_bound hc A B S separate source target diam through k cap).trans
  apply Nat.add_le_add_left
  calc _ ≤ ∑ _ ∈ S, k*k := by
          apply Finset.sum_le_sum
          intro i hi
          let U := A.filter (fun x => G.dist x i = 2)
          let W := B.filter (fun y => G.dist i y = 2)
          have dis : Disjoint U W :=
            separate.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have both : U.card+W.card ≤ k := by
            rw [← card_union_of_disjoint dis]
            apply (card_le_card (t := E i) ?_).trans (quota i)
            intro z hz
            rcases mem_union.mp hz with a | b
            · obtain ⟨hzA,h⟩ := mem_filter.mp a
              have hd : G.dist i z = 2 := dist_comm.trans h
              have hne : z ≠ i := fun e => disjoint_left.mp source (e ▸ hzA) hi
              exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
            · obtain ⟨hzB,h⟩ := mem_filter.mp b
              have hne : z ≠ i := fun e => disjoint_left.mp target (e ▸ hzB) hi
              exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [h]⟩⟩
          have a₁ : (A.filter (fun x => G.dist x i = 1)).card ≤ k := by
            simpa only [dist_comm (u:=i)] using pairQuota i A (wa i hi)
          have b₁ := pairQuota i B (wb i hi)
          calc _ ≤ k * W.card + U.card * k :=
                  Nat.add_le_add (Nat.mul_le_mul_right _ a₁) (Nat.mul_le_mul_left _ b₁)
               _ = (U.card + W.card)*k := by rw [Nat.add_mul, Nat.mul_comm k W.card, Nat.add_comm]
               _ ≤ k*k := Nat.mul_le_mul_right k both
       _ = _ := by simp
end Graph189CrossPort
end

section
open Finset SimpleGraph
namespace Graph189HighPredecessor
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem common_lower {a b z : V} (hab : a ≠ b) (hna : ¬ G.Adj a b)
    (hza : G.Adj z a) (hzb : G.Adj z b) {k : ℕ}
    (cap : G.distEven z ≤ k+1) :
    G.degree a + G.degree b + 1 ≤ G.degree z + k +
      (G.neighborFinset a ∩ G.neighborFinset b).card := by
  classical
  let U := G.neighborFinset a ∪ G.neighborFinset b
  let E := univ.filter (fun v => Even (G.dist z v))
  have inside {v u : V} (hzu : G.Adj z u) (huv : G.Adj u v) :
      v ∈ G.neighborFinset z ∪ E := by
    by_cases hzv : G.Adj z v
    · exact mem_union_left _ ((G.mem_neighborFinset z v).mpr hzv)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases he : z = v
    · subst v; simp
    let path : G.Walk z v := .cons hzu (.cons huv .nil)
    have hlo := path.reachable.one_lt_dist_of_ne_of_not_adj he hzv
    have hhi : G.dist z v ≤ 2 := G.dist_le path
    have : G.dist z v = 2 := by omega
    simp [this]
  have cover : insert a (insert b U) ⊆ G.neighborFinset z ∪ E := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hza)
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hzb)
    rcases mem_union.mp hv with hv | hv
    · exact inside hza ((G.mem_neighborFinset _ _).mp hv)
    · exact inside hzb ((G.mem_neighborFinset _ _).mp hv)
  have ha : a ∉ U := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp hv)
    · exact hna ((G.mem_neighborFinset _ _).mp hv).symm
  have hb : b ∉ U := by simp [U, hna]
  have ha' : a ∉ insert b U := by simp [hab,ha]
  have hsize := (card_le_card cover).trans (card_union_le (G.neighborFinset z) E)
  rw [card_insert_of_notMem ha',card_insert_of_notMem hb,G.card_neighborFinset_eq_degree] at hsize
  have he : E.card ≤ k+1 := cap
  have hu := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hu
  change U.card + _ = _ at hu
  omega
theorem another_common {a b z : V} (hab : a ≠ b) (hna : ¬ G.Adj a b)
    (hza : G.Adj z a) (hzb : G.Adj z b) {k : ℕ}
    (cap : G.distEven z ≤ k+1) (ha : k ≤ G.degree a) (hb : k ≤ G.degree b)
    (hz : G.degree z < k) :
    ∃ w ≠ z, G.Adj a w ∧ G.Adj b w := by
  classical
  have count := common_lower hab hna hza hzb cap
  by_contra! bad
  have only : G.neighborFinset a ∩ G.neighborFinset b ⊆ {z} := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_inter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    exact bad w ne ((G.mem_neighborFinset _ _).mp wa) ((G.mem_neighborFinset _ _).mp wb)
  have hle := card_le_card only
  rw [card_singleton] at hle
  omega
end Graph189HighPredecessor
end

section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
lemma order_bound [Nonempty V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : EvenBound G) :
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) := by
  classical
  obtain ⟨r,hr⟩ := G.exists_minimal_degree_vertex
  let B := insert r (G.neighborFinset r)
  let E (x : V) := Finset.univ.filter (fun y => Even (G.dist x y))
  have hcover : Finset.univ ⊆ B.biUnion E := by
    intro x _
    apply Finset.mem_biUnion.mpr
    by_cases h : Even (G.dist r x)
    · exact ⟨r, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist r x
      rw [Nat.even_iff] at h
      have hl : 1 ≤ p.length := by omega
      have ha := geodesic hc p hp 0 1 (by decide) hl
      rw [p.getVert_zero] at ha
      have hx := geodesic hc p hp 1 p.length hl (le_refl _)
      rw [p.getVert_length] at hx
      refine ⟨p.getVert 1, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
        (dist_eq_one_iff_adj.mp ha)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Nat.even_iff]
      omega
  have hsize : B.card = G.minDegree + 1 := by
    simp only [B, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      card_neighborFinset_eq_degree, hr]
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (B.biUnion E).card := Finset.card_le_card hcover
    _ ≤ B.card * (G.secondSmallestDegree + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      by simpa only [E,distEven,Nat.add_comm 1] using hb x
    _ = _ := by rw [hsize]
def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
lemma sum_evenIndicator [DecidableRel G.Adj] (hb : EvenBoundRight G) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : EvenBoundRight G)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : EvenBoundRight G)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : EvenBoundRight G)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : EvenBoundRight G) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : EvenBoundRight G) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : EvenBoundRight G) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : EvenBound G) : G.diam ≤ 5 := by
  have hb' : EvenBoundRight G := by
    simpa only [EvenBoundRight, EvenBound, Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end

section
namespace Graph189CutSides
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
theorem exists_cutSides_of_disconnected (S : Finset V) (survives : ∃ u, u ∉ S)
    (disc : ¬(G.induce {u : V | u ∉ S}).Connected) :
    ∃ A B, CutSides G A B S := by
  classical
  let T : Set V := {u : V | u ∉ S}
  let H := G.induce T
  obtain ⟨x,hx⟩ := survives
  let a : T := ⟨x,hx⟩
  have disconnected : ¬ H.Connected := disc
  obtain ⟨b,hb⟩ : ∃ b : T, ¬H.Reachable a b := by
    by_contra! hh
    exact disconnected ((H.connected_iff_exists_forall_reachable).mpr ⟨a,hh⟩)
  let P (v : V) := ∃ hv : v ∈ T, H.Reachable a ⟨v,hv⟩
  let A := univ.filter P
  let B := univ.filter (fun v => v ∈ T ∧ ¬P v)
  refine ⟨A,B,?_⟩
  refine ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx,Reachable.refl a⟩⟩,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨b.val,mem_filter.mpr ⟨mem_univ _,b.property,fun ⟨_,h⟩ => hb h⟩⟩
  · exact disjoint_left.mpr fun _ ha h => (mem_filter.mp h).2.2 (mem_filter.mp ha).2
  ·
    apply Finset.disjoint_left.mpr
    intro v hv hs
    exact ((mem_filter.mp hv).2.choose : v ∈ T) hs
  · exact disjoint_left.mpr fun _ hv hs => (mem_filter.mp hv).2.1 hs
  · intro v
    by_cases hs : v ∈ S
    · exact Or.inr (Or.inr hs)
    by_cases hp : P v
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,hs,hp⟩))
  · intro u hu v hv edge
    obtain ⟨hut,reach⟩ := (mem_filter.mp hu).2
    obtain ⟨hvt,notP⟩ := (mem_filter.mp hv).2
    have e : H.Adj ⟨u,hut⟩ ⟨v,hvt⟩ := edge
    exact notP ⟨hvt,reach.trans e.reachable⟩
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
variable [Nontrivial V] [DecidableRel G.Adj]
theorem high_product (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card *
      (B.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card ≤
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * G.secondSmallestDegree +
      S.card * (G.secondSmallestDegree * G.secondSmallestDegree) := by
  classical
  let H (v : V) := G.secondSmallestDegree ≤ G.degree v
  let X := A.filter H
  let Y := B.filter H
  have left : X ⊆ A := filter_subset _ _
  have right : Y ⊆ B := filter_subset _ _
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using cap v
  apply Graph189CrossPort.cut_product hc X Y S (sides.apart.mono left right)
    (sides.left_cut.mono_left left) (sides.right_cut.mono_left right) _ _ _ _ _ cap'
  · intro x hx y hy
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
      (diameter_le_five hc cap)
    have notfive : G.dist x y ≠ 5 := by
      intro d
      rcases five_endpoints hc cap' x y d with h | h
      · exact (not_lt_of_ge (mem_filter.mp hx).2) h
      · exact (not_lt_of_ge (mem_filter.mp hy).2) h
    omega
  · exact fun _ hx _ hy p => sides.meets (left hx) (right hy) p
  · intro i hi
    obtain ⟨b,hb,e⟩ := (sides.contacts_of_minimum smaller hi).2
    exact ⟨b,e,fun h => disjoint_left.mp sides.apart (left h) hb,
      fun x hx ex => sides.no_cross x (left hx) b hb ex.symm⟩
  · intro i hi
    obtain ⟨a,ha,e⟩ := (sides.contacts_of_minimum smaller hi).1
    exact ⟨a,e,fun h => disjoint_left.mp sides.apart ha (right h),
      fun y hy => sides.no_cross a ha y (right hy)⟩
theorem anchor_degree
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G) {z : V} (hz : z ∈ S) :
    G.secondSmallestDegree + 1 ≤ G.degree z + S.card := by
  classical
  have spos : 0 < S.card := card_pos.mpr ⟨z,hz⟩
  by_cases high : G.secondSmallestDegree ≤ G.degree z
  · omega
  obtain ⟨⟨a,ha,az⟩,⟨b,hb,bz⟩⟩ := sides.contacts_of_minimum smaller hz
  have ah := (degree_pair (G := G) a z az.ne).resolve_right high
  have bh := (degree_pair (G := G) b z bz.ne).resolve_right high
  have neq : a ≠ b := fun e => disjoint_left.mp sides.apart (e ▸ ha) hb
  have cap' : G.distEven z ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using cap z
  have width := Graph189HighPredecessor.common_lower neq (sides.no_cross _ ha _ hb) az.symm bz.symm cap'
  have overlap : G.neighborFinset a ∩ G.neighborFinset b ⊆ S := by
    intro v hv
    obtain ⟨av,bv⟩ := mem_inter.mp hv
    rcases sides.cover v with h | h | hs
    · exact (sides.no_cross v h b hb ((G.mem_neighborFinset _ _).mp bv).symm).elim
    · exact (sides.no_cross a ha v h ((G.mem_neighborFinset _ _).mp av)).elim
    · exact hs
  have bound := card_le_card overlap
  omega
end CutSides
end Graph189CutSides
end

section
namespace Graph189WedgeOrder
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
theorem wedge_order_with_overlap (hc : G.Connected) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (_hyz : ¬G.Adj y z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    let N := G.neighborFinset x
    let C := G.neighborFinset y ∩ G.neighborFinset z
    let E (v : V) := univ.filter (fun w => Even (G.dist v w))
    Fintype.card V + (k+1)*((N ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card) +
      (C.card-((C∩N).card+1)) + ((E y∪E z)∩E x).card ≤
        3*k+2+k*(G.degree x+G.distEven x)+G.degree y+G.degree z := by
  classical
  let E (v : V) := Finset.univ.filter (fun w => Even (G.dist v w))
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let Z := G.neighborFinset z
  let S := Y ∪ Z
  let U := X ∪ S
  let Q := X \ S
  let C := Y ∩ Z
  let I := C ∩ X
  let A := E x \ S
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ 3 ≤ G.dist y w ∧ 3 ≤ G.dist z w ∧ ¬Even (G.dist x w))
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have memN (v w : V) : w ∈ G.neighborFinset v ↔ G.Adj v w := G.mem_neighborFinset v w
  have near_even (a v w : V) (ha : G.Adj a v) (hw : G.Adj v w) (hn : ¬G.Adj a w) : w ∈ E a := by
    have h := hc.dist_triangle (u:=a) (v:=v) (w:=w)
    rw [dist_eq_one_iff_adj.mpr ha, dist_eq_one_iff_adj.mpr hw] at h
    have hne : G.dist a w ≠ 1 := fun hh => hn (dist_eq_one_iff_adj.mp hh)
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have scset : S \ X ⊆ E x := by
    intro v hv
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
    have hna : ¬G.Adj x v := fun hh => hn ((memN _ _).mpr hh)
    rcases mem_union.mp hs with hy|hz
    · exact near_even x y v hxy ((memN _ _).mp hy) hna
    · exact near_even x z v hxz ((memN _ _).mp hz) hna
  have ac : A.card + U.card ≤ G.distEven x + G.degree x := by
    have dj : Disjoint A (S \ X) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    have sub : A ∪ (S \ X) ⊆ E x := by
      intro v hv
      exact (mem_union.mp hv).elim (fun ha => (mem_sdiff.mp ha).1) (fun hb => scset hb)
    have h := card_le_card sub
    rw [card_union_of_disjoint dj] at h
    have hc1 := Finset.card_sdiff_add_card_inter S X
    have hc2 := Finset.card_union_add_card_inter X S
    rw [Finset.inter_comm S X] at hc1
    have hd : X.card = G.degree x := G.card_neighborFinset_eq_degree x
    change _ ≤ G.distEven x at h
    change _ + (X ∪ S).card ≤ _
    omega
  have qc : Q.card + G.degree y + G.degree z = U.card + C.card := by
    have h1 := Finset.card_sdiff_add_card_inter X S
    have h2 := Finset.card_union_add_card_inter X S
    have h3 := Finset.card_union_add_card_inter Y Z
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    have hz : Z.card = G.degree z := G.card_neighborFinset_eq_degree z
    change S.card+C.card=Y.card+Z.card at h3
    change (X \ S).card+_+_=(X ∪ S).card+C.card
    omega
  have ics : I.card + 1 ≤ C.card := by
    have notI : x ∉ I := fun h => (G.loopless.irrefl x) ((memN _ _).mp (mem_inter.mp h).2)
    have sub : insert x I ⊆ C := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hh
      · exact mem_inter.mpr ⟨(memN _ _).mpr hxy.symm,(memN _ _).mpr hxz.symm⟩
      · exact (mem_inter.mp hh).1
    have hh := card_le_card sub
    rwa [card_insert_of_notMem notI] at hh
  have qs : Q ⊆ E y ∩ E z := by
    intro w hw
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hw
    exact mem_inter.mpr ⟨near_even y x w hxy.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_left _ ((memN _ _).mpr h))),
      near_even z x w hxz.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_right _ ((memN _ _).mpr h)))⟩
  let row (a : V) := T.filter (fun w => G.Adj a w ∧ G.dist x w = G.dist x a+1)
  have rcap (a : V) : (row a).card ≤ k := by
    by_cases hn : (row a).Nonempty
    · obtain ⟨w,hw⟩ := hn
      obtain ⟨ht,_,he⟩ := mem_filter.mp hw
      have hh := (mem_filter.mp ht).2.1
      obtain ⟨b,hb,hab⟩ := predecessor (G := G) (x := x) (z := a) (j := G.dist x a-1) (by omega)
      have hs : insert b (row a) ⊆ E b := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
        · obtain ⟨_,hav,hvlen⟩ := mem_filter.mp hv
          have hlu := hc.dist_triangle (u := b) (v := a) (w := v)
          rw [dist_eq_one_iff_adj.mpr hab,dist_eq_one_iff_adj.mpr hav] at hlu
          have hlo := hc.dist_triangle (u := x) (v := b) (w := v)
          exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
      have hnb : b ∉ row a := by intro h; have := (mem_filter.mp h).2.2; omega
      have hsize := (card_le_card hs).trans (ecap b)
      rw [Finset.card_insert_of_notMem hnb] at hsize
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have tr : T ⊆ A.biUnion row := by
    intro w hw
    obtain ⟨hx,hy,hz,ho⟩ := (mem_filter.mp hw).2
    obtain ⟨a,ha,haw⟩ := predecessor (G := G) (x := x) (z := w) (j := G.dist x w-1) (by omega)
    have he : Even (G.dist x a) := by rw [Nat.even_iff] at ho ⊢; omega
    have naux (v : V) (hf : 3 ≤ G.dist v w) (hh : G.Adj v a) : False := by
      have ht := hc.dist_triangle (u := v) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr hh,dist_eq_one_iff_adj.mpr haw] at ht
      omega
    have hs : a ∉ S := by
      intro h
      rcases mem_union.mp h with yy|zz
      · exact naux y hy ((memN _ _).mp yy)
      · exact naux z hz ((memN _ _).mp zz)
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hs⟩,
      mem_filter.mpr ⟨hw,haw,by omega⟩⟩
  have tc : T.card ≤ k*A.card := calc
    T.card ≤ (A.biUnion row).card := card_le_card tr
    _ ≤ ∑ a ∈ A, (row a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a _ => rcap a
    _ = _ := by simp [Nat.mul_comm]
  have all : univ ⊆ (((E y ∪ E z) ∪ E x) ∪ I) ∪ T := by
    intro v _
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ey⟩))))
    by_cases ez : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ez⟩))))
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ex⟩)))
    have y1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have y2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    have z1 := hc.dist_triangle (u:=x) (v:=z) (w:=v)
    have z2 := hc.dist_triangle (u:=z) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at y1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at y2
    rw [dist_eq_one_iff_adj.mpr hxz] at z1
    rw [dist_eq_one_iff_adj.mpr hxz.symm] at z2
    have ox := ex
    rw [Nat.even_iff] at ox ey ez
    by_cases hl : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,by omega,by omega,ex⟩)
    · have nx (a : V) (h : G.dist a v = 1) := (memN a v).mpr (dist_eq_one_iff_adj.mp h)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨nx y (by omega),nx z (by omega)⟩,nx x (by omega)⟩))
  have count := card_le_card all
  rw [card_univ] at count
  have h1 := Finset.card_union_add_card_inter (E y) (E z)
  have h2 := Finset.card_union_add_card_inter (E y ∪ E z) (E x)
  have h3 := Finset.card_union_le ((E y ∪ E z) ∪ E x) I
  have h4 := Finset.card_union_le (((E y ∪ E z) ∪ E x) ∪ I) T
  have h5 := card_le_card qs
  have ecx := ecap x
  have ecy := ecap y
  have ecz := ecap z
  have hh : Fintype.card V + Q.card + (C.card-(I.card+1)) + ((E y∪E z)∩E x).card ≤ 3*k+2+C.card + k*A.card := by omega
  have hm := Nat.mul_le_mul_left k ac
  rw [Nat.mul_add, Nat.add_comm (G.distEven x) (G.degree x)] at hm
  change Fintype.card V + (k+1)*U.card + (C.card-(I.card+1)) + ((E y∪E z)∩E x).card ≤ _
  rw [Nat.add_mul, Nat.one_mul]
  omega
theorem wedge_order (hc : G.Connected) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (_hyz : ¬G.Adj y z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    Fintype.card V + (k+1) * ((G.neighborFinset x ∪
        (G.neighborFinset y ∪ G.neighborFinset z)).card) ≤
        3*k+2 + k*(G.degree x + G.distEven x) + G.degree y + G.degree z := by
  have bound := wedge_order_with_overlap hc hxy hxz _hyz cap
  dsimp only at bound
  omega
end Graph189WedgeOrder
end

section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem low_cut_product (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G)
    {z : V} (hz : z ∈ S) (low : G.degree z < G.secondSmallestDegree) :
    Fintype.card V = S.card + A.card + B.card ∧
    A.card * B.card ≤ A.card * G.secondSmallestDegree +
      S.card * (G.secondSmallestDegree * G.secondSmallestDegree) := by
  classical
  have high {u : V} (ne : u ≠ z) := (degree_pair (G := G) u z ne).resolve_right (not_le.mpr low)
  have af : A.filter (fun v => G.secondSmallestDegree ≤ G.degree v) = A := filter_eq_self.mpr
    fun _ ha => high (fun e => disjoint_left.mp sides.left_cut (e ▸ ha) hz)
  have bf : B.filter (fun v => G.secondSmallestDegree ≤ G.degree v) = B := filter_eq_self.mpr
    fun _ hb => high (fun e => disjoint_left.mp sides.right_cut (e ▸ hb) hz)
  have all : (S ∪ A) ∪ B = univ := eq_univ_iff_forall.mpr fun v => by
    rcases sides.cover v with h | h | h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_left _ h)
  have d : Disjoint (S ∪ A) B := disjoint_union_left.mpr ⟨sides.right_cut.symm,sides.apart⟩
  have count := congrArg Finset.card all
  rw [card_union_of_disjoint d,card_union_of_disjoint sides.left_cut.symm,card_univ] at count
  exact ⟨count.symm,by simpa only [af,bf] using sides.high_product hc smaller cap⟩
theorem low_cut_deficit (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G)
    {z : V} (hz : z ∈ S) (low : G.degree z < G.secondSmallestDegree) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a z ∧ G.Adj b z ∧ ∃ r : ℕ,
      r = (G.neighborFinset a ∩ G.neighborFinset b).card ∧
      1 ≤ r ∧ r ≤ S.card ∧ G.secondSmallestDegree - G.degree z + 1 ≤ r ∧
      Fintype.card V + G.secondSmallestDegree * (G.secondSmallestDegree - G.degree z) ≤
        2 * G.secondSmallestDegree + (G.secondSmallestDegree+1)*r := by
  classical
  let k := G.secondSmallestDegree
  obtain ⟨⟨a,ha,az⟩,⟨b,hb,bz⟩⟩ := sides.contacts_of_minimum smaller hz
  let R := G.neighborFinset a ∩ G.neighborFinset b
  let U := G.neighborFinset a ∪ G.neighborFinset b
  let W := G.neighborFinset z ∪ U
  have ah : k ≤ G.degree a := (degree_pair (G := G) a z az.ne).resolve_right (not_le.mpr low)
  have bh : k ≤ G.degree b := (degree_pair (G := G) b z bz.ne).resolve_right (not_le.mpr low)
  have neq : a ≠ b := fun e => disjoint_left.mp sides.apart (e ▸ ha) hb
  have ne := sides.no_cross a ha b hb
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm 1] using cap v
  have common := Graph189HighPredecessor.common_lower neq ne az.symm bz.symm (cap' z)
  have rpos : 0 < R.card := card_pos.mpr ⟨z,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr az,(G.mem_neighborFinset _ _).mpr bz⟩⟩
  have rsub : R ⊆ S := by
    intro v hv
    obtain ⟨av,bv⟩ := mem_inter.mp hv
    rcases sides.cover v with h | h | hs
    · exact (sides.no_cross v h b hb ((G.mem_neighborFinset _ _).mp bv).symm).elim
    · exact (sides.no_cross a ha v h ((G.mem_neighborFinset _ _).mp av)).elim
    · exact hs
  change G.degree a + G.degree b + 1 ≤ G.degree z + k + R.card at common
  change G.degree z < k at low
  refine ⟨a,ha,b,hb,az,bz,R.card,rfl,rpos,card_le_card rsub,?_,?_⟩
  · change k - G.degree z + 1 ≤ R.card
    omega
  · have aabs : a ∉ U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact (G.loopless.irrefl a) ((G.mem_neighborFinset _ _).mp h)
      · exact ne ((G.mem_neighborFinset _ _).mp h).symm
    have babs : b ∉ U := by simp [U,G.mem_neighborFinset,ne]
    have anot : a ∉ insert b U := by simp [neq,aabs]
    have included : insert a (insert b U) ⊆ W := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr az.symm)
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr bz.symm)
      · exact mem_union_right _ hv
    have size := card_le_card included
    rw [card_insert_of_notMem anot,card_insert_of_notMem babs] at size
    have ui := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at ui
    change U.card + R.card = G.degree a + G.degree b at ui
    have wad := Nat.mul_le_mul_left (k+1)
      (show G.degree a + G.degree b + 2 ≤ W.card + R.card by omega)
    have ew := Graph189WedgeOrder.wedge_order hc az.symm bz.symm ne cap'
    change Fintype.card V + (k+1)*W.card ≤
      3*k+2 + k*(G.degree z+G.distEven z) + G.degree a + G.degree b at ew
    have eps := Nat.mul_le_mul_left k (cap' z)
    have deg := Nat.mul_le_mul_left k (show 2*k ≤ G.degree a+G.degree b by omega)
    have dif := congrArg (fun t : ℕ => k*t) (show G.degree z+(k-G.degree z)=k by omega)
    change Fintype.card V + k*(k-G.degree z) ≤ 2*k+(k+1)*R.card
    nlinarith only [ew,wad,eps,deg,dif]
end CutSides
end Graph189CutSides
end

section
namespace Graph189UniversalCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [Nontrivial V]
variable {G : SimpleGraph V}
instance instCompleteDecidable [DecidableEq V] [DecidableRel G.Adj] {z : V} :
    DecidableRel (completeAt G z).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a b ∨ (a = z ∨ b = z) ∧ a ≠ b))
omit [Fintype V] [Nontrivial V] in
theorem completion_preconnected {z : V} (S : Finset V) (hz : z ∉ S) :
    ((completeAt G z).induce {u : V | u ∉ S}).Connected := by
  let t : {u : V | u ∉ S} := ⟨z,hz⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨t,fun u => ?_⟩
  by_cases hu : u.val = z
  · have h : u = t := Subtype.ext hu
    rw [h]
  · exact (show ((completeAt G z).induce {u : V | u ∉ S}).Adj t u from
      Or.inr ⟨Or.inl rfl,Ne.symm hu⟩).reachable
omit [Fintype V] [Nontrivial V] in
theorem completion_preserves_connected {z : V} (S : Finset V)
    (hc : (G.induce {u : V | u ∉ S}).Connected) :
    ((completeAt G z).induce {u : V | u ∉ S}).Connected := by
  have inc : G.induce {u : V | u ∉ S} ≤ (completeAt G z).induce {u : V | u ∉ S} :=
    fun _ _ h => Or.inl h
  exact hc.mono inc
theorem connectivity_bounds (K : SimpleGraph V) (z : V) {s : ℕ}
    (hsize : s ≤ Fintype.card V - 1)
    (small : ∀ S : Finset V, S.card < s → (K.induce {u : V | u ∉ S}).Connected) :
    s ≤ K.vertexConnectivity := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card = j ∧
    (¬(K.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V-1)}
  have hn := Fintype.one_lt_card (α := V)
  have eq : K.vertexConnectivity = sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬Fintype.card V ≤ 1)]
  have sz : (univ.erase z).card = Fintype.card V-1 := by
    rw [card_erase_of_mem (mem_univ z),card_univ]
  have ex : M.Nonempty := ⟨_,univ.erase z,sz,Or.inr sz⟩
  rw [eq]
  obtain ⟨T,ht,htc|htc⟩ := Nat.sInf_mem ex
  · by_contra! bad
    exact htc (small T (ht ▸ bad))
  · omega
theorem conn_le_order (K : SimpleGraph V) (z : V) :
    K.vertexConnectivity ≤ Fintype.card V - 1 := by
  classical
  have hn := Fintype.one_lt_card (α:=V)
  unfold vertexConnectivity
  rw [if_neg (by omega : ¬Fintype.card V ≤ 1)]
  have sz : (univ.erase z).card = Fintype.card V-1 := by
    rw [card_erase_of_mem (mem_univ z),card_univ]
  exact Nat.sInf_le ⟨univ.erase z,sz,Or.inr sz⟩
theorem completeAt_connectivity (z : V) :
    G.vertexConnectivity ≤ (completeAt G z).vertexConnectivity := by
  apply connectivity_bounds _ z (conn_le_order G z)
  intro S hS
  exact completion_preserves_connected S (Graph189CutSides.connected_after_smaller_deletion S hS)
theorem completeAt_connectivity_add_one (z : V)
    (room : G.vertexConnectivity < Fintype.card V - 1)
    (no_cut : ∀ S : Finset V, S.card = G.vertexConnectivity → z ∈ S →
       (G.induce {u : V | u ∉ S}).Connected) :
    G.vertexConnectivity + 1 ≤ (completeAt G z).vertexConnectivity := by
  apply connectivity_bounds _ z (by omega)
  intro S hS
  by_cases hz : z ∈ S
  · apply completion_preserves_connected
    rcases lt_or_ge S.card G.vertexConnectivity with h|h
    · exact Graph189CutSides.connected_after_smaller_deletion S h
    · exact no_cut S (by omega) hz
  · exact completion_preconnected S hz
variable [DecidableEq V] [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem degree_le_completeAt (z v : V) : G.degree v ≤ (completeAt G z).degree v := by
  rw [←G.card_neighborFinset_eq_degree,←(completeAt G z).card_neighborFinset_eq_degree]
  apply card_le_card
  intro x hx
  exact ((completeAt G z).mem_neighborFinset _ _).mpr (Or.inl ((G.mem_neighborFinset _ _).mp hx))
omit [Nontrivial V] in
theorem completeAt_degree_self (z : V) : (completeAt G z).degree z = Fintype.card V - 1 := by
  have eq : (completeAt G z).neighborFinset z = univ.erase z := by
    ext a
    simp only [SimpleGraph.mem_neighborFinset,mem_erase,mem_univ,and_true]
    constructor
    · intro h
      exact h.ne.symm
    · intro h
      exact Or.inr ⟨Or.inl rfl,h.symm⟩
  rw [←(completeAt G z).card_neighborFinset_eq_degree,eq,card_erase_of_mem (mem_univ z),card_univ]
theorem minDegree_le_completeAt (z : V) : G.minDegree ≤ (completeAt G z).minDegree := by
  obtain ⟨u,hu⟩ := (completeAt G z).exists_minimal_degree_vertex
  exact (G.minDegree_le_degree u).trans ((degree_le_completeAt z u).trans_eq hu.symm)
theorem secondDegree_le_completeAt_minDegree (z : V) (hz : G.degree z = G.minDegree) :
    G.secondSmallestDegree ≤ (completeAt G z).minDegree := by
  classical
  have high (v : V) (different : v ≠ z) : G.secondSmallestDegree ≤ G.degree v := by
    rcases degree_pair (G:=G) v z different with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree v)
  obtain ⟨w,hw⟩ := (completeAt G z).exists_minimal_degree_vertex
  rw [hw]
  by_cases eq : w = z
  · subst w
    rw [completeAt_degree_self]
    obtain ⟨v,hv⟩ := exists_ne z
    have := high v hv
    have := G.degree_lt_card_verts v
    omega
  · exact (high w eq).trans (degree_le_completeAt z w)
end Graph189UniversalCycle
end

section
open SimpleGraph Finset
namespace Graph189CriticalConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
theorem disconnected {A B S : Finset V} (sides : Graph189CutSides.CutSides G A B S) :
    ¬(G.induce {v : V | v ∉ S}).Connected := by
  classical
  intro conn
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {v | v ∉ S}
  have xs : x ∈ T := fun h => Finset.disjoint_left.mp sides.left_cut hx h
  have ys : y ∈ T := fun h => Finset.disjoint_left.mp sides.right_cut hy h
  obtain ⟨p⟩ := conn (⟨x,xs⟩ : T) (⟨y,ys⟩ : T)
  obtain ⟨u,v,hu,hv,step,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
    (fun z : T => z.val ∈ A) p hx (fun h => Finset.disjoint_left.mp sides.apart h hy)
  rcases sides.cover v.val with ha | hb | hs
  · exact hv ha
  · exact sides.no_cross u.val hu v.val hb step
  · exact v.property hs
theorem free_vertex (room : G.vertexConnectivity < Fintype.card V - 1)
    (degree : 3*G.vertexConnectivity < 2*(G.minDegree+1)) :
    ∃ z : V, ∀ S : Finset V, S.card = G.vertexConnectivity → z ∈ S →
      (G.induce {v : V | v ∉ S}).Connected := by
  classical
  have parts (S : Finset V) (hs : S.card = G.vertexConnectivity)
      (bad : ¬ (G.induce {v : V | v ∉ S}).Connected) :
      ∃ A B, Graph189CutSides.CutSides G A B S := by
    have survives : ∃ u, u ∉ S := by
      by_contra! full
      have eq := Finset.eq_univ_iff_forall.mpr full
      rw [eq,card_univ] at hs
      omega
    exact Graph189CutSides.exists_cutSides_of_disconnected S survives bad
  have minCut {U W K : Finset V} (cut : Graph189CutSides.CutSides G U W K) :
      G.vertexConnectivity ≤ K.card := by
    by_contra! smaller
    exact disconnected cut (Graph189CutSides.connected_after_smaller_deletion K smaller)
  by_cases existsCut : ∃ A B S : Finset V, S.card = G.vertexConnectivity ∧
      Graph189CutSides.CutSides G A B S
  · obtain ⟨z,free⟩ := Graph189Removable.exists_outside_every_min_cut existsCut minCut degree
    refine ⟨z,?_⟩
    intro S hs hz
    by_contra bad
    obtain ⟨A,B,sides⟩ := parts S hs bad
    exact free sides hs hz
  · refine ⟨Classical.arbitrary V,?_⟩
    intro S hs _
    by_contra bad
    obtain ⟨A,B,sides⟩ := parts S hs bad
    exact existsCut ⟨A,B,S,hs,sides⟩
theorem exists_completion (room : G.vertexConnectivity < Fintype.card V - 1)
    (degree : 3*G.vertexConnectivity < 2*(G.minDegree+1)) :
    ∃ z : V, G.vertexConnectivity+1 ≤ (Graph189UniversalCycle.completeAt G z).vertexConnectivity := by
  obtain ⟨z,free⟩ := free_vertex room degree
  exact ⟨z,Graph189UniversalCycle.completeAt_connectivity_add_one z room free⟩
end Graph189CriticalConnectivity
end

section
open Finset SimpleGraph Graph189CutSides Graph189UniversalCycle
namespace Graph189AtomNonneighbor
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem free_nonneighbor (z : V)
    {U W T : Finset V} (given : CutSides G U W T) (size : T.card=G.vertexConnectivity) (onCut : z∈T)
    (room : G.vertexConnectivity < Fintype.card V-1)
    (large : 3*G.vertexConnectivity<2*(G.minDegree+1))
    (low : G.degree z < G.secondSmallestDegree)
    (deficit : G.degree z+G.vertexConnectivity ≤ G.secondSmallestDegree+1) :
    ∃ w : V, w≠z ∧ ¬G.Adj z w ∧
      G.vertexConnectivity+1≤(completeAt G w).vertexConnectivity := by
  classical
  let s := G.vertexConnectivity
  let family : Finset (Finset V) := univ.filter fun X => ∃ B S : Finset V, S.card=s ∧ CutSides G X B S
  have init : U∈family := mem_filter.mpr ⟨mem_univ _,W,T,size,given⟩
  obtain ⟨A,hA,smallest⟩ := family.exists_min_image Finset.card ⟨U,init⟩
  obtain ⟨B,S,sz,cut⟩ := (mem_filter.mp hA).2
  have minimal {X Y Z : Finset V} (c : CutSides G X Y Z) : S.card ≤ Z.card := by
    by_contra! smaller
    exact Graph189CriticalConnectivity.disconnected c (connected_after_smaller_deletion Z (smaller.trans_eq sz))
  have atom {X Y Z : Finset V} (c : CutSides G X Y Z) (eq : Z.card=S.card) : A.card ≤ X.card :=
    smallest X (mem_filter.mpr ⟨mem_univ _,Y,Z,eq.trans sz,c⟩)
  obtain ⟨a,ha⟩ := cut.left_nonempty
  have deg := Graph189Removable.degree_in_side cut ha
  have min := G.minDegree_le_degree a
  have free {v : V} (va : v∈A) {X Y Z : Finset V} (other : CutSides G X Y Z) (eq : Z.card=s) :
      v∉Z := by
    intro mem
    have bound := (Graph189Atom.in_cut cut other (eq.trans sz.symm) minimal atom
      (show (A∩Z).Nonempty from ⟨v,mem_inter.mpr ⟨va,mem⟩⟩)).2
    change 3*s<2*(G.minDegree+1) at large
    omega
  have za : z∉A := fun h => free h given size onCut
  have ahigh := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair
    (G:=G) a z (fun e => za (e ▸ ha))).resolve_right (not_le.mpr low)
  have non : ∃ w∈A, ¬G.Adj z w := by
    by_contra! every
    have zs : z∈S := by
      rcases cut.cover z with left|right|center
      · exact (za left).elim
      · exact (cut.no_cross a ha z right (every a ha).symm).elim
      · exact center
    have small (L : Finset V) (lt : L.card < S.card) : (G.induce {v : V | v∉L}).Connected :=
      connected_after_smaller_deletion L (lt.trans_eq sz)
    obtain ⟨b,hb,bz⟩ := (cut.contacts_of_minimum small zs).2
    have fresh : b∉A := fun h => Finset.disjoint_left.mp cut.apart h hb
    have inc : insert b A ⊆ G.neighborFinset z := by
      intro v hv
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hv with rfl|h
      · exact bz.symm
      · exact every v h
    have count := card_le_card inc
    rw [card_insert_of_notMem fresh,G.card_neighborFinset_eq_degree] at count
    change G.degree z+s ≤ G.secondSmallestDegree+1 at deficit
    omega
  obtain ⟨w,wa,missing⟩ := non
  refine ⟨w,fun eq => za (eq ▸ wa),missing,completeAt_connectivity_add_one w room ?_⟩
  intro K ks wk
  by_contra bad
  have survive : ∃ v, v∉K := by
    by_contra! all
    have eq := eq_univ_iff_forall.mpr all
    rw [eq,card_univ] at ks
    omega
  obtain ⟨X,Y,c⟩ := exists_cutSides_of_disconnected K survive bad
  exact free wa c ks wk
theorem repaired_minDegree (z w : V) (ne : w≠z) (missing : ¬G.Adj z w)
    (low : G.degree z+1=G.secondSmallestDegree) :
    G.secondSmallestDegree≤(completeAt G w).minDegree := by
  classical
  let K := completeAt G w
  obtain ⟨u,mu⟩ := K.exists_minimal_degree_vertex
  change G.secondSmallestDegree ≤ K.minDegree
  rw [mu]
  by_cases eq : u=z
  · subst u
    have add : insert w (G.neighborFinset z) ⊆ K.neighborFinset z := by
      intro t ht
      apply (K.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp ht with rfl|h
      · exact Or.inr ⟨Or.inr rfl,ne.symm⟩
      · exact Or.inl ((G.mem_neighborFinset _ _).mp h)
    have count := card_le_card add
    rw [card_insert_of_notMem (fun h => missing ((G.mem_neighborFinset _ _).mp h)),
      G.card_neighborFinset_eq_degree,K.card_neighborFinset_eq_degree,low] at count
    exact count
  have high := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair
    (G:=G) u z eq).resolve_right (by omega)
  exact high.trans (degree_le_completeAt w u)
end Graph189AtomNonneighbor
end
