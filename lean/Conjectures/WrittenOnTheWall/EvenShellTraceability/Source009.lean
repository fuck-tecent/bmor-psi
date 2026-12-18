import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source008

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
theorem singleton_gap (p : G.Walk x y) (hp : p.IsPath) {z : V} (off : z∉p.support)
    (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (A J B : List V) (split : p.support=A++J++B) (left : ∀ t∈A.getLast?, G.Adj t z)
    (right : ∀ t∈B.head?, G.Adj z t) : m ≤ J.length := by
  obtain ⟨u,v,r,hr,supp⟩ := splice_path p hp A J B split (Walk.nil : G.Walk z z) (by simp)
    (by simpa [List.disjoint_left] using off) left right
  have contains : z∈r.support := by simp [supp]
  have gap := miss r hr contains
  rw [supp] at gap
  rw [split] at size
  simp only [Walk.support_nil,List.length_append,List.length_singleton] at gap size
  omega
theorem singleton_prefix (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i : Fin p.support.length)
    (contact : G.Adj z p.support[i.val]) : m ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := singleton_gap p hp off size miss [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem singleton_suffix (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i : Fin p.support.length)
    (contact : G.Adj p.support[i.val] z) : i.val + 1 + m ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := singleton_gap p hp off size miss (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
theorem singleton_interval (p : G.Walk x y) (hp : p.IsPath)
    {z : V} (off : z∉p.support) (size : p.support.length+1=Fintype.card V) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    (i j : Fin p.support.length) (hij : i < j)
    (left : G.Adj p.support[i.val] z) (right : G.Adj z p.support[j.val]) :
    i.val+1+m ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := singleton_gap p hp off size miss _ _ _ split (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
variable [DecidableEq V] [DecidableRel G.Adj]
theorem order_of_rooted_gap (z : V) (positive : 1 ≤ G.degree z) {m : ℕ}
    (miss : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m ≤ Fintype.card V)
    {u v : {t : V | t≠z}} (q : (G.induce {t : V | t≠z}).Walk u v) (hq : q.IsHamiltonian) :
    (G.degree z+1)*(m+1) ≤ Fintype.card V := by
  classical
  let S := {t : V | t≠z}
  let f := (Embedding.induce (G:=G) S).toHom
  let p := q.map f
  have hp : p.IsPath := hq.isPath.map Subtype.val_injective
  have supp : p.support=List.map Subtype.val q.support := Walk.support_map f q
  have outside : z ∉ p.support := by
    rw [supp]
    rintro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    exact a.property e
  have on (a : V) (ha : a≠z) : a∈p.support := by
    rw [supp]
    exact List.mem_map.mpr ⟨⟨a,ha⟩,hq.mem_support _,rfl⟩
  have eq : insert z p.support.toFinset=univ := by
    ext a
    simp only [mem_insert, List.mem_toFinset, mem_univ, iff_true]
    exact em (a=z) |>.imp_right (on a)
  have size : p.support.length+1 = Fintype.card V := by
    have c := congrArg Finset.card eq
    rwa [card_insert_of_notMem (fun h => outside (List.mem_toFinset.mp h)),
      List.toFinset_card_of_nodup hp.support_nodup,card_univ] at c
  have sub : G.neighborFinset z ⊆ p.support.toFinset := fun a ha =>
    List.mem_toFinset.mpr (on a ((G.mem_neighborFinset z a).mp ha).ne.symm)
  let A := contactPositions p z
  have count : A.card=G.degree z := by
    rw [show A=contactPositions p z from rfl,contact_card_neighbors p hp z,inter_eq_left.mpr sub,
      G.card_neighborFinset_eq_degree]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le positive
  have same : A.card=d+1 := by omega
  let mark := A.orderEmbOfFin same
  have contact (i : Fin (d+1)) : mark i < p.support.length ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem same i)
  have first := singleton_prefix p hp outside size miss ⟨mark 0,(contact 0).1⟩
    (by simpa [get_at] using (contact 0).2.symm)
  have last := singleton_suffix p hp outside size miss ⟨mark (Fin.last d),(contact _).1⟩
    (by simpa [get_at] using (contact (Fin.last d)).2)
  have span (i : Fin (d+1)) : m+i.val*(m+1) ≤ mark i := by
    induction i using Fin.induction with
    | zero => simpa using first
    | succ i ih =>
      have gap := singleton_interval p hp outside size miss
        ⟨mark i.castSucc,(contact _).1⟩ ⟨mark i.succ,(contact _).1⟩ (mark.strictMono i.castSucc_lt_succ)
        (by simpa [get_at] using (contact i.castSucc).2)
        (by simpa [get_at] using (contact i.succ).2.symm)
      change mark i.castSucc+1+m ≤ mark i.succ at gap
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have bound := span (Fin.last d)
  simp only [Fin.val_last] at bound
  change mark (Fin.last d)+1+m ≤ p.support.length at last
  have eqd : G.degree z+1=d+2 := by omega
  rw [eqd]
  nlinarith
end Graph189RootedSplice
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CoSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B S D Y : Finset V}
omit [Fintype V] in
theorem odd_to_nonport (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v : V} (ax : x ∈ A) (bv : v ∈ B) (np : ∀ j ∈ S, ¬G.Adj j v)
    (near : G.dist x v ≤ 4) (odd : ¬Even (G.dist x v)) :
    ∃ j ∈ S, G.Adj x j ∧ G.dist j v = 2 := by
  classical
  have no : G.dist x v ≠ 1 := fun h => sides.no_cross x ax v bv (dist_eq_one_iff_adj.mp h)
  have three : G.dist x v = 3 := by rw [Nat.even_iff] at odd; omega
  obtain ⟨p,hp⟩ := (hc x v).exists_walk_length_eq_dist
  obtain ⟨j,hj,mem⟩ := sides.meets ax bv p
  have split := congrArg SimpleGraph.Walk.length (Walk.take_spec p mem)
  rw [Walk.length_append] at split
  have left := G.dist_le (p.takeUntil j mem)
  have right := G.dist_le (p.dropUntil j mem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  have nz : G.dist x j ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.left_cut ax ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
  have nz' : G.dist j v ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.right_cut bv ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
  have none : G.dist j v ≠ 1 := fun h => np j hj (dist_eq_one_iff_adj.mp h)
  exact ⟨j,hj,dist_eq_one_iff_adj.mp (by omega),by omega⟩
theorem dbl {k : ℕ} (s y : Finset V) (first second : V → V)
    (away : ∀ i ∈ s, first i ∉ y ∧ second i ∉ y) (cap : ∀ v, G.distEven v ≤ k+1)
    (twice : ∀ v ∈ y, 2 ≤ (s.filter (fun i => Even (G.dist (first i) v))).card +
      (s.filter (fun i => Even (G.dist (second i) v))).card) : y.card ≤ s.card*k := by
  classical
  have count (w : V) (nw : w ∉ y) : (y.filter (fun v => Even (G.dist w v))).card ≤ k := by
    let E := univ.filter (fun v => Even (G.dist w v))
    have ew : w ∈ E := by simp [E]
    have sub : y.filter (fun v => Even (G.dist w v)) ⊆ E.erase w := by
      intro v hv
      obtain ⟨hy,he⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun eq => nw (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have h := card_le_card sub
    rw [card_erase_of_mem ew] at h
    have b := cap w
    change E.card ≤ k+1 at b
    omega
  have swap (f : V → V) : (∑ v ∈ y, (s.filter (fun i => Even (G.dist (f i) v))).card) =
      ∑ i ∈ s, (y.filter (fun v => Even (G.dist (f i) v))).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have both := Finset.sum_le_sum twice
  rw [Finset.sum_add_distrib,swap first,swap second] at both
  have one := Finset.sum_le_sum (fun i hi => count (first i) (away i hi).1)
  have two := Finset.sum_le_sum (fun i hi => count (second i) (away i hi).2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at one two both
  omega
theorem bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (ds : D ⊆ S) (ys : Y ⊆ B) (many : 3 ≤ D.card) {f : V → V}
    (reps : ∀ i ∈ D, f i ∈ A ∧ ¬G.Adj (f i) i ∧ ∀ j ∈ S, j ≠ i → G.Adj (f i) j)
    (diam : ∀ i ∈ D, ∀ v ∈ Y, G.dist (f i) v ≤ 4) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) : Y.card ≤ S.card*k := by
  classical
  let g (i : V) := if i ∈ D then f i else i
  have rdis (i : V) (hi : i ∈ S) : i ∉ Y := fun hv => Finset.disjoint_left.mp sides.right_cut (ys hv) hi
  refine dbl (G:=G) S Y id g ?_ cap ?_
  · intro i hi
    refine ⟨rdis i hi,?_⟩
    by_cases d : i ∈ D
    · simpa [g,d] using (show f i ∉ Y from fun hv =>
        Finset.disjoint_left.mp sides.apart (reps i d).1 (ys hv))
    · simpa [g,d] using rdis i hi
  · intro v hv
    let E := S.filter (fun i => Even (G.dist i v))
    let F := S.filter (fun i => Even (G.dist (g i) v))
    change 2 ≤ E.card + F.card
    by_cases port : ∃ j ∈ S, G.Adj j v
    · obtain ⟨j,hj,jv⟩ := port
      have incl : D.erase j ⊆ F := by
        intro i hi
        obtain ⟨ij,id'⟩ := mem_erase.mp hi
        have hit := Graph189PortDifference.cross_two hc sides (reps i id').1 (ys hv) ((reps i id').2.2 j hj ij.symm) jv
        exact mem_filter.mpr ⟨ds id',by simp [g,id',hit]⟩
      have n := card_le_card incl
      by_cases jd : j ∈ D
      · rw [card_erase_of_mem jd] at n; omega
      · rw [erase_eq_of_notMem jd] at n; omega
    · push Not at port
      have miss (i : V) (di : i ∈ D) (skip : ∀ j ∈ E, j=i) : i ∈ F := by
        apply mem_filter.mpr
        refine ⟨ds di,?_⟩
        simp only [g,if_pos di]
        by_contra odd
        obtain ⟨j,hj,hit,dj⟩ := odd_to_nonport hc sides (reps i di).1 (ys hv) port (diam i di v hv) odd
        have eq := skip j (mem_filter.mpr ⟨hj,by simp [dj]⟩)
        exact (reps i di).2.1 (eq ▸ hit)
      by_cases large : 2 ≤ E.card
      · omega
      have unique {i j : V} (hi : i ∈ E) (hj : j ∈ E) : i=j :=
        card_le_one_iff.mp (show E.card ≤ 1 by omega) hi hj
      by_cases empty : E = ∅
      · have incl : D ⊆ F := fun i hi => miss i hi (fun j hj => by simp [empty] at hj)
        have b := card_le_card incl; omega
      · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have pos := card_pos.mpr (show E.Nonempty from ⟨j,hj⟩)
        have other : j ∈ F := by
          by_cases jd : j ∈ D
          · exact miss j jd (fun i hi => unique hi hj)
          · exact mem_filter.mpr ⟨(mem_filter.mp hj).1,by simpa [g,jd] using (mem_filter.mp hj).2⟩
        have pos' := card_pos.mpr (show F.Nonempty from ⟨j,other⟩)
        omega
end Graph189CoSingleton
end

section
open SimpleGraph Finset
namespace Graph189DoubleDescent
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem first {x a : V} (hc : G.Connected) (ne : x ≠ a) :
    ∃ u, G.Adj x u ∧ G.dist x a = G.dist u a + 1 := by
  obtain ⟨p,d⟩ := (hc x a).exists_walk_length_eq_dist
  cases p with
  | nil => exact (ne rfl).elim
  | cons he tail =>
    rename_i y
    refine ⟨_,he,?_⟩
    have h := G.dist_le tail
    have t := hc.dist_triangle (u:=x) (v:=y) (w:=a)
    rw [dist_eq_one_iff_adj.mpr he] at t
    rw [Walk.length_cons] at d
    omega
theorem unique_anchor (hc : G.Connected) (x : V) (S B : Finset V)
    (xs : x ∉ S) (xb : x ∉ B) (out : ∀ y, G.Adj x y → y ∉ B)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) (big : S.card*k < B.card)
    {u a b : V} (hu : G.Adj x u) (ha : a ∈ S) (hb : b ∈ S)
    (da : G.dist x a = G.dist u a + 1) (db : G.dist x b = G.dist u b + 1) :
    a = b := by
  classical
  let valid (z y : V) := G.Adj x y ∧ G.dist x z = G.dist y z + 1
  have sel (z) (hz : z ∈ S) : ∃ y, valid z y := first hc (by rintro rfl; exact xs hz)
  let f (z : V) := if z = a ∨ z = b then u else if h : z ∈ S then (sel z h).choose else u
  have works (z) (hz : z ∈ S) : valid z (f z) := by
    by_cases hh : z = a ∨ z = b
    · rcases hh with he | he
      · subst z
        simpa [f] using (show valid a u from ⟨hu,da⟩)
      · subst z
        simpa [f] using (show valid b u from ⟨hu,db⟩)
    · simpa only [f,if_neg hh,dif_pos hz] using (sel z hz).choose_spec
  let R := S.image f
  have edge (y) (hy : y ∈ R) : G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (works i hi).1
  have steps (i) (hi : i ∈ S) : ∃ y ∈ R, G.dist x i = G.dist y i + 1 :=
    ⟨f i,mem_image_of_mem _ hi,(works i hi).2⟩
  have bound := Graph189SeparatorCover.of_walk_separator hc x B S R xb
    (fun y hy => out y (edge y hy)) edge cut steps k cap
  have same : R.card = S.card := by
    have le : R.card ≤ S.card := card_image_le
    by_contra hn
    have hl : R.card + 1 ≤ S.card := by omega
    exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right k hl))) big
  have inj : Set.InjOn f (S : Set V) := card_image_iff.mp same
  exact inj ha hb (by simp [f])
end Graph189DoubleDescent
end

section
namespace Graph189CommonCutLabel
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem complete_label (hc : G.Connected) {S : Finset V} {i z : V} (hi : i ∈ S)
    (zi : G.Adj z i) (within : G.neighborFinset z ∩ G.neighborFinset i ⊆ S)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (high : k ≤ G.degree i)
    (big : (S.card+1)*k+S.card < Fintype.card V) :
    ∀ j ∈ S, j ≠ i → G.Adj i j := by
  classical
  let C := G.neighborFinset z ∩ G.neighborFinset i
  have cut : C ⊆ S.erase i := by
    intro j hj
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp hj).2
    exact mem_erase.mpr ⟨e.ne.symm,within hj⟩
  have order := Graph189EdgeOrder.edge_order hc zi cap
  change Fintype.card V ≤ 2*k+2+C.card+k*(k+1+C.card-G.degree i) at order
  have linear : Fintype.card V ≤ 2*k+2+C.card+k*(1+C.card) :=
    order.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _)
  have all : C = S.erase i := by
    apply Finset.eq_of_subset_of_card_le cut
    by_contra hlt
    have erased := card_erase_of_mem hi
    have c : C.card+2 ≤ S.card := by omega
    have prod := Nat.mul_le_mul_left k c
    nlinarith
  intro j hj ne
  have hj' : j ∈ C := all ▸ mem_erase.mpr ⟨ne,hj⟩
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hj').2
theorem forced_contact (hc : G.Connected) {x i j : V} (S B : Finset V)
    (xs : x ∉ S) (xb : x ∉ B) (out : ∀ y, G.Adj x y → y ∉ B)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1) (big : S.card*k < B.card)
    (hi : i ∈ S) (hj : j ∈ S) (xj : G.Adj x j) (ij : G.Adj i j) :
    G.Adj x i := by
  by_contra missing
  have ne : x ≠ i := by rintro rfl; exact xs hi
  have lo := (hc x i).one_lt_dist_of_ne_of_not_adj ne missing
  have hi2 := hc.dist_triangle (u:=x) (v:=j) (w:=i)
  rw [dist_eq_one_iff_adj.mpr xj, dist_eq_one_iff_adj.mpr ij.symm] at hi2
  have dj : G.dist x j = G.dist j j + 1 := by simp [dist_eq_one_iff_adj.mpr xj]
  have di : G.dist x i = G.dist j i + 1 := by rw [dist_eq_one_iff_adj.mpr ij.symm]; omega
  exact ij.ne (Graph189DoubleDescent.unique_anchor hc x S B xs xb out cut k cap big xj hi hj di dj)
end Graph189CommonCutLabel
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189HighLabel
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem all_labels (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBoundRight G)
    (population : S.card * G.secondSmallestDegree < B.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card < Fintype.card V)
    (port : ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ ∃ j ∈ S, G.Adj x j)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  classical
  by_contra refused
  obtain ⟨⟨z,hz,zi⟩,_⟩ := sides.contacts_of_minimum smaller hi
  have low : G.degree z < G.secondSmallestDegree := by
    by_contra! high
    exact refused ⟨z,hz,high,zi⟩
  have high_of_ne {v} (ne : z ≠ v) : G.secondSmallestDegree ≤ G.degree v :=
    (degree_pair (G := G) z v ne).resolve_left (not_le_of_gt low)
  have ihigh := high_of_ne zi.ne
  have within : G.neighborFinset z ∩ G.neighborFinset i ⊆ S := by
    intro v hv
    obtain ⟨zv,iv⟩ := mem_inter.mp hv
    have zv' := (G.mem_neighborFinset _ _).mp zv
    have iv' := (G.mem_neighborFinset _ _).mp iv
    rcases sides.cover v with ha | hb | hs
    · exact (refused ⟨v,ha,high_of_ne zv'.ne,iv'.symm⟩).elim
    · exact (sides.no_cross z hz v hb zv').elim
    · exact hs
  have all := Graph189CommonCutLabel.complete_label hc hi zi within cap ihigh order
  obtain ⟨x,hx,xhigh,j,hj,xj⟩ := port
  apply refused
  refine ⟨x,hx,xhigh,?_⟩
  by_cases eq : j = i
  · exact eq ▸ xj
  have ij := all j hj eq
  apply Graph189CommonCutLabel.forced_contact hc S B
    (fun hs => Finset.disjoint_left.mp sides.left_cut hx hs)
    (fun hb => Finset.disjoint_left.mp sides.apart hx hb)
    (fun y edge hy => sides.no_cross x hx y hy edge)
    (fun b hb p => sides.meets hx hb p) cap population hi hj xj ij
theorem large_side_has_high_port (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (size : 2 ≤ A.card) {z i : V} (hz : z ∈ A) (hi : i ∈ S) (zi : G.Adj z i) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ ∃ j ∈ S, G.Adj x j := by
  classical
  by_cases h : G.secondSmallestDegree ≤ G.degree z
  · exact ⟨z,hz,h,i,hi,zi⟩
  have sz := card_erase_of_mem hz
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (A.erase z).card)
  obtain ⟨b,hb⟩ := sides.right_nonempty
  have bn : b ≠ z := by
    rintro rfl
    exact Finset.disjoint_left.mp sides.apart hz hb
  let D : Set V := {v | v ≠ z}
  obtain ⟨walk⟩ := deletion z (⟨a,(mem_erase.mp ha).1⟩ : D) (⟨b,bn⟩ : D)
  obtain ⟨v,w,hv,hw,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce D)
    (fun t : D => t.val ∈ A) walk (mem_erase.mp ha).2
    (fun hba => Finset.disjoint_left.mp sides.apart hba hb)
  have vw : G.Adj v.val w.val := edge
  have high := (degree_pair (G := G) z v.val v.property.symm).resolve_left h
  rcases sides.cover w.val with hwa | hwb | hws
  · exact (hw hwa).elim
  · exact (sides.no_cross v.val hv w.val hwb vw).elim
  · exact ⟨v.val,hv,high,w.val,hws,vw⟩
theorem all_labels_of_large_side (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBoundRight G)
    (population : S.card * G.secondSmallestDegree < B.card) (size : 2 ≤ A.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card < Fintype.card V)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  obtain ⟨⟨z,hz,zi⟩,_⟩ := sides.contacts_of_minimum smaller hi
  exact all_labels hc sides smaller cap population order
    (large_side_has_high_port sides deletion size hz hi zi) hi
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem singleton_side_order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (size : A.card = 1) :
    Fintype.card V ≤ (S.card+1)*k+S.card+1 := by
  classical
  obtain ⟨z,hz⟩ := card_eq_one.mp size
  have zm : z ∈ A := hz ▸ mem_singleton_self _
  have touches (a : V) (ha : a ∈ S) : G.Adj z a := by
    obtain ⟨⟨v,hv,edge⟩,_⟩ := sides.contacts_of_minimum smaller ha
    have vz : v = z := mem_singleton.mp (hz ▸ hv)
    exact vz ▸ edge
  have bcount := Graph189SeparatorCover.of_walk_separator hc z B S S
    (fun hb => Finset.disjoint_left.mp sides.apart zm hb)
    (fun a ha hb => Finset.disjoint_left.mp sides.right_cut hb ha)
    touches (fun b hb p => sides.meets zm hb p)
    (fun a ha => ⟨a,ha,by simp [dist_eq_one_iff_adj.mpr (touches a ha)]⟩) k cap
  have cov : univ ⊆ (A ∪ B) ∪ S := by
    intro v _
    rcases sides.cover v with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have n := card_le_card cov
  rw [card_univ] at n
  have h1 := card_union_le (A ∪ B) S
  have h2 := card_union_le A B
  omega
theorem all_labels_in_order_range (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBoundRight G)
    (population : S.card * G.secondSmallestDegree < B.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  have pos : 0 < A.card := card_pos.mpr sides.left_nonempty
  have size : 2 ≤ A.card := by
    by_contra! small
    have singleton : A.card = 1 := by omega
    exact (not_lt_of_ge (singleton_side_order hc sides smaller cap singleton)) order
  exact all_labels_of_large_side hc sides deletion smaller cap population size (by omega) hi
end Graph189HighLabel
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CutFamilies
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem singleton_or_two_missing (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (cap : EvenBound G)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let D := S.filter (fun i => ∃ x ∈ X, ¬G.Adj x i)
    (∀ x ∈ X, ((Graph189PortLabels.support G S x).filter (fun i => ∃ y ∈ X, ¬G.Adj y i)).card ≤ 1) ∨
      D.card ≤ 2 := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let D := S.filter (fun i => ∃ x ∈ X, ¬G.Adj x i)
  change _ ∨ D.card ≤ 2
  rcases Graph189CutClassification.classify_actual hc sides smaller cap big with single | co
  · exact Or.inl single
  right
  by_contra! large
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using cap v
  have bcard : Y.card ≤ B.card := card_le_card (filter_subset _ _)
  have each (i : V) (si : i ∈ S) : ∃ x ∈ X, G.Adj x i := by
    obtain ⟨x,xa,high,xi⟩ := Graph189HighLabel.all_labels_in_order_range hc sides deletion
      smaller cap' (big.trans_le bcard) order si
    exact ⟨x,mem_filter.mpr ⟨xa,high⟩,xi⟩
  obtain ⟨z,_⟩ := sides.left_nonempty
  let f (i : V) := if h : i ∈ D then ((mem_filter.mp h).2 : ∃ x ∈ X, ¬G.Adj x i).choose else z
  have rep (i : V) (di : i ∈ D) : f i ∈ X ∧ ¬G.Adj (f i) i := by
    simpa only [f,dif_pos di] using ((mem_filter.mp di).2 : ∃ x ∈ X, ¬G.Adj x i).choose_spec
  have spec (i : V) (di : i ∈ D) : f i ∈ A ∧ ¬G.Adj (f i) i ∧ ∀ j ∈ S, j ≠ i → G.Adj (f i) j := by
    obtain ⟨high,no⟩ := rep i di
    refine ⟨(mem_filter.mp high).1,no,?_⟩
    intro j sj ji
    by_contra nope
    have si := (mem_filter.mp di).1
    exact ji (card_le_one_iff.mp (co (f i) high)
      (mem_filter.mpr ⟨sj,nope,each j sj⟩) (mem_filter.mpr ⟨si,no,each i si⟩))
  have diam (i : V) (di : i ∈ D) (y : V) (hy : y ∈ Y) : G.dist (f i) y ≤ 4 := by
    have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=f i) (v:=y)).trans (diameter_le_five hc cap)
    have nf : G.dist (f i) y ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap' (f i) y eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp (rep i di).1).2) h
      · exact (not_lt_of_ge (mem_filter.mp hy).2) h
    omega
  exact (not_lt_of_ge (Graph189CoSingleton.bound hc sides (filter_subset _ _) (filter_subset _ _)
    large spec diam cap')) big
end Graph189CutFamilies
end

section
namespace Graph189FiniteDomain
theorem population_bound {s k h cap x y : ℤ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (ht : h ≤ x+y)
    (hp : x*y ≤ k*x+s*k*k)
    (hc : k ≤ h-k-(cap+1))
    (hleft : s*k*k < (cap+1)*(h-k-(cap+1)))
    (hright : s*k*k < (h-k-(cap+1))*(h-k-(cap+1)-k)) :
    x ≤ cap := by
  by_contra! hn
  have hsq : x*x ≤ x*y := mul_le_mul_of_nonneg_left hxy hx
  have hxw : x ≤ h-k-(cap+1) := by
    by_contra! hz
    have h1 := mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hc)
    have h2 := mul_nonneg hx (sub_nonneg.mpr hz.le)
    nlinarith
  have hl : cap+1 ≤ x := by omega
  have h1 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hxw)
  have h2 := mul_nonneg hx (sub_nonneg.mpr ht)
  nlinarith
structure Band where
  s : ℤ
  k : ℤ
  low : ℤ
  high : ℤ
  cap : ℤ
  deriving DecidableEq, Repr
def quotaPass (r : Band) (common : ℤ) : Bool := decide (
  let d := r.s-common
  (r.s*r.k+r.k-d*(d-1)+common+1)*d+r.k < (r.low-r.s-1)*d)
def valid (r : Band) : Bool :=
  let h := r.low-r.s-1
  let a := r.cap+1
  let b := h-r.k-a
  decide (5 ≤ r.s ∧ 6*(r.s-1) < r.k ∧ r.low ≤ r.high ∧
    r.k ≤ b ∧ 0 ≤ b ∧ r.s*r.k*r.k < a*b ∧ r.s*r.k*r.k < b*(b-r.k) ∧
    (r.s+1)*r.k+2*r.s < r.low ∧
    r.s*r.k+r.cap < h ∧
    (r.s*r.k-r.s*(r.s-1)+r.cap+1)*r.s+r.cap < h*r.s ∧
    r.cap < 2*r.k-r.s ∧ quotaPass r 1 = true ∧ quotaPass r 2 = true)
end Graph189FiniteDomain
end

section
namespace Graph189ValidBand
open Graph189FiniteDomain
theorem consequences {r : Band} (hv : valid r=true) {x y : ℤ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hsum : r.low-r.s-1 ≤ x+y)
    (hp : x*y ≤ r.k*x+r.s*r.k*r.k) :
    x ≤ r.cap ∧ r.s*r.k < y ∧ r.cap<2*r.k-r.s ∧
    (r.s*r.k-r.s*(r.s-1)+x+1)*r.s+x < (x+y)*r.s ∧
    ∀ c : ℤ, c=1 ∨ c=2 → x ≤ r.k →
      (r.s*r.k+x-(r.s-c)*(r.s-c-1)+c+1)*(r.s-c)+x < (x+y)*(r.s-c) := by
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨hs,_,_,hb,_,hl,hr,_,hy,hq,hcap,h1,h2⟩ := hv
  have hsmall := population_bound hx hxy hsum hp hb hl hr
  have hs0 : 0 ≤ r.s := by omega
  refine ⟨hsmall, by omega, hcap, ?_, ?_⟩
  · have ha := mul_le_mul_of_nonneg_right hsum hs0
    have hb := mul_le_mul_of_nonneg_right hsmall hs0
    nlinarith
  · intro c hc hxk
    have hsingle : quotaPass r c=true := by rcases hc with rfl|rfl <;> assumption
    simp only [quotaPass,decide_eq_true_eq] at hsingle
    have hd : 0 ≤ r.s-c := by omega
    have ha := mul_le_mul_of_nonneg_right hsum hd
    have hb := mul_le_mul_of_nonneg_right hxk hd
    nlinarith
end Graph189ValidBand
end

section
namespace Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem exact_two (hc : G.Connected) {x i y : V}
    (xi : G.Adj x i) (iy : G.Adj i y) (ne : x ≠ y) (no : ¬G.Adj x y) : G.dist x y = 2 := by
  have lo := (hc x y).one_lt_dist_of_ne_of_not_adj ne no
  have hi := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  rw [dist_eq_one_iff_adj.mpr xi,dist_eq_one_iff_adj.mpr iy] at hi
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem two_layer_budget (G : SimpleGraph V) {k : ℕ} {i : V}
    (cap : G.distEven i ≤ k+1) (C D : Finset V) (dis : Disjoint C D)
    (hc2 : ∀ v ∈ C, G.dist i v = 2) (hd2 : ∀ v ∈ D, G.dist i v = 2) :
    C.card + D.card ≤ k := by
  classical
  have notMem : i ∉ C ∪ D := by
    intro h
    rcases mem_union.mp h with hc | hd
    · simpa using hc2 i hc
    · simpa using hd2 i hd
  have sub : insert i (C ∪ D) ⊆ univ.filter (fun v => Even (G.dist i v)) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp
    rcases mem_union.mp hv with hc | hd
    · simp [hc2 v hc]
    · simp [hd2 v hd]
  have h := (card_le_card sub).trans cap
  rw [card_insert_of_notMem notMem,card_union_of_disjoint dis] at h
  omega
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem support_card_le {U C : Finset V} (h : (U \ C).card ≤ 1) : U.card ≤ C.card+1 := by
  have h1 := card_sdiff_add_card_inter U C
  have h2 : (U ∩ C).card ≤ C.card := card_le_card inter_subset_right
  omega
theorem own_anchor_window (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G) {i a : V} (hi : i ∈ S)
    (ha : a ∈ A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)) (ai : G.Adj a i)
    {c : ℕ} (limited : (Graph189PortLabels.support G S a).card ≤ c+1)
    (Z : Finset V) (sub : Z ⊆ B) (metric : ∀ v ∈ Z, G.dist i v = 2) :
    Z.card ≤ ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter (G.Adj i)).card+c+1 := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let QA (i : V) := X.filter (G.Adj i)
  let EA (i : V) := X.filter (fun v => G.dist i v = 2)
  have xs : X ⊆ A := filter_subset _ _
  let Nhood := insert a (A ∩ G.neighborFinset a)
  let H := Nhood.filter (fun v => k ≤ G.degree v)
  let L := Nhood.filter (fun v => ¬ k ≤ G.degree v)
  have cs : Nhood ⊆ A := by
    intro v hv
    exact (mem_insert.mp hv).elim (fun e => e ▸ xs ha) (fun h => (mem_inter.mp h).1)
  have degree_split : G.neighborFinset a ⊆ (A ∩ G.neighborFinset a) ∪ Graph189PortLabels.support G S a := by
    intro v hv
    rcases sides.cover v with hA | hB | hS
    · exact mem_union_left _ (mem_inter.mpr ⟨hA,hv⟩)
    · exact (sides.no_cross a (xs ha) v hB ((G.mem_neighborFinset _ _).mp hv)).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,(G.mem_neighborFinset _ _).mp hv⟩)
  have point := limited
  have adeg := (card_le_card degree_split).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at adeg
  have hhigh := (mem_filter.mp ha).2
  have csize : k ≤ Nhood.card + c := by
    unfold Nhood
    rw [card_insert_of_notMem (show a ∉ A ∩ G.neighborFinset a from by simp)]
    omega
  have low_size : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact (degree_pair (G:=G) u v hne).elim (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have sizes := Nhood.card_filter_add_card_filter_not (fun v => k ≤ G.degree v)
  change H.card + L.card = Nhood.card at sizes
  have high_near : H ⊆ QA i ∪ EA i := by
    intro v hv
    obtain ⟨hC,dv⟩ := mem_filter.mp hv
    have hX : v ∈ X := mem_filter.mpr ⟨cs hC,dv⟩
    by_cases iv : G.Adj i v
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,iv⟩)
    rcases mem_insert.mp hC with rfl | hneigh
    · exact (iv ai.symm).elim
    · have ne : i ≠ v := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.left_cut (xs hX) hi
      exact mem_union_right _ (mem_filter.mpr ⟨hX,exact_two hc ai.symm
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hneigh).2) ne iv⟩)
  have nearCount := (card_le_card high_near).trans (card_union_le _ _)
  have evenDis : Disjoint (EA i) Z := by
    rw [Finset.disjoint_left]
    intro v hv hz
    exact Finset.disjoint_left.mp sides.apart (xs (mem_filter.mp hv).1) (sub hz)
  have quota := two_layer_budget G (cap i) (EA i) Z evenDis
    (fun _ hv => (mem_filter.mp hv).2) metric
  change (EA i).card + Z.card ≤ k at quota
  change Z.card ≤ (QA i).card+c+1
  omega
theorem residual_even_windows (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (Z : V → Finset V) (sub : ∀ i ∈ S \ C, Z i ⊆ B)
    (metric : ∀ i ∈ S \ C, ∀ y ∈ Z i, G.dist i y = 2) :
    (∑ i ∈ S \ C, (Z i).card) ≤ (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      (S \ C).card*(C.card+1) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let D := S \ C
  let QA (i : V) := X.filter (G.Adj i)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have A_sum : ∑ i ∈ D, (QA i).card ≤ X.card := by
    have hdis : (D : Set V).PairwiseDisjoint QA := by
      intro i hi j hj hne
      change Disjoint (QA i) (QA j)
      rw [Finset.disjoint_left]
      intro a hai haj
      obtain ⟨ha,ia⟩ := mem_filter.mp hai
      exact hne (labels_unique a ha hi hj ia.symm (mem_filter.mp haj).2.symm)
    have hsub : D.biUnion QA ⊆ X := by
      intro a ha
      obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hai).1
    rw [← card_biUnion hdis]
    exact card_le_card hsub
  have own_row (i : V) (hi : i ∈ D) : (Z i).card ≤ (QA i).card+C.card+1 := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact own_anchor_window hc sides cap (mem_sdiff.mp hi).1 (mem_filter.mpr ⟨ha,hk⟩) edge
      (support_card_le (privatePorts a ha hk)) (Z i) (sub i hi) (metric i hi)
  calc
    ∑ i ∈ D, (Z i).card ≤ ∑ i ∈ D, ((QA i).card+(C.card+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := own_row i hi
      omega
    _ = (∑ i ∈ D, (QA i).card) + D.card*(C.card+1) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right A_sum _
end Graph189PrivateQuota
end

section
namespace Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {C : Finset V} {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, j ∉ C → G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (missCommon : ∀ j ∈ C, G.dist j y ≠ 2)
    (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have jy2 : G.dist j y = 2 := by omega
  have njC : j ∉ C := fun hjC => missCommon j hjC jy2
  have ji := one j hj njC (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem residual_singleton_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (csub : C ⊆ S) (remain : (S \ C).Nonempty)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let d : ℤ := (S \ C).card
    ((X.card : ℤ) + Y.card) * d ≤
      ((S.card : ℤ)*G.secondSmallestDegree - d*(d-1) + X.card + C.card + 1)*d + X.card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let D := S \ C
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let PC := P.filter (fun v => ∃ i ∈ C, G.Adj v i)
  let PD := P \ PC
  let N := Y \ P
  let GN := N.filter (fun v => ∀ i ∈ C, G.dist i v ≠ 2)
  let HN := N \ GN
  let QB (i : V) := PD.filter (G.Adj i)
  let Z (i : V) := GN.filter (fun v => G.dist i v = 2)
  let r := k+1-D.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have pcs : PC ⊆ P := filter_subset _ _
  have pds : PD ⊆ P := sdiff_subset
  have ns : N ⊆ Y := sdiff_subset
  have gs : GN ⊆ N := filter_subset _ _
  have dsum : D.card + C.card = S.card := card_sdiff_add_card_eq_card csub
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have support_size (a : V) (ha : a ∈ X) : (Graph189PortLabels.support G S a).card ≤ C.card+1 :=
    support_card_le (privatePorts a (xs ha) (mem_filter.mp ha).2)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [Nat.add_comm] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ D) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have d_le : D.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := remain
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := support_size a ha
    omega
  have rEq : r + D.card = k+1 := Nat.sub_add_cancel d_le
  have opposite_row (i : V) (hi : i ∈ D) : (QB i).card ≤ r ∧
      PC.card + (QB i).card + GN.card ≤ r + (Z i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := support_size a ha
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have sees (y : V) (hy : y ∈ Y) {j : V} (aj : G.Adj a j) (jy : G.Adj j y) : y ∈ E := by
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hy)
      exact mem_filter.mpr ⟨hy,by simp [exact_two hc aj jy ay (sides.no_cross a (xs ha) y (ys hy))]⟩
    have common_even : PC ⊆ E := by
      intro y hy
      obtain ⟨hP,j,hj,edge⟩ := mem_filter.mp hy
      exact sees y (ps hP) (common a (xs ha) (mem_filter.mp ha).2 j hj) edge.symm
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hP,edge⟩ := mem_filter.mp hy
      exact sees y (ps (pds hP)) ai edge
    have nonport_even : GN \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hg,notZ⟩ := mem_sdiff.mp hy
      obtain ⟨hn,ncommon⟩ := mem_filter.mp hg
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj jn aj => labels_unique a ha (mem_sdiff.mpr ⟨hj,jn⟩) hi aj ai)
        (nonport y hn) ncommon (fun d => notZ (mem_filter.mpr ⟨hg,d⟩))⟩
    have dis1 : Disjoint PC (QB i) := by
      rw [Finset.disjoint_left]
      intro y hy hq
      exact (mem_sdiff.mp (mem_filter.mp hq).1).2 hy
    have dis2 : Disjoint (PC ∪ QB i) (GN \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      apply (mem_sdiff.mp (gs (mem_sdiff.mp hn).1)).2
      exact (mem_union.mp hy).elim (fun hc => pcs hc) (fun hq => pds (mem_filter.mp hq).1)
    have h := (card_le_card (union_subset (union_subset common_even port_even) nonport_even)).trans Ecap
    rw [card_union_of_disjoint dis2,card_union_of_disjoint dis1] at h
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) GN)
    exact ⟨(card_le_card port_even).trans Ecap,by change (GN \ Z i).card + (Z i).card = GN.card at eq; omega⟩
  have ports : PD.card ≤ ∑ i ∈ D, (QB i).card := by
    have hsub : PD ⊆ D.biUnion QB := by
      intro y hy
      obtain ⟨hP,notC⟩ := mem_sdiff.mp hy
      obtain ⟨_,i,hi,edge⟩ := mem_filter.mp hP
      have ni : i ∉ C := fun hC => notC (mem_filter.mpr ⟨hP,i,hC,edge⟩)
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,ni⟩,mem_filter.mpr ⟨hy,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : PD.card ≤ D.card*r := ports.trans (by
    calc
      ∑ i ∈ D, (QB i).card ≤ ∑ _i ∈ D, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have zSum : ∑ i ∈ D, (Z i).card ≤ X.card+D.card*(C.card+1) :=
    residual_even_windows hc sides C cap contacts privatePorts Z
      (fun _ _ y hy => ys (ns (gs (mem_filter.mp hy).1)))
      (fun _ _ _ hy => (mem_filter.mp hy).2)
  have rows : (∑ i ∈ D, (QB i).card) + D.card*(PC.card+GN.card) ≤
      D.card*r + ∑ i ∈ D, (Z i).card := by
    calc
      _ = ∑ i ∈ D, ((QB i).card+(PC.card+GN.card)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ D, (r+(Z i).card) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (opposite_row i hi).2
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
  have nearCommon : HN.card ≤ C.card*k := by
    let T (i : V) := HN.filter (fun v => G.dist i v = 2)
    have incl : HN ⊆ C.biUnion T := by
      intro y hy
      obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
      have h : ∃ i ∈ C, G.dist i y = 2 := by
        by_contra hnone
        exact ng (mem_filter.mpr ⟨hn,fun i hi he => hnone ⟨i,hi,he⟩⟩)
      obtain ⟨i,hi,edge⟩ := h
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,edge⟩⟩
    have bound (i : V) : (T i).card ≤ k := by
      simpa using two_layer_budget G (cap i) (T i) ∅ (disjoint_empty_right _)
        (fun v hv => (mem_filter.mp hv).2) (by simp)
    calc
      HN.card ≤ (C.biUnion T).card := card_le_card incl
      _ ≤ ∑ i ∈ C, (T i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, k := Finset.sum_le_sum fun i _ => bound i
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
  have net : PD.card + D.card*(PC.card+GN.card) ≤ D.card*r + X.card+D.card*(C.card+1) := by omega
  have partP : PD.card + PC.card = P.card := card_sdiff_add_card_eq_card pcs
  have partN : HN.card + GN.card = N.card := card_sdiff_add_card_eq_card gs
  have partY : N.card + P.card = Y.card := card_sdiff_add_card_eq_card ps
  have splitting : PD.card + (PC.card+GN.card) + HN.card = Y.card := by omega
  have netI : (PD.card : ℤ) + (D.card : ℤ)*((PC.card : ℤ)+GN.card) ≤
      (D.card : ℤ)*r + X.card + (D.card : ℤ)*(C.card+1) := by exact_mod_cast net
  have pcI : (PD.card : ℤ) ≤ (D.card : ℤ)*r := by exact_mod_cast portsCap
  have hnI : (HN.card : ℤ) ≤ (C.card : ℤ)*k := by exact_mod_cast nearCommon
  have hsplitI : (PD.card : ℤ)+((PC.card : ℤ)+GN.card)+HN.card = Y.card := by exact_mod_cast splitting
  have hsP : (1:ℤ) ≤ D.card := by exact_mod_cast card_pos.mpr remain
  have extra := mul_le_mul_of_nonneg_right pcI (show 0 ≤ (D.card : ℤ)-1 by omega)
  have hcquota := mul_le_mul_of_nonneg_right hnI (show 0 ≤ (D.card : ℤ) by omega)
  have total := congrArg (fun v : ℤ => v*(D.card : ℤ)) hsplitI
  have rI : (r : ℤ)+(D.card : ℤ) = (k : ℤ)+1 := by exact_mod_cast rEq
  have dsumI : (D.card : ℤ)+(C.card : ℤ) = S.card := by exact_mod_cast dsum
  have re : (D.card : ℤ)*(r : ℤ)+(C.card : ℤ)*(k : ℤ) =
      (S.card : ℤ)*(k : ℤ) - (D.card : ℤ)*((D.card : ℤ)-1) := by
    nlinarith only [congrArg (fun q : ℤ => (D.card : ℤ)*q) rI,
      congrArg (fun q : ℤ => (k : ℤ)*q) dsumI]
  change ((X.card : ℤ)+Y.card)*D.card ≤
    ((S.card : ℤ)*k-(D.card : ℤ)*((D.card : ℤ)-1)+X.card+C.card+1)*D.card+X.card
  rw [← re]
  nlinarith only [netI,extra,hcquota,total]
theorem private_from_residual (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    ((X.card : ℤ) + Y.card) * S.card ≤
      ((S.card : ℤ)*G.secondSmallestDegree - (S.card : ℤ)*((S.card : ℤ)-1) + X.card + 1)*S.card + X.card := by
  have Sne : S.Nonempty := by
    obtain ⟨a,ha⟩ := sides.left_nonempty
    obtain ⟨b,hb⟩ := sides.right_nonempty
    obtain ⟨p⟩ := hc a b
    obtain ⟨i,hi,_⟩ := sides.meets ha hb p
    exact ⟨i,hi⟩
  have h := residual_singleton_quota hc sides ∅ (empty_subset _)
    (by simpa using Sne) cap (fun i hi => contacts i (mem_sdiff.mp hi).1)
    (by simp) (by simpa using privatePorts) debit
  simpa using h
end Graph189PrivateQuota
end

section
namespace Graph189MinimumQuotas
open Finset SimpleGraph Graph189FiniteDomain
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem high_population_lower (sides : Graph189CutSides.CutSides G A B S) :
    (Fintype.card V : ℤ) - S.card - 1 ≤
      ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) +
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let L := univ.filter (fun v => ¬G.secondSmallestDegree ≤ G.degree v)
  have small : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v hne).elim
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have cover : univ ⊆ ((X ∪ Y) ∪ S) ∪ L := by
    intro v hv
    by_cases high : G.secondSmallestDegree ≤ G.degree v
    · apply mem_union_left
      rcases sides.cover v with h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,high⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,high⟩))
      · exact mem_union_right _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,high⟩)
  have h := card_le_card cover
  rw [card_univ] at h
  have h₁ := card_union_le X Y
  have h₂ := card_union_le (X ∪ Y) S
  have h₃ := card_union_le ((X ∪ Y) ∪ S) L
  have full : Fintype.card V ≤ X.card+Y.card+S.card+1 := by omega
  have fullI : (Fintype.card V : ℤ) ≤ X.card+Y.card+S.card+1 := by exact_mod_cast full
  change _ ≤ (X.card : ℤ)+Y.card
  omega
theorem private_impossible (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card ≤ 1)
    {r : Band} (validity : valid r = true)
    (rs : r.s = S.card) (rk : r.k = G.secondSmallestDegree)
    (bound : ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) ≤ r.cap)
    (size : r.low-r.s-1 ≤
      ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) +
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ)) : False := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have quota := Graph189PrivateQuota.private_from_residual hc sides cap contacts privatePorts
    (fun a ha => Graph189BoundaryDebit.even_quota hc sides smaller cap (Y:=Y) (filter_subset _ _) ha)
  have quota' : ((X.card : ℤ)+Y.card)*r.s ≤
      (r.s*r.k-r.s*(r.s-1)+X.card+1)*r.s+X.card := by
    rw [rs,rk]
    exact quota
  have h := validity
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hs,_,_,_,_,_,_,_,_,hq,_,_,_⟩ := h
  have hs0 : 0 ≤ r.s := by omega
  change (X.card : ℤ) ≤ r.cap at bound
  change r.low-r.s-1 ≤ (X.card : ℤ)+Y.card at size
  have h₁ := mul_le_mul_of_nonneg_right size hs0
  have h₂ := mul_le_mul_of_nonneg_right bound hs0
  nlinarith only [quota',bound,hq,h₁,h₂]
theorem small_common_impossible (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (cap : EvenBoundRight G)
    (C : Finset V) (csub : C ⊆ S) (csmall : C.card = 1 ∨ C.card = 2)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    {r : Band} (validity : valid r = true)
    (rs : r.s = S.card) (rk : r.k = G.secondSmallestDegree)
    (size : r.low-r.s-1 ≤
      ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) +
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ)) : False := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let c : ℤ := C.card
  let d := r.s-c
  have h := validity
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hs,_,_,_,_,_,_,_,_,_,_,h1,h2⟩ := h
  have hcsmall : c = 1 ∨ c = 2 := by
    rcases csmall with h|h
    · exact Or.inl (by simp [c,h])
    · exact Or.inr (by simp [c,h])
  have dpos : 0 < d := by dsimp only [d]; omega
  have remEq : ((S \ C).card : ℤ) = d := by
    have hn := card_sdiff_add_card_eq_card csub
    have hi : ((S \ C).card : ℤ) + C.card = S.card := by exact_mod_cast hn
    dsimp only [d,c]
    omega
  have nonempty : (S \ C).Nonempty := card_pos.mp (by omega)
  have quota := Graph189PrivateQuota.residual_singleton_quota hc sides C csub nonempty cap contacts common privatePorts
    (fun a ha => Graph189BoundaryDebit.even_quota hc sides smaller cap (Y:=Y) (filter_subset _ _) ha)
  have quota' : ((X.card : ℤ)+Y.card)*d ≤
      (r.s*r.k-d*(d-1)+X.card+c+1)*d+X.card := by
    change ((X.card : ℤ)+Y.card)*((S \ C).card : ℤ) ≤ _ at quota
    rw [rs,rk,← remEq]
    exact quota
  have highCap : (X.card : ℤ) ≤ r.k := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨b,hb,bi⟩ := (sides.contacts_of_minimum smaller (csub hi)).2
    have h := Graph189PortDifference.common_label_capacity hc sides (X:=X) (filter_subset _ _)
      (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i hi) hb bi cap
    rw [rk]
    exact_mod_cast h
  have hq : quotaPass r c = true := by rcases hcsmall with eq|eq <;> rw [eq] <;> assumption
  simp only [quotaPass,decide_eq_true_eq] at hq
  change (r.s*r.k+r.k-d*(d-1)+c+1)*d+r.k < (r.low-r.s-1)*d at hq
  change r.low-r.s-1 ≤ (X.card : ℤ)+Y.card at size
  have h₁ := mul_le_mul_of_nonneg_right size dpos.le
  have h₂ := mul_le_mul_of_nonneg_right highCap dpos.le
  nlinarith only [quota',highCap,hq,h₁,h₂]
end Graph189MinimumQuotas
end

section
open Finset SimpleGraph Graph189FiniteDomain
namespace Graph189CommonTerminal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem cut_bounds (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity)
    (cap : EvenBound G)
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {r : Band} (ok : valid r = true) (rs : r.s = S.card) (rk : r.k = G.secondSmallestDegree)
    (low : r.low ≤ Fintype.card V) :
    ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) ≤ r.cap ∧
    S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ∧
    (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V ∧
    r.low-r.s-1 ≤ ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) +
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have prodNat := sides.high_product hc smaller cap
  change X.card * Y.card ≤ X.card*k + S.card*(k*k) at prodNat
  have prod : (X.card : ℤ)*Y.card ≤ r.k*X.card+r.s*r.k*r.k := by
    rw [rs,rk]
    exact_mod_cast (show X.card*Y.card ≤ k*X.card+S.card*k*k by
      simpa only [Nat.mul_comm X.card k,Nat.mul_assoc] using prodNat)
  have head := Graph189MinimumQuotas.high_population_lower sides
  change (Fintype.card V : ℤ)-S.card-1 ≤ (X.card : ℤ)+Y.card at head
  have size : r.low-r.s-1 ≤ (X.card : ℤ)+Y.card := by omega
  have hxy : (X.card : ℤ) ≤ Y.card := by exact_mod_cast orient
  obtain ⟨small,big,_,_,_⟩ := Graph189ValidBand.consequences ok (Int.natCast_nonneg X.card) hxy size prod
  have bigNat : S.card*k < Y.card := by rw [rs,rk] at big; exact_mod_cast big
  have numeric := ok
  simp only [valid,decide_eq_true_eq] at numeric
  obtain ⟨hs,_,_,_,_,_,_,highOrder,_,_,_,_,_⟩ := numeric
  have order : (S.card+1)*k+S.card+1 < Fintype.card V := by
    rw [rs,rk] at highOrder
    rw [rs] at hs
    exact_mod_cast (show ((S.card : ℤ)+1)*(k:ℤ)+S.card+1 < Fintype.card V by dsimp only [k]; omega)
  exact ⟨small,bigNat,order,size⟩
theorem three_common (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (minimum : S.card = G.vertexConnectivity)
    (cap : EvenBound G)
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {r : Band} (ok : valid r = true) (rs : r.s = S.card) (rk : r.k = G.secondSmallestDegree)
    (low : r.low ≤ Fintype.card V) :
    3 ≤ (S.filter (fun i => ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let C := S.filter (fun i => ∀ a ∈ A, k ≤ G.degree a → G.Adj a i)
  let D := S.filter (fun i => ∃ a ∈ X, ¬G.Adj a i)
  change 3 ≤ C.card
  have cs : C ⊆ S := filter_subset _ _
  have diff : D = S \ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨si,a,ax,na⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨si,fun ci => na ((mem_filter.mp ci).2 a (mem_filter.mp ax).1 (mem_filter.mp ax).2)⟩
    · intro hi
      obtain ⟨si,nc⟩ := mem_sdiff.mp hi
      have fail : ¬∀ a ∈ A, k ≤ G.degree a → G.Adj a i := fun h => nc (mem_filter.mpr ⟨si,h⟩)
      push Not at fail
      obtain ⟨a,aa,ah,miss⟩ := fail
      exact mem_filter.mpr ⟨si,a,mem_filter.mpr ⟨aa,ah⟩,miss⟩
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  obtain ⟨small,bigNat,order,size⟩ := cut_bounds hc sides minimum cap orient ok rs rk low
  have hs : 5 ≤ r.s := (show 5 ≤ r.s ∧ _ by simpa only [valid,decide_eq_true_eq] using ok).1
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa [k,Nat.add_comm] using cap v
  have contacts {i : V} (hi : i ∈ S) : ∃ a ∈ A, k ≤ G.degree a ∧ G.Adj a i :=
    Graph189HighLabel.all_labels_in_order_range hc sides deletion smaller cap'
      (bigNat.trans_le (card_le_card (show Y ⊆ B from filter_subset _ _))) order hi
  by_contra! csmall
  rcases Graph189CutFamilies.singleton_or_two_missing hc sides smaller deletion cap bigNat order with singles | few
  · have residual (a : V) (aa : a ∈ A) (high : k ≤ G.degree a) :
        (Graph189PortLabels.support G S a \ C).card ≤ 1 := by
      have same : (Graph189PortLabels.support G S a \ C) =
          (Graph189PortLabels.support G S a).filter (fun i => ∃ y ∈ X, ¬G.Adj y i) := by
        ext i
        constructor
        · intro hi
          obtain ⟨supp,nc⟩ := mem_sdiff.mp hi
          have hd : i ∈ D := diff.symm ▸ mem_sdiff.mpr ⟨(mem_filter.mp supp).1,nc⟩
          exact mem_filter.mpr ⟨supp,(mem_filter.mp hd).2⟩
        · intro hi
          obtain ⟨supp,x,xx,nx⟩ := mem_filter.mp hi
          exact mem_sdiff.mpr ⟨supp,fun ci => nx ((mem_filter.mp ci).2 x (mem_filter.mp xx).1 (mem_filter.mp xx).2)⟩
      rw [same]
      exact singles a (mem_filter.mpr ⟨aa,high⟩)
    by_cases empty : C = ∅
    · apply Graph189MinimumQuotas.private_impossible hc sides smaller cap' (fun _ hi => contacts hi) _ ok rs rk small size
      intro a aa high
      simpa [empty] using residual a aa high
    · have cp := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      exact Graph189MinimumQuotas.small_common_impossible hc sides smaller cap' C cs (by omega)
        (fun i hi => contacts (mem_sdiff.mp hi).1)
        (fun a aa h i hi => (mem_filter.mp hi).2 a aa h) residual ok rs rk size
  · change D.card ≤ 2 at few
    have cd := card_sdiff_add_card_eq_card cs
    rw [← diff] at cd
    omega
end Graph189CommonTerminal
end

section
open SimpleGraph Finset
namespace Graph189MissingLabels
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {X S C : Finset V}
omit [DecidableRel G.Adj] in
theorem two_residual (xs : X.Nonempty) (each : ∀ i ∈ S, ∃ x ∈ X, G.Adj x i)
    (common : ∀ x ∈ X, ∀ i ∈ C, G.Adj x i)
    (notFull : ∀ x ∈ X, ¬∀ i ∈ S, G.Adj x i) : 2 ≤ (S \ C).card := by
  classical
  by_contra! small
  obtain ⟨x,hx⟩ := xs
  have missing := notFull x hx
  push Not at missing
  obtain ⟨i,hi,xi⟩ := missing
  have ic : i ∉ C := fun ci => xi (common x hx i ci)
  obtain ⟨y,hy,yi⟩ := each i hi
  have missing' := notFull y hy
  push Not at missing'
  obtain ⟨j,hj,yj⟩ := missing'
  have jc : j ∉ C := fun cj => yj (common y hy j cj)
  have eq : i = j := card_le_one_iff.mp (by omega : (S \ C).card ≤ 1)
    (mem_sdiff.mpr ⟨hi,ic⟩) (mem_sdiff.mpr ⟨hj,jc⟩)
  exact yj (eq ▸ yi)
theorem at_most_one {x : V} (common : ∀ i ∈ C, G.Adj x i)
    (notFull : ¬∀ i ∈ S, G.Adj x i) (small : (S \ C).card ≤ 2) :
    (Graph189PortLabels.support G S x \ C).card ≤ 1 := by
  classical
  push Not at notFull
  obtain ⟨i,hi,miss⟩ := notFull
  have ic : i ∉ C := fun h => miss (common i h)
  have sub : Graph189PortLabels.support G S x \ C ⊆ (S \ C).erase i := by
    intro j hj
    obtain ⟨js,nc⟩ := mem_sdiff.mp hj
    obtain ⟨sj,ed⟩ := mem_filter.mp js
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ ed),mem_sdiff.mpr ⟨sj,nc⟩⟩
  have h := card_le_card sub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hi,ic⟩)] at h
  omega
end Graph189MissingLabels
end

section
namespace Graph189CutPopulationOrder
theorem population_order {s k n x y : ℚ} (hs : 2 ≤ s) (hks : s ≤ k)
    (hsmall : k-s ≤ x) (hxy : x ≤ y) (ht : n ≤ x+y+s+1)
    (hp : x*y ≤ k*x+s*k*k) :
    (n-2*k-1)*(k-s) ≤ s*k*k := by
  have ha : 0 ≤ k-s := by linarith
  by_cases hy : k-s ≤ y-k
  · have hgap := mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr hy)
    have htotal := mul_le_mul_of_nonneg_right ht ha
    nlinarith only [hgap, htotal, hp]
  · have hl : n-2*k-1 ≤ 2*k := by linarith
    have hmul := mul_le_mul_of_nonneg_right hl ha
    have hss := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg k)
    have hsk := mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ k)
    nlinarith only [hmul,hss,hsk]
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
end Graph189CutPopulationOrder
end

section
namespace Graph189GraphPopulation
open SimpleGraph Finset Graph189CutSides
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem minimum_sides (room : G.vertexConnectivity < Fintype.card V-1) :
    ∃ A B S : Finset V, S.card=G.vertexConnectivity ∧ CutSides G A B S := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card=j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card=Fintype.card V-1)}
  have hn := Fintype.one_lt_card (α:=V)
  have eq : G.vertexConnectivity=sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V≤1)]
  let v : V := Classical.arbitrary V
  have hcard : (univ.erase v).card=Fintype.card V-1 := by rw [card_erase_of_mem (mem_univ v),card_univ]
  have inhabited : M.Nonempty := ⟨_,univ.erase v,hcard,Or.inr hcard⟩
  have chosen : G.vertexConnectivity∈M := by rw [eq]; exact Nat.sInf_mem inhabited
  obtain ⟨S,sz,bad|he⟩ := chosen
  · have survives : ∃ u, u ∉ S := by
      by_contra! h
      have all := Finset.eq_univ_iff_forall.mpr h
      rw [all,card_univ] at sz
      omega
    obtain ⟨A,B,sides⟩ := exists_cutSides_of_disconnected S survives bad
    exact ⟨A,B,S,sz,sides⟩
  · omega
theorem ordered_side {A B S : Finset V} (sides : CutSides G A B S) (hc : G.Connected)
    (cap : EvenBound G)
    (smallDeletion : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u∉T}).Connected)
    (highDeg : ∀ v, S.card < G.degree v) (hs : 2 ≤ S.card) (hsk : S.card ≤ G.secondSmallestDegree)
    (orientation : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let k : ℤ := G.secondSmallestDegree
    let s : ℤ := S.card
    ((Fintype.card V : ℤ)-2*k-1)*(k-s) ≤ s*k*k := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let L := univ.filter (fun v => G.degree v < k)
  have few : L.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    obtain h|h := degree_pair (G:=G) u v ne
    · exact (not_lt_of_ge h) (mem_filter.mp hu).2
    · exact (not_lt_of_ge h) (mem_filter.mp hv).2
  have cover : univ ⊆ ((S∪X)∪Y)∪L := by
    intro v _
    by_cases h : k ≤ G.degree v
    · rcases sides.cover v with ha|hb|hs'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hs'))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge h⟩)
  have cnt := card_le_card cover
  rw [card_univ] at cnt
  have h₁ := card_union_le S X
  have h₂ := card_union_le (S∪X) Y
  have h₃ := card_union_le ((S∪X)∪Y) L
  have total : Fintype.card V ≤ X.card+Y.card+S.card+1 := by omega
  obtain ⟨a,ha,hka⟩ : ∃ a∈A, k ≤ G.degree a := by
    obtain ⟨a,ha⟩ := sides.left_nonempty
    by_cases h : k ≤ G.degree a
    · exact ⟨a,ha,h⟩
    have nb : ∃ b∈G.neighborFinset a, b∉S := by
      by_contra! hnb
      have hh := card_le_card (show G.neighborFinset a ⊆ S from fun v hv => hnb v hv)
      rw [G.card_neighborFinset_eq_degree] at hh
      exact (not_le_of_gt (highDeg a)) hh
    obtain ⟨b,hb,hsb⟩ := nb
    have adj := (G.mem_neighborFinset a b).mp hb
    rcases sides.cover b with hA|hB|hS
    · exact ⟨b,hA,(degree_pair (G:=G) a b adj.ne).resolve_left h⟩
    · exact (sides.no_cross a ha b hB adj).elim
    · exact (hsb hS).elim
  have dis : Disjoint (G.neighborFinset a) Y := by
    apply Finset.disjoint_left.mpr
    intro b hab hb
    exact sides.no_cross a ha b (mem_filter.mp hb).1 ((G.mem_neighborFinset a b).mp hab)
  have haY : a∉Y := fun h => Finset.disjoint_left.mp sides.apart ha (mem_filter.mp h).1
  have no : a∉ G.neighborFinset a∪Y := by simp [haY]
  have row := card_le_card (subset_univ (insert a (G.neighborFinset a∪Y)))
  rw [card_insert_of_notMem no,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,card_univ] at row
  have lower : k ≤ X.card+S.card := by omega
  have prod := sides.high_product hc smallDeletion cap
  change X.card*Y.card ≤ X.card*k+S.card*(k*k) at prod
  change X.card ≤ Y.card at orientation
  have q := Graph189CutPopulationOrder.population_order
    (s:=(S.card:ℚ)) (k:=(k:ℚ)) (n:=(Fintype.card V:ℚ)) (x:=(X.card:ℚ)) (y:=(Y.card:ℚ))
    (by exact_mod_cast hs) (by exact_mod_cast hsk)
    (by
      have hh : (k:ℚ)≤(X.card:ℚ)+S.card := by exact_mod_cast lower
      linarith)
    (by exact_mod_cast orientation) (by exact_mod_cast total)
    (by
      have hh : (X.card:ℚ)*Y.card≤(X.card:ℚ)*k+(S.card:ℚ)*(k*k) := by exact_mod_cast prod
      nlinarith only [hh])
  change ((Fintype.card V:ℤ)-2*(k:ℤ)-1)*((k:ℤ)-S.card)≤(S.card:ℤ)*k*k
  have reflect {a b : ℤ} (h : (a:ℚ)≤(b:ℚ)) : a ≤ b := by exact_mod_cast h
  apply reflect
  push_cast
  exact q
theorem actual_order_upper (hc : G.Connected) (cap : EvenBound G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 3*G.vertexConnectivity < G.secondSmallestDegree)
    (room : G.vertexConnectivity < Fintype.card V-1) :
    let k : ℤ := G.secondSmallestDegree
    let s : ℤ := G.vertexConnectivity
    ((Fintype.card V:ℤ)-2*k-1)*(k-s) ≤ s*k*k := by
  classical
  let k := G.secondSmallestDegree
  let s := G.vertexConnectivity
  by_cases hz : ∃ z, G.degree z ≤ s
  · obtain ⟨z,hz⟩ := hz
    have c (a : V) : G.distEven a ≤ k+1 := by simpa only [k,Nat.add_comm 1] using cap a
    have d2 : 2*G.degree z ≤ k+1 := by change 3*s < k at hk; omega
    have row := Graph189LayerCutoff.order_of_small_degree G hc z k c d2
    have prod := Nat.mul_le_mul hz (Nat.sub_le (k+1) (G.degree z))
    have coarse : Fintype.card V≤1+s+k+s*(k+1) := by omega
    change 3*s < k at hk
    have upper : Fintype.card V≤(s+2)*k+1 := by nlinarith only [coarse,hk]
    have uu : (Fintype.card V:ℤ)≤((s:ℤ)+2)*k+1 := by exact_mod_cast upper
    have hh : (Fintype.card V:ℤ)-2*k-1≤(s:ℤ)*k := by nlinarith only [uu]
    have hsk : (s:ℤ) ≤ k := by exact_mod_cast (show s ≤ k by omega)
    have m := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hsk)
    have p := mul_nonneg (sq_nonneg (s:ℤ)) (show (0:ℤ) ≤ k by positivity)
    change ((Fintype.card V:ℤ)-2*k-1)*((k:ℤ)-s)≤(s:ℤ)*k*k
    nlinarith only [m,p]
  · push Not at hz
    obtain ⟨A,B,S,sz,sides⟩ := minimum_sides room
    have smaller (T : Finset V) (ht : T.card < S.card) :
        (G.induce {u : V | u∉T}).Connected := connected_after_smaller_deletion T (by omega)
    have high (v : V) : S.card < G.degree v := by simpa only [sz] using hz v
    have h2 : 2 ≤ S.card := by omega
    have hsk : S.card ≤ G.secondSmallestDegree := by omega
    let H (v : V) := G.secondSmallestDegree ≤ G.degree v
    rcases le_total (A.filter H).card (B.filter H).card with h|h
    · simpa only [sz] using ordered_side sides hc cap smaller high h2 hsk h
    · simpa only [sz] using ordered_side sides.swap hc cap smaller high h2 hsk h
end Graph189GraphPopulation
end

section
namespace Graph189ResidualDoubleCharge
open Finset
variable {I V : Type*}
open scoped Classical in
theorem budget (C D : Finset I) (Y : Finset V)
    (rep near : I → V → Prop) {k : ℕ}
    (pay : ∀ y ∈ Y, (∃ i ∈ D, rep i y) ∨
      2 ≤ (C.filter (fun i => near i y)).card + (D.filter (fun i => near i y)).card)
    (rcap : ∀ i ∈ D, (Y.filter (rep i)).card ≤ k)
    (ccap : ∀ i ∈ C, (Y.filter (near i)).card ≤ k) :
    2*Y.card ≤ (2*D.card+C.card)*k + ∑ i ∈ D, (Y.filter (near i)).card := by
  classical
  have swap (R : Finset I) (p : I → V → Prop) :
      (∑ y ∈ Y, (R.filter fun i => p i y).card) =
      ∑ i ∈ R, (Y.filter fun y => p i y).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have point (y : V) (hy : y ∈ Y) :
      2 ≤ 2*(D.filter (fun i => rep i y)).card+
        ((C.filter (fun i => near i y)).card+(D.filter (fun i => near i y)).card) := by
    rcases pay y hy with ⟨i,hi,hit⟩ | bound
    · have pos : 0 < (D.filter (fun j => rep j y)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hit⟩⟩
      omega
    · omega
  have total := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,← Finset.mul_sum,
    swap D rep,swap C near,swap D near] at total
  have r := Finset.sum_le_sum rcap
  have c := Finset.sum_le_sum ccap
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at r c
  nlinarith only [total,r,c]
theorem within_cut (c d k x y : ℕ) (core : 3 ≤ c) (degree : 2*d ≤ k)
    (smaller : x ≤ k) (bound : 2*y ≤ (2*d+c)*k+x+d*(c+1)) :
    y ≤ (c+d)*k := by
  have h₁ := Nat.mul_le_mul_left (c-1) degree
  have h₂ := Nat.mul_le_mul_left d (show c+1 ≤ 2*(c-1) by omega)
  have h₃ : c-1+1 = c := by omega
  have h₄ := congrArg (fun t : ℕ => t*k) h₃
  have h₅ := congrArg (fun t : ℕ => t*d) h₃
  nlinarith only [h₁,h₂,h₄,h₅,smaller,bound]
end Graph189ResidualDoubleCharge
end

section
namespace Graph189PrivatePredecessor
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B S : Finset V}
variable [DecidableRel G.Adj]
theorem high_private [Nontrivial V] (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G)
    {i y : V} (_hi : i ∈ S) (hy : y ∈ B) (iy : G.dist i y = 2)
    (nonport : ∀ j ∈ S, ¬ G.Adj y j)
    (sole : ∀ j ∈ S, G.dist j y = 2 → j = i) :
    ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧ G.Adj y b ∧ G.Adj i b ∧
      ∀ j ∈ S, G.Adj j b → j = i := by
  classical
  have iyne : i ≠ y := by intro h; simp [h] at iy
  have iyadj : ¬ G.Adj i y := fun g => by have := dist_eq_one_iff_adj.mpr g; omega
  have info {u : V} (_iu : G.Adj i u) (yu : G.Adj y u) :
      u ∈ B ∧ ∀ j ∈ S, G.Adj j u → j = i := by
    have ub : u ∈ B := by
      rcases sides.cover u with ha | hb | hs
      · exact (sides.no_cross u ha y hy yu.symm).elim
      · exact hb
      · exact (nonport u hs yu).elim
    refine ⟨ub,?_⟩
    intro j hj edge
    have jny : j ≠ y := by
      intro eq
      exact disjoint_left.mp sides.right_cut hy (eq ▸ hj)
    have h1 := hc.one_lt_dist_of_ne_of_not_adj jny (fun g => nonport j hj g.symm)
    have h2 := hc.dist_triangle (u := j) (v := u) (w := y)
    rw [dist_eq_one_iff_adj.mpr edge, dist_eq_one_iff_adj.mpr yu.symm] at h2
    exact sole j hj (by omega)
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i y
  let b := p.getVert 1
  have ib : G.Adj i b := dist_eq_one_iff_adj.mp (by
    simpa [b] using geodesic hc p hp 0 1 (by decide) (by omega))
  have yb : G.Adj y b := Adj.symm (dist_eq_one_iff_adj.mp (by
    have hh := geodesic hc p hp 1 p.length (by omega) le_rfl
    rw [Walk.getVert_length] at hh
    simpa [b,hp,iy] using hh))
  by_cases hb : G.secondSmallestDegree ≤ G.degree b
  · exact ⟨b,(info ib yb).1,hb,yb,ib,(info ib yb).2⟩
  have hh (a : V) (ne : a ≠ b) : G.secondSmallestDegree ≤ G.degree a := by
    rcases degree_pair (G := G) a b ne with h | h
    · exact h
    · exact (hb h).elim
  obtain ⟨u,ne,iu,yu⟩ := Graph189HighPredecessor.another_common iyne iyadj ib.symm yb.symm
    (cap b) (hh i ib.ne) (hh y yb.ne) (lt_of_not_ge hb)
  exact ⟨u,(info iu yu).1,hh u ne,yu,iu,(info iu yu).2⟩
omit [DecidableRel G.Adj] in
theorem nonport_full_neighbor (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) {a z : V} (ha : a ∈ A) (hz : z ∈ A)
    (az : G.Adj z a) (full : ∀ i ∈ S, G.Adj a i) (missing : ∀ i ∈ S, ¬ G.Adj z i) :
    B.card ≤ 2*k := by
  classical
  let R : Finset V := {a}
  have rc : R.card = 1 := card_singleton a
  have bnd := Graph189SeparatorCover.of_walk_separator hc z B S R
    (disjoint_left.mp sides.apart hz)
    (fun b hb => by have : b = a := mem_singleton.mp hb; exact this ▸ disjoint_left.mp sides.apart ha)
    (fun b hb => by have : b = a := mem_singleton.mp hb; exact this ▸ az)
    (fun b hb path => sides.meets hz hb path) (k := k) (cap := cap)
  rw [rc] at bnd
  apply bnd
  intro i hi
  refine ⟨a,mem_singleton_self a,?_⟩
  have zni : z ≠ i := fun eq => disjoint_left.mp sides.left_cut hz (eq ▸ hi)
  have h1 := hc.one_lt_dist_of_ne_of_not_adj zni (missing i hi)
  have h2 := hc.dist_triangle (u := z) (v := a) (w := i)
  rw [dist_eq_one_iff_adj.mpr az,dist_eq_one_iff_adj.mpr (full i hi)] at h2
  rw [dist_eq_one_iff_adj.mpr (full i hi)]
  omega
end Graph189PrivatePredecessor
end

section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem even_row {k : ℕ} (Y : Finset V) {a : V} (out : a ∉ Y)
    (cap : G.distEven a ≤ k+1) : (Y.filter fun y => Even (G.dist a y)).card ≤ k := by
  classical
  let E := univ.filter fun y => Even (G.dist a y)
  have self : a ∈ E := by simp [E]
  have sub : (Y.filter fun y => Even (G.dist a y)) ⊆ E.erase a := by
    intro y hy
    obtain ⟨ym,h⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => out (e ▸ ym),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have h := card_le_card sub
  have e := card_erase_add_one self
  change E.card ≤ k+1 at cap
  omega
theorem double_cover (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cs : C ⊆ S) (two : 2 ≤ (S \ C).card)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (absent : ¬ ∃ i ∈ C, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i}) :
    let Y := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
    2*Y.card ≤ (2*(S \ C).card+C.card)*G.secondSmallestDegree +
      ∑ i ∈ S \ C, (Y.filter (fun y => G.dist i y = 2)).card := by
  classical
  let k := G.secondSmallestDegree
  let D := S \ C
  let Y := B.filter fun y => k ≤ G.degree y
  have ys : Y ⊆ B := filter_subset _ _
  have ds : D ⊆ S := sdiff_subset
  have has : D.Nonempty := card_pos.mp (by change 0 < (S \ C).card; omega)
  have get (i : V) : ∃ a, i ∈ D → a ∈ A ∧ k ≤ G.degree a ∧ G.Adj a i := by
    by_cases hi : i ∈ D
    · obtain ⟨a,ha,hk,ai⟩ := contacts i hi
      exact ⟨a,fun _ => ⟨ha,hk,ai⟩⟩
    · exact ⟨Classical.arbitrary V,fun h => (hi h).elim⟩
  choose f hf using get
  have label {i j : V} (hi : i ∈ D) (hj : j ∈ S) (edge : G.Adj (f i) j) :
      j ∈ C ∨ j = i := by
    by_cases jc : j ∈ C
    · exact Or.inl jc
    obtain ⟨ha,hh,ai⟩ := hf i hi
    exact Or.inr (card_le_one_iff.mp (single (f i) ha hh)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,edge⟩,jc⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ds hi,ai⟩,(mem_sdiff.mp hi).2⟩))
  have diam {i y : V} (hi : i ∈ D) (hy : y ∈ Y) : G.dist (f i) y ≤ 4 := by
    have cf (x : V) : G.distEven x ≤ 1+k := by simpa only [Nat.add_comm 1] using cap x
    have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := f i) (v := y)).trans
      (diameter_le_five hc cf)
    by_contra! h'
    have five := five_endpoints hc cap (f i) y (by omega)
    exact five.elim (not_lt_of_ge (hf i hi).2.1) (not_lt_of_ge (mem_filter.mp hy).2)
  let near (i y : V) := G.dist i y = 2
  let rep (i y : V) := Even (G.dist (f i) y)
  have pay (y : V) (hy : y ∈ Y) : (∃ i ∈ D, rep i y) ∨
      2 ≤ (C.filter (fun i => near i y)).card+(D.filter (fun i => near i y)).card := by
    by_cases hit : ∃ i ∈ D, rep i y
    · exact Or.inl hit
    right
    by_contra! small
    let N := S.filter (fun i => near i y)
    have split : (D.filter (fun i => near i y)) ∪ (C.filter (fun i => near i y)) = N := by
      ext j
      simp only [N,D,mem_union,mem_filter,mem_sdiff]
      exact ⟨fun h => h.elim (fun z => ⟨z.1.1,z.2⟩) (fun z => ⟨cs z.1,z.2⟩),
        fun h => by by_cases w : j ∈ C
                    · exact Or.inr ⟨w,h.2⟩
                    · exact Or.inl ⟨⟨h.1,w⟩,h.2⟩⟩
    have dis : Disjoint (D.filter (fun i => near i y)) (C.filter (fun i => near i y)) := by
      apply Finset.disjoint_left.mpr
      intro j jd jc
      exact (mem_sdiff.mp (mem_filter.mp jd).1).2 (mem_filter.mp jc).1
    have size := congrArg Finset.card split
    rw [card_union_of_disjoint dis] at size
    have few : N.card ≤ 1 := by omega
    have np (j : V) (hj : j ∈ S) : ¬ G.Adj y j := by
      intro yj
      have seen {i : V} (hi : i ∈ D) (touch : G.Adj (f i) j) : False := by
        have de := Graph189PortDifference.cross_two hc sides (hf i hi).1 (ys hy) touch yj.symm
        exact hit ⟨i,hi,by simp [rep,de]⟩
      by_cases jc : j ∈ C
      · obtain ⟨i,hi⟩ := has
        exact seen hi (common (f i) (hf i hi).1 (hf i hi).2.1 j jc)
      · have ji : j ∈ D := mem_sdiff.mpr ⟨hj,jc⟩
        exact seen ji (hf j ji).2.2
    have none (j : V) (jc : j ∈ C) : ¬ near j y := by
      intro jn
      have only (a : V) (ha : a ∈ S) (ay : G.dist a y = 2) : a = j :=
        card_le_one_iff.mp few (mem_filter.mpr ⟨ha,ay⟩) (mem_filter.mpr ⟨cs jc,jn⟩)
      obtain ⟨b,hb,bh,_,jb,unique⟩ := Graph189PrivatePredecessor.high_private hc sides cap
        (cs jc) (ys hy) jn np only
      apply absent
      refine ⟨j,jc,b,hb,bh,?_⟩
      ext a
      constructor
      · intro hm
        obtain ⟨as,ba⟩ := mem_filter.mp hm
        exact mem_singleton.mpr (unique a as ba.symm)
      · intro hm
        obtain rfl := mem_singleton.mp hm
        exact mem_filter.mpr ⟨cs jc,jb.symm⟩
    have missed : ∃ i ∈ D, ¬ near i y := by
      by_contra! all
      have sub : D ⊆ N := fun i hi => mem_filter.mpr ⟨ds hi,all i hi⟩
      have h := (card_le_card sub).trans few
      change (S \ C).card ≤ 1 at h
      omega
    obtain ⟨i,hi,ny⟩ := missed
    have odd : ¬ Even (G.dist (f i) y) := fun h => hit ⟨i,hi,h⟩
    obtain ⟨j,hj,aj,jy⟩ := Graph189CoSingleton.odd_to_nonport hc sides (hf i hi).1 (ys hy)
      (fun a ha h => np a ha h.symm) (diam hi hy) odd
    rcases label hi hj aj with jc | rfl
    · exact none j jc jy
    · exact ny jy
  have rcap (i : V) (hi : i ∈ D) : (Y.filter (rep i)).card ≤ k :=
    even_row Y (fun hy => disjoint_left.mp sides.apart (hf i hi).1 (ys hy)) (cap _)
  have ccap (i : V) (hi : i ∈ C) : (Y.filter (near i)).card ≤ k := by
    have sub : Y.filter (near i) ⊆ Y.filter (fun y => Even (G.dist i y)) := by
      intro y hy
      obtain ⟨hy,n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,by change G.dist i y = 2 at n; simp [n]⟩
    exact (card_le_card sub).trans (even_row Y (fun hy => disjoint_left.mp sides.right_cut
      (ys hy) (cs hi)) (cap _))
  have result := Graph189ResidualDoubleCharge.budget C D Y rep near (k := k)
    (fun y hy => by convert! pay y hy using 4 <;> congr)
    (fun i hi => by convert! rcap i hi using 3)
    (fun i hi => by convert! ccap i hi using 3)
  convert! result using 4
  congr
end Graph189ResidualPrivatePort
end

section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem absent_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cs : C ⊆ S) (two : 2 ≤ (S \ C).card)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (absent : ¬ ∃ i ∈ C, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i}) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    2*Y.card ≤ (2*(S \ C).card+C.card)*G.secondSmallestDegree+X.card+
      (S \ C).card*(C.card+1) := by
  classical
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Z (i : V) := Y.filter (fun v => G.dist i v = 2)
  have debit := Graph189PrivateQuota.residual_even_windows hc sides C cap contacts single Z
    (fun _ _ _ hy => (mem_filter.mp (mem_filter.mp hy).1).1)
    (fun _ _ _ hy => (mem_filter.mp hy).2)
  have covered := double_cover hc sides C cs two cap contacts common single absent
  change 2*Y.card ≤ _ + ∑ i ∈ S \ C, (Z i).card at covered
  have total := Nat.add_le_add_left debit ((2*(S \ C).card+C.card)*G.secondSmallestDegree)
  exact covered.trans (by simpa only [Nat.add_assoc] using total)
theorem private_exists (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (C : Finset V) (cs : C ⊆ S) (three : 3 ≤ C.card) (two : 2 ≤ (S \ C).card)
    (degree : 2*(S \ C).card ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (big : S.card*G.secondSmallestDegree <
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    ∃ i ∈ C, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧ S.filter (G.Adj b) = {i} := by
  classical
  by_contra absent
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb,bi⟩ := (sides.contacts_of_minimum smaller (cs hi)).2
  have xcap := Graph189PortDifference.common_label_capacity hc sides (X := X)
    (filter_subset _ _) (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i hi) hb bi cap
  have bound := absent_bound hc sides C cs two cap contacts common single absent
  have total := Graph189ResidualDoubleCharge.within_cut C.card (S \ C).card
    G.secondSmallestDegree X.card Y.card three degree xcap bound
  have part := card_sdiff_add_card_eq_card cs
  have eq : C.card+(S \ C).card=S.card := by omega
  rw [eq] at total
  exact (not_lt_of_ge total) big
end Graph189ResidualPrivatePort
end

section
namespace Graph189CutSides
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem cut_disconnected (sides : CutSides G A B S) :
    ¬ (G.induce {u : V | u ∉ S}).Connected := by
  classical
  intro conn
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let rest : Set V := {v | v ∉ S}
  have xs : x ∈ rest := fun h => disjoint_left.mp sides.left_cut hx h
  have ys : y ∈ rest := fun h => disjoint_left.mp sides.right_cut hy h
  obtain ⟨p⟩ := conn (⟨x,xs⟩ : rest) (⟨y,ys⟩ : rest)
  obtain ⟨u,v,hu,hv,step,_⟩ := walk_exits (G := G.induce rest)
    (fun z : rest => z.val ∈ A) p hx (fun h => disjoint_left.mp sides.apart h hy)
  rcases sides.cover v.val with ha | hb | hs
  · exact hv ha
  · exact sides.no_cross u.val hu v.val hb step
  · exact v.property hs
theorem two_steps {v x y : V} (vx : G.Adj v x) (xy : G.Adj x y)
    (ne : v ≠ y) (miss : ¬ G.Adj v y) : G.dist v y = 2 := by
  let walk : G.Walk v y := .cons vx (.cons xy .nil)
  have lower := walk.reachable.one_lt_dist_of_ne_of_not_adj ne miss
  have upper : G.dist v y ≤ 2 := G.dist_le walk
  omega
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
namespace CutSides
theorem private_port_recut (sides : CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} {v i : V} (hv : v ∈ B) (support : S.filter (G.Adj v) = {i})
    (quota : G.distEven v ≤ 1+k)
    (many : k+1 ≤ S.card+(A ∩ G.neighborFinset i).card) :
    ∃ W F T : Finset V, CutSides G W F T ∧ T.card = S.card ∧
      W = insert v (B ∩ G.neighborFinset v) ∧ W.card = G.degree v ∧ A ⊆ F ∧
      v ∈ W ∧ T.filter (G.Adj v) = {i} := by
  classical
  let N := G.neighborFinset v
  let D := univ.filter fun y => G.dist v y = 2
  let W := insert v (N.erase i)
  let T := insert i (D \ A)
  let F := univ \ (W ∪ T)
  have vi' : i ∈ S.filter (G.Adj v) := by rw [support]; simp
  obtain ⟨hi,vi⟩ := mem_filter.mp vi'
  have only {y : V} (ys : y ∈ S) (vy : G.Adj v y) : y = i := by
    have yi : y ∈ S.filter (G.Adj v) := mem_filter.mpr ⟨ys,vy⟩
    simpa only [support,mem_singleton] using yi
  have ib : i ∉ B := fun h => disjoint_left.mp sides.right_cut h hi
  have ia : i ∉ A := fun h => disjoint_left.mp sides.left_cut h hi
  have bneigh : N.erase i = B ∩ G.neighborFinset v := by
    ext y
    constructor
    · intro h
      obtain ⟨ne,hy⟩ := mem_erase.mp h
      have vy := (G.mem_neighborFinset _ _).mp hy
      refine mem_inter.mpr ⟨?_,hy⟩
      rcases sides.cover y with ha | hb | hs
      · exact (sides.no_cross y ha v hv vy.symm).elim
      · exact hb
      · exact (ne (only hs vy)).elim
    · intro h
      obtain ⟨yb,vy⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun e => ib (e ▸ yb),vy⟩
  have wsub : W ⊆ B := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hn
    · exact hv
    · exact (mem_inter.mp (bneigh ▸ hn)).1
  have vw : v ∈ W := mem_insert_self _ _
  have iw : i ∉ W := fun h => ib (wsub h)
  have iN : i ∈ N := (G.mem_neighborFinset _ _).mpr vi
  have vN : v ∉ N.erase i := fun h => G.loopless.irrefl v
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have wcard : W.card = G.degree v := by
    change (insert v (N.erase i)).card = _
    rw [card_insert_of_notMem vN,card_erase_add_one iN,G.card_neighborFinset_eq_degree]
  have dcap : D.card ≤ k := by
    have outside : v ∉ D := by simp [D]
    have sub : insert v D ⊆ univ.filter fun y => Even (G.dist v y) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem outside] at count
    change _ ≤ G.distEven v at count
    omega
  have cross : A ∩ G.neighborFinset i ⊆ D ∩ A := by
    intro y hy
    obtain ⟨ya,iy⟩ := mem_inter.mp hy
    have ne : v ≠ y := fun e => disjoint_left.mp sides.apart ya (e ▸ hv)
    have miss : ¬ G.Adj v y := fun h => sides.no_cross y ya v hv h.symm
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      two_steps vi ((G.mem_neighborFinset _ _).mp iy) ne miss⟩,ya⟩
  have tsmall : T.card ≤ S.card := by
    have h := card_sdiff_add_card_inter D A
    have sub := card_le_card cross
    have tot : T.card ≤ (D \ A).card+1 := card_insert_le _ _
    omega
  have wt : Disjoint W T := by
    refine disjoint_left.mpr ?_
    intro y wy ty
    rcases mem_insert.mp ty with rfl | dy
    · exact iw wy
    · have dist : G.dist v y = 2 := (mem_filter.mp (mem_sdiff.mp dy).1).2
      rcases mem_insert.mp wy with rfl | ny
      · simp at dist
      · have e := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp ny).2)
        omega
  have af : A ⊆ F := by
    intro y ya
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp h with wy | ty
    · exact disjoint_left.mp sides.apart ya (wsub wy)
    · rcases mem_insert.mp ty with rfl | dy
      · exact ia ya
      · exact (mem_sdiff.mp dy).2 ya
  have cut : CutSides G W F T := by
    refine ⟨⟨v,vw⟩,sides.left_nonempty.mono af,?_,wt,?_,?_,?_⟩
    · exact disjoint_left.mpr fun y wy fy => (mem_sdiff.mp fy).2 (mem_union_left _ wy)
    · exact disjoint_left.mpr fun y fy ty => (mem_sdiff.mp fy).2 (mem_union_right _ ty)
    · intro y
      by_cases h : y ∈ W ∪ T
      · exact (mem_union.mp h).imp_right Or.inr
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    · intro x wx y fy xy
      have outside := (mem_sdiff.mp fy).2
      have nw : y ∉ W := fun h => outside (mem_union_left _ h)
      have nt : y ∉ T := fun h => outside (mem_union_right _ h)
      have yi : y ≠ i := fun e => nt (e ▸ mem_insert_self _ _)
      have vy : ¬ G.Adj v y := fun h =>
        nw (mem_insert_of_mem (mem_erase.mpr ⟨yi,(G.mem_neighborFinset _ _).mpr h⟩))
      rcases mem_insert.mp wx with rfl | nx
      · exact vy xy
      · have vx := (G.mem_neighborFinset _ _).mp (mem_erase.mp nx).2
        have ya : y ∉ A := fun h => sides.no_cross y h x
          (wsub (mem_insert_of_mem nx)) xy.symm
        exact nt (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,two_steps vx xy (fun e => nw (e ▸ vw)) vy⟩,ya⟩))
  have eq : T.card = S.card := by
    by_contra h
    exact cut_disconnected cut (smaller T (by omega))
  have new_support : T.filter (G.Adj v) = {i} := by
    ext y
    constructor
    · intro h
      obtain ⟨ty,vy⟩ := mem_filter.mp h
      rcases mem_insert.mp ty with e | dy
      · exact mem_singleton.mpr e
      · have d : G.dist v y = 2 := (mem_filter.mp (mem_sdiff.mp dy).1).2
        have d' := dist_eq_one_iff_adj.mpr vy
        omega
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_insert_self _ _,vi⟩
  exact ⟨W,F,T,cut,eq,congrArg (insert v) bneigh,wcard,af,vw,new_support⟩
theorem high_orientation [Nontrivial V] (sides : CutSides G A B S)
    (room : 2*A.card+S.card+1 ≤ Fintype.card V) :
    (A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card ≤
      (B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card := by
  classical
  let Y := B.filter fun y => G.secondSmallestDegree ≤ G.degree y
  let L := B.filter fun y => G.degree y < G.secondSmallestDegree
  have few : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G := G) a b ne with h | h
    · exact (not_lt_of_ge h) (mem_filter.mp ha).2
    · exact (not_lt_of_ge h) (mem_filter.mp hb).2
  have all : univ ⊆ (A ∪ S) ∪ (Y ∪ L) := by
    intro y _
    rcases sides.cover y with ha | hb | hs
    · exact mem_union_left _ (mem_union_left _ ha)
    · by_cases hh : G.secondSmallestDegree ≤ G.degree y
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hb,hh⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hb,lt_of_not_ge hh⟩))
    · exact mem_union_left _ (mem_union_right _ hs)
  have pop := card_le_card all
  rw [card_univ] at pop
  have := card_union_le A S
  have := card_union_le Y L
  have := card_union_le (A ∪ S) (Y ∪ L)
  have := card_filter_le A (fun y => G.secondSmallestDegree ≤ G.degree y)
  change _ ≤ Y.card
  omega
theorem no_high_private_at_large_label [Nontrivial V] (sides : CutSides G A B S)
    (hc : G.Connected) (cap : EvenBound G)
    (minimum : S.card = G.vertexConnectivity)
    (order : 6*G.secondSmallestDegree+S.card+1 ≤ Fintype.card V)
    (uniform : ∀ W F T : Finset V, CutSides G W F T → T.card = G.vertexConnectivity →
      (W.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card ≤
      (F.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card →
      ∀ y ∈ W, G.secondSmallestDegree ≤ G.degree y → 2 ≤ (T.filter (G.Adj y)).card)
    {v i : V} (hv : v ∈ B) (high : G.secondSmallestDegree ≤ G.degree v)
    (support : S.filter (G.Adj v) = {i})
    (many : G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset i).card) : False := by
  classical
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    connected_after_smaller_deletion (G := G) T (lt.trans_eq minimum)
  obtain ⟨W,F,T,cut,sz,_,wc,_,vw,new_support⟩ :=
    sides.private_port_recut smaller hv support (cap v) many
  have deg := (G.degree_le_maxDegree v).trans
    (Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc cap)
  have orient := cut.high_orientation (by omega)
  have two := uniform W F T cut (sz.trans minimum) orient v vw high
  simp [new_support] at two
end CutSides
end Graph189CutSides
end

section
namespace Graph189CutSides
open SimpleGraph Finset Graph189FiniteDomain
theorem valid_recut_order {r : Band} (ok : valid r = true) : 6*r.k+r.s+1 ≤ r.low := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨hs,hk,_,_,_,_,_,hn,_⟩ := ok
  have excess := mul_nonneg (show 0 ≤ r.s-5 by omega) (show 0 ≤ r.k by omega)
  nlinarith only [excess,hn,hs]
namespace CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem private_port_terminal_band (sides : CutSides G A B S) (hc : G.Connected)
    (cap : EvenBound G)
    (minimum : S.card = G.vertexConnectivity) {r : Band} (ok : valid r = true)
    (rs : r.s = (S.card : ℤ)) (rk : r.k = (G.secondSmallestDegree : ℤ))
    (order : r.low ≤ (Fintype.card V : ℤ))
    (uniform : ∀ W F T : Finset V, CutSides G W F T → T.card = G.vertexConnectivity →
      (W.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card ≤
      (F.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card →
      ∀ y ∈ W, G.secondSmallestDegree ≤ G.degree y → 2 ≤ (T.filter (G.Adj y)).card)
    {v i : V} (hv : v ∈ B) (high : G.secondSmallestDegree ≤ G.degree v)
    (support : S.filter (G.Adj v) = {i})
    (many : G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset i).card) : False := by
  have bound := (valid_recut_order ok).trans order
  rw [rs,rk] at bound
  exact sides.no_high_private_at_large_label hc cap minimum (by exact_mod_cast bound)
    uniform hv high support many
omit [Nontrivial V] in
theorem common_label_contacts {i : V}
    (common : ∀ y ∈ A, G.secondSmallestDegree ≤ G.degree y → G.Adj y i)
    (pop : G.secondSmallestDegree + 1 ≤ S.card+
      (A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card) :
    G.secondSmallestDegree + 1 ≤ S.card+(A ∩ G.neighborFinset i).card := by
  have incl : A.filter (fun y => G.secondSmallestDegree ≤ G.degree y) ⊆
      A ∩ G.neighborFinset i := by
    intro y hy
    obtain ⟨ha,hh⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨ha,(G.mem_neighborFinset _ _).mpr (common y ha hh).symm⟩
  exact pop.trans (Nat.add_le_add_left (card_le_card incl) _)
end CutSides
end Graph189CutSides
end

section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph Graph189FiniteDomain
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem missing_label_population (sides : Graph189CutSides.CutSides G A B S)
    {a i : V} (ha : a ∈ A) (hh : G.secondSmallestDegree ≤ G.degree a)
    (hi : i ∈ S) (miss : ¬ G.Adj a i) :
    G.secondSmallestDegree+1 ≤ S.card+(A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card := by
  classical
  let X := A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
  let L := A.filter (fun y => ¬ G.secondSmallestDegree ≤ G.degree y)
  have lows : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra neq
    exact (degree_pair (G := G) u v neq).elim (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have parts : X.card+L.card=A.card :=
    A.card_filter_add_card_filter_not (fun y => G.secondSmallestDegree ≤ G.degree y)
  have sub : G.neighborFinset a ⊆ A.erase a ∪ S.erase i := by
    intro y hy
    have ay := (G.mem_neighborFinset _ _).mp hy
    rcases sides.cover y with ya | yb | ys
    · exact mem_union_left _ (mem_erase.mpr ⟨ay.ne.symm,ya⟩)
    · exact (sides.no_cross a ha y yb ay).elim
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => miss (e ▸ ay),ys⟩)
  have degree := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at degree
  have := card_erase_add_one ha
  have := card_erase_add_one hi
  change _ ≤ S.card+X.card
  omega
theorem terminal_of_missing_label (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBound G)
    (minimum : S.card = G.vertexConnectivity) {r : Band} (ok : valid r = true)
    (rs : r.s = (S.card : ℤ)) (rk : r.k = (G.secondSmallestDegree : ℤ))
    (order : r.low ≤ (Fintype.card V : ℤ))
    (C : Finset V) (cs : C ⊆ S) (three : 3 ≤ C.card) (two : 2 ≤ (S \ C).card)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (missing : ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ ∃ j ∈ S, ¬ G.Adj a j)
    (big : S.card*G.secondSmallestDegree <
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (uniform : ∀ W F T : Finset V, Graph189CutSides.CutSides G W F T → T.card = G.vertexConnectivity →
      (W.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card ≤
      (F.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card →
      ∀ y ∈ W, G.secondSmallestDegree ≤ G.degree y → 2 ≤ (T.filter (G.Adj y)).card) : False := by
  classical
  let D := S \ C
  obtain ⟨a,ha,ah,t,ts,at'⟩ := missing
  have bound : 2*D.card ≤ G.secondSmallestDegree := by
    have good := ok
    simp only [valid,decide_eq_true_eq] at good
    obtain ⟨hs,hd,_⟩ := good
    rw [rs] at hs hd
    rw [rk] at hd
    have ds : D.card ≤ S.card := card_le_card sdiff_subset
    omega
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G := G) T (lt.trans_eq minimum)
  obtain ⟨i,ic,v,hv,vh,private'⟩ := private_exists hc sides smaller C cs three two bound
    (fun y => by simpa only [Nat.add_comm 1] using cap y)
    contacts common single big
  have pop := missing_label_population sides ha ah ts at'
  exact sides.private_port_terminal_band hc cap minimum ok rs rk order uniform hv vh private'
    (Graph189CutSides.CutSides.common_label_contacts (fun x hx hh => common x hx hh i ic) pop)
end Graph189ResidualPrivatePort
end

section
namespace Graph189FullLabelExit
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem at_every_label (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a)
    (full : ∀ j ∈ S, G.Adj a j) {i : V} (hi : i ∈ S) :
    ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧ G.Adj i b ∧
      ∀ j ∈ S, G.Adj j b → j = i := by
  classical
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let R := insert a (S.erase i)
  have aout : a ∉ S := disjoint_left.mp sides.left_cut ha
  have ae : a ∉ S.erase i := fun h => aout (mem_erase.mp h).2
  have rc : R.card = S.card := by
    change (insert a (S.erase i)).card = S.card
    rw [card_insert_of_notMem ae]
    exact card_erase_add_one hi
  have dis : Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hzy
    have zb := (mem_filter.mp hzy).1
    rcases mem_insert.mp hz with rfl | ze
    · exact disjoint_left.mp sides.apart ha zb
    · exact disjoint_left.mp sides.right_cut zb (mem_erase.mp ze).2
  have uncovered : ∃ y ∈ Y, ∀ j ∈ R, ¬Even (G.dist j y) := by
    by_contra! fail
    have b := Graph189PortDifference.even_cover (G := G) R Y _ dis cap fail
    rw [rc] at b
    exact (not_lt_of_ge b) big
  obtain ⟨y,hy,odd⟩ := uncovered
  have yB : y ∈ B := (mem_filter.mp hy).1
  have yh : G.secondSmallestDegree ≤ G.degree y := (mem_filter.mp hy).2
  have ao := odd a (mem_insert_self _ _)
  have cap' (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree := by simpa [Nat.add_comm] using cap v
  have max5 := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := a) (v := y)).trans
    (diameter_le_five hc cap')
  have ne5 : G.dist a y ≠ 5 := by
    intro h
    rcases five_endpoints hc cap a y h with h' | h' <;> omega
  have ayn : a ≠ y := fun e => disjoint_left.mp sides.apart ha (e ▸ yB)
  have near := hc.one_lt_dist_of_ne_of_not_adj ayn (sides.no_cross a ha y yB)
  rw [Nat.even_iff] at ao
  have far : G.dist a y = 3 := by omega
  have nonport (j : V) (hj : j ∈ S) : ¬G.Adj y j := by
    intro edge
    have c := hc.dist_triangle (u := a) (v := j) (w := y)
    rw [dist_eq_one_iff_adj.mpr (full j hj),dist_eq_one_iff_adj.mpr edge.symm] at c
    omega
  have sole (j : V) (hj : j ∈ S) (hjy : G.dist j y = 2) : j = i := by
    by_contra ne
    have o := odd j (mem_insert_of_mem (mem_erase.mpr ⟨ne,hj⟩))
    rw [hjy] at o
    exact o (by decide)
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a y
  obtain ⟨j,hj,hmem⟩ := sides.meets ha yB p
  have split := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at split
  have dl := G.dist_le (p.takeUntil j hmem)
  have dr := G.dist_le (p.dropUntil j hmem)
  have t := hc.dist_triangle (u := a) (v := j) (w := y)
  have one := dist_eq_one_iff_adj.mpr (full j hj)
  have two : G.dist j y = 2 := by omega
  have iy : G.dist i y = 2 := sole j hj two ▸ two
  obtain ⟨b,hb,hbhigh,_,ib,priv⟩ := Graph189PrivatePredecessor.high_private hc sides
    cap hi yB iy nonport sole
  exact ⟨b,hb,hbhigh,ib,priv⟩
omit [Nontrivial V] in
theorem closed_size (sides : Graph189CutSides.CutSides G A B S) {a : V} (ha : a ∈ A) :
    G.degree a + 1 ≤ A.card+S.card := by
  classical
  have sub : insert a (G.neighborFinset a) ⊆ A ∪ S := by
    intro v h
    rcases mem_insert.mp h with rfl | hv
    · exact mem_union_left _ ha
    · rcases sides.cover v with h | h | h
      · exact mem_union_left _ h
      · exact (sides.no_cross a ha v h ((G.mem_neighborFinset a v).mp hv)).elim
      · exact mem_union_right _ h
  have b := card_le_card sub
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self a),G.card_neighborFinset_eq_degree,
    card_union_of_disjoint sides.left_cut] at b
  exact b
omit [Nontrivial V] in
theorem tight_full (sides : Graph189CutSides.CutSides G A B S) {k : ℕ}
    (tight : A.card+S.card = k+1) {a : V} (ha : a ∈ A) (high : k ≤ G.degree a) :
    ∀ v ∈ A ∪ S, v ≠ a → G.Adj a v := by
  classical
  let U := insert a (G.neighborFinset a)
  have us : U ⊆ A ∪ S := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ha
    · rcases sides.cover v with h | h | h
      · exact mem_union_left _ h
      · exact (sides.no_cross a ha v h ((G.mem_neighborFinset a v).mp hv)).elim
      · exact mem_union_right _ h
  have nc : U.card = G.degree a + 1 := by
    dsimp [U]
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self a),G.card_neighborFinset_eq_degree]
  have total := card_union_of_disjoint sides.left_cut
  have same : U = A ∪ S := eq_of_subset_of_card_le us (by omega)
  intro v hv ne
  have vi : v ∈ U := same ▸ hv
  exact (G.mem_neighborFinset a v).mp ((mem_insert.mp vi).resolve_left ne)
theorem tight_exit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G)
    (ns : 2 ≤ S.card)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (positive : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).Nonempty)
    (tight : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card + S.card = G.secondSmallestDegree) :
    ∃ i ∈ S, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i} ∧
      G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset i).card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  change X.card + S.card = _ at tight
  obtain ⟨a,ax⟩ := positive
  obtain ⟨ha,ah⟩ := mem_filter.mp ax
  have cs := closed_size sides ha
  obtain ⟨z,hz,low⟩ : ∃ z ∈ A, ¬ G.secondSmallestDegree ≤ G.degree z := by
    by_contra! h
    have eq : X = A := by ext v; exact ⟨fun hv => (mem_filter.mp hv).1,fun hv => mem_filter.mpr ⟨hv,h v hv⟩⟩
    rw [eq] at tight
    omega
  have high_else {v : V} (ne : v ≠ z) : G.secondSmallestDegree ≤ G.degree v :=
    (degree_pair (G := G) v z ne).resolve_right low
  have eq : insert z X = A := by
    ext v
    constructor
    · intro h
      rcases mem_insert.mp h with rfl | vx
      · exact hz
      · exact (mem_filter.mp vx).1
    · intro hv
      by_cases ne : v = z
      · exact mem_insert.mpr (Or.inl ne)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hv,high_else ne⟩)
  have nx : z ∉ X := fun h => low (mem_filter.mp h).2
  have cards := congrArg Finset.card eq
  rw [card_insert_of_notMem nx] at cards
  have ac : A.card+S.card = G.secondSmallestDegree+1 := by omega
  have full {v : V} (va : v ∈ A) (vh : G.secondSmallestDegree ≤ G.degree v) (i : V) (hi : i ∈ S) : G.Adj v i :=
    tight_full sides ac va vh i (mem_union_right _ hi)
      (fun eqv => disjoint_left.mp sides.left_cut va (eqv ▸ hi))
  obtain ⟨i,hi,zi⟩ : ∃ i ∈ S, G.Adj z i := by
    by_contra! empty
    have az : G.Adj z a := (tight_full sides ac ha ah z (mem_union_left _ hz) (fun e => low (e ▸ ah))).symm
    have bc := Graph189PrivatePredecessor.nonport_full_neighbor hc sides cap ha hz az (full ha ah) empty
    have sm := Nat.mul_le_mul_right G.secondSmallestDegree ns
    have f := card_filter_le B (fun v => G.secondSmallestDegree ≤ G.degree v)
    omega
  have all (v : V) (hv : v ∈ A) : G.Adj v i := by
    by_cases e : v = z
    · exact e ▸ zi
    · exact full hv (high_else e) i hi
  obtain ⟨b,hb,hh,ib,sole⟩ := at_every_label hc sides cap big ha ah (full ha ah) hi
  have support : S.filter (G.Adj b) = {i} := by
    ext j
    constructor
    · intro h
      obtain ⟨js,edge⟩ := mem_filter.mp h
      exact mem_singleton.mpr (sole j js edge.symm)
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨hi,ib.symm⟩
  have cover : A ∩ G.neighborFinset i = A := by
    apply inter_eq_left.mpr
    intro v hv
    exact (G.mem_neighborFinset i v).mpr (all v hv).symm
  exact ⟨i,hi,b,hb,hh,support,by rw [cover]; omega⟩
theorem high_lower (sides : Graph189CutSides.CutSides G A B S)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a) :
    G.secondSmallestDegree ≤ (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card + S.card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let L := A.filter (fun v => G.degree v < G.secondSmallestDegree)
  have few : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    by_contra ne
    rcases degree_pair (G := G) v u ne with h | h
    · exact (not_lt_of_ge h) (mem_filter.mp hv).2
    · exact (not_lt_of_ge h) (mem_filter.mp hu).2
  have sub : A ⊆ X ∪ L := by
    intro v h
    by_cases vh : G.secondSmallestDegree ≤ G.degree v
    · exact mem_union_left _ (mem_filter.mpr ⟨h,vh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,lt_of_not_ge vh⟩)
  have size := (card_le_card sub).trans (card_union_le X L)
  have room := closed_size sides ha
  change _ ≤ X.card + S.card
  omega
theorem full_exit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : EvenBoundRight G) (ns : 2 ≤ S.card)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a)
    (full : ∀ j ∈ S, G.Adj a j)
    {i : V} (hi : i ∈ S) (common : ∀ v ∈ A, G.secondSmallestDegree ≤ G.degree v → G.Adj v i) :
    ∃ j ∈ S, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {j} ∧
      G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset j).card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have xa : a ∈ X := mem_filter.mpr ⟨ha,high⟩
  have lo := high_lower sides ha high
  change _ ≤ X.card + S.card at lo
  by_cases eq : X.card+S.card = G.secondSmallestDegree
  · exact tight_exit hc sides cap ns big ⟨a,xa⟩ eq
  have sub : X ⊆ A ∩ G.neighborFinset i := by
    intro v hv
    obtain ⟨va,vh⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨va,(G.mem_neighborFinset i v).mpr (common v va vh).symm⟩
  obtain ⟨b,hb,bh,ib,sole⟩ := at_every_label hc sides cap big ha high full hi
  have supp : S.filter (G.Adj b) = {i} := by
    ext j
    constructor
    · intro h
      obtain ⟨js,edge⟩ := mem_filter.mp h
      exact mem_singleton.mpr (sole j js edge.symm)
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨hi,ib.symm⟩
  exact ⟨i,hi,b,hb,bh,supp,by have c := card_le_card sub; omega⟩
end Graph189FullLabelExit
end
