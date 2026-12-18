import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source007
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
theorem one_new_label (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {Y : Finset V} (ys : Y ⊆ B) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (diam : ∀ v ∈ Y, G.dist x v ≤ 4)
    (contacts : ∀ i ∈ S, ∃ u ∈ A, G.Adj u i)
    {k : ℕ} (cap : ∀ a, G.distEven a ≤ k+1) (big : S.card*k < Y.card) :
    (Graph189PortLabels.support G S y \ Graph189PortLabels.support G S x).card ≤ 1 := by
  classical
  let T := Graph189PortLabels.support G S x
  let U := Graph189PortLabels.support G S y
  let L := S \ (T ∪ U)
  let f (i : V) := if h : i ∈ S then (contacts i h).choose else x
  have rep (i : V) (hi : i ∈ S) : f i ∈ A ∧ G.Adj (f i) i := by
    simpa [f,hi] using (contacts i hi).choose_spec
  let R := insert x (insert y (T ∪ L.image f))
  have tsub : T ⊆ S := filter_subset _ _
  have usub : U ⊆ S := filter_subset _ _
  have cardL := card_sdiff_add_card_eq_card (union_subset tsub usub)
  have cardU := card_sdiff_add_card U T
  change L.card + (T ∪ U).card = S.card at cardL
  rw [union_comm U T] at cardU
  have rcard : R.card ≤ 2 + T.card + L.card := by
    have ha := card_insert_le x (insert y (T ∪ L.image f))
    have hb := card_insert_le y (T ∪ L.image f)
    have hu := card_union_le T (L.image f)
    have hf : (L.image f).card ≤ L.card := card_image_le
    change (insert x (insert y (T ∪ L.image f))).card ≤ _
    omega
  have rside : ∀ a ∈ R, a ∈ A ∨ a ∈ S := by
    intro a h
    rcases mem_insert.mp h with rfl | h
    · exact Or.inl hx
    rcases mem_insert.mp h with rfl | h
    · exact Or.inl hy
    rcases mem_union.mp h with h | h
    · exact Or.inr (tsub h)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Or.inl (rep i (mem_sdiff.mp hi).1).1
  have dis : Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro v hr hv
    rcases rside v hr with h | h
    · exact Finset.disjoint_left.mp sides.apart h (ys hv)
    · exact Finset.disjoint_left.mp sides.right_cut (ys hv) h
  have cover (v : V) (hv : v ∈ Y) : ∃ a ∈ R, Even (G.dist a v) := by
    have vB := ys hv
    have root (h : Even (G.dist x v)) : ∃ a ∈ R, Even (G.dist a v) := ⟨x,mem_insert_self _ _,h⟩
    by_cases parity : Even (G.dist x v)
    · exact root parity
    have d := diam v hv
    have nx : G.dist x v ≠ 1 := fun eq => sides.no_cross x hx v vB (dist_eq_one_iff_adj.mp eq)
    have d3 : G.dist x v = 3 := by rw [Nat.even_iff] at parity; omega
    obtain ⟨p,hp⟩ := (hc x v).exists_walk_length_eq_dist
    obtain ⟨j,hj,hjp⟩ := sides.meets hx vB p
    have split : (p.takeUntil j hjp).append (p.dropUntil j hjp) = p := Walk.take_spec p hjp
    have lengths := congrArg SimpleGraph.Walk.length split
    rw [SimpleGraph.Walk.length_append] at lengths
    have left := G.dist_le (p.takeUntil j hjp)
    have right := G.dist_le (p.dropUntil j hjp)
    have tri := hc.dist_triangle (u:=x) (v:=j) (w:=v)
    have xj0 : G.dist x j ≠ 0 := by
      intro eq
      exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
    have jv0 : G.dist j v ≠ 0 := by
      intro eq
      exact Finset.disjoint_left.mp sides.right_cut vB ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
    have cases' : (G.dist x j = 1 ∧ G.dist j v = 2) ∨ G.dist j v = 1 := by omega
    rcases cases' with ⟨xj,jv⟩ | jv
    · have jt : j ∈ T := mem_filter.mpr ⟨hj,dist_eq_one_iff_adj.mp xj⟩
      exact ⟨j,mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ jt)),by simp [jv]⟩
    have edge := dist_eq_one_iff_adj.mp jv
    by_cases jt : j ∈ T
    · exact root (by simp [cross_two hc sides hx vB (mem_filter.mp jt).2 edge])
    by_cases ju : j ∈ U
    · exact ⟨y,mem_insert_of_mem (mem_insert_self _ _),
        by simp [cross_two hc sides hy vB (mem_filter.mp ju).2 edge]⟩
    have jl : j ∈ L := mem_sdiff.mpr ⟨hj,fun h => (mem_union.mp h).elim jt ju⟩
    have fr : f j ∈ R := mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ jl)))
    exact ⟨f j,fr,by simp [cross_two hc sides (rep j hj).1 vB (rep j hj).2 edge]⟩
  have quota := even_cover (G := G) R Y k dis cap cover
  change (U \ T).card ≤ 1
  by_contra! h
  have rc : R.card ≤ S.card := by omega
  exact (not_lt_of_ge (quota.trans (Nat.mul_le_mul_right k rc))) big
omit [DecidableRel G.Adj] in
theorem common_label_capacity (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {X : Finset V} (xs : X ⊆ A) {i : V} (common : ∀ x ∈ X, G.Adj x i)
    {v : V} (vb : v ∈ B) (vi : G.Adj v i) {k : ℕ} (cap : ∀ a, G.distEven a ≤ k+1) :
    X.card ≤ k := by
  classical
  have dis : Disjoint ({v} : Finset V) X := by
    apply Finset.disjoint_left.mpr
    intro x hx hX
    obtain rfl := mem_singleton.mp hx
    exact Finset.disjoint_left.mp sides.apart (xs hX) vb
  have hit (x : V) (hx : x ∈ X) : ∃ a ∈ ({v} : Finset V), Even (G.dist a x) :=
    ⟨v,mem_singleton_self _,by simp [cross_two hc sides.swap vb (xs hx) vi (common x hx).symm]⟩
  simpa using even_cover (G := G) {v} X k dis cap hit
end Graph189PortDifference
end

section
namespace Graph189CutClassification
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem classify_actual (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (cap : EvenBound G)
    (big : S.card*G.secondSmallestDegree <
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    (∀ i ∈ X, ((Graph189PortLabels.support G S i).filter
      (fun z => ∃ j ∈ X, ¬ G.Adj j z)).card ≤ 1) ∨
    (∀ i ∈ X, (S.filter (fun z => ¬ G.Adj i z ∧ ∃ j ∈ X, G.Adj j z)).card ≤ 1) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  apply Graph189PortLabels.classify G X S
  intro i hi j hj
  have c' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using cap v
  apply Graph189PortDifference.one_new_label (Y := Y) hc sides (filter_subset _ _)
    (mem_filter.mp hj).1 (mem_filter.mp hi).1 _ (fun a ha => (sides.contacts_of_minimum smaller ha).1)
    c' big
  intro v hv
  have d := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=j) (v:=v)).trans
    (diameter_le_five hc cap)
  have not5 : G.dist j v ≠ 5 := by
    intro eq
    rcases five_endpoints hc c' j v eq with h | h
    · exact (not_lt_of_ge (mem_filter.mp hj).2) h
    · exact (not_lt_of_ge (mem_filter.mp hv).2) h
  omega
end Graph189CutClassification
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
omit [Fintype V] in
theorem odd_noncontact (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (bound : G.dist x y ≤ 4)
    (odd : ¬ Even (G.dist x y)) (nonport : ∀ j ∈ S, ¬ G.Adj j y) :
    ∃ j ∈ S, G.Adj x j ∧ G.dist j y = 2 := by
  have nx : G.dist x y ≠ 1 := fun eq => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp eq)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at odd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hm⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
  rw [SimpleGraph.Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hm)
  have right := G.dist_le (p.dropUntil j hm)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj : G.dist x j ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
  have jy : G.dist j y ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
  have jy' : G.dist j y ≠ 1 := fun eq => nonport j hj (dist_eq_one_iff_adj.mp eq)
  exact ⟨j,hj,dist_eq_one_iff_adj.mp (by omega),by omega⟩
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem private_predecessor (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {i y : V} (hy : y ∈ B) (hi : i ∈ S) (two : G.dist i y = 2)
    (nonport : ∀ j ∈ S, ¬G.Adj j y)
    (unique : ∀ j ∈ S, G.dist j y = 2 → i = j) :
    ∃ v ∈ B, S.filter (G.Adj v) = {i} := by
  classical
  have ed : G.edist i y = 2 := by rw [←(hc i y).coe_dist_eq_edist,two]; rfl
  obtain ⟨v,hv⟩ := (edist_eq_two_iff.mp ed).2.2
  obtain ⟨iv,yv⟩ := G.mem_commonNeighbors.mp hv
  have vb : v ∈ B := by
    rcases sides.cover v with va | vb | vs
    · exact (sides.no_cross v va y hy yv.symm).elim
    · exact vb
    · exact (nonport v vs yv.symm).elim
  refine ⟨v,vb,?_⟩
  ext j
  constructor
  · intro h
    obtain ⟨js,vj⟩ := mem_filter.mp h
    have ne : j ≠ y := fun eq => Finset.disjoint_left.mp sides.right_cut hy (eq ▸ js)
    have lo := (hc j y).one_lt_dist_of_ne_of_not_adj ne (nonport j js)
    have up := hc.dist_triangle (u:=j) (v:=v) (w:=y)
    rw [dist_eq_one_iff_adj.mpr vj.symm,dist_eq_one_iff_adj.mpr yv.symm] at up
    exact mem_singleton.mpr (unique j js (by omega)).symm
  · rintro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨hi,iv.symm⟩
end Graph189TwofoldCover
end

section
open Finset SimpleGraph
namespace Graph189PrivateRepresentativeBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem cross_dist (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) {x y : V} (xa : x∈A) (yb : y∈B) :
    G.dist x y=min (G.dist x p+G.dist p y) (G.dist x q+G.dist q y) := by
  apply le_antisymm (le_min (hc.dist_triangle (v:=p)) (hc.dist_triangle (v:=q)))
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i,si,hit⟩ := sides.meets xa yb w
  have sum := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append,len] at sum
  have lower := G.dist_le (w.takeUntil i hit)
  have upper := G.dist_le (w.dropUntil i hit)
  have cost : G.dist x i+G.dist i y ≤ G.dist x y := by omega
  rcases (show i=p ∨ i=q by simpa only [pair,mem_insert,mem_singleton] using si) with rfl|rfl
  · exact (min_le_left _ _).trans cost
  · exact (min_le_right _ _).trans cost
theorem weights (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1+(if a=1 ∧ b=1 then 1 else 0) ≤
      (if Even (min (1+a) (2+b)) then 1 else 0)+
      (if Even (min (2+a) (1+b)) then 1 else 0)+
      (if a=2 ∧ b=2 then 1 else 0)+(if 3 ≤ a ∧ 3 ≤ b then 1 else 0) := by
  simp only [Nat.even_iff]
  split_ifs <;> omega
theorem quota (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) {x c : V}
    (xa : x∈A) (cs : c∈S) (ed : G.dist x c=2) :
    (B.filter (fun y => Even (G.dist x y))).card+1 ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun y => Even (G.dist x y))
  have no : c∉T := fun h => Finset.disjoint_left.mp sides.right_cut (mem_filter.mp h).1 cs
  have self : x∉insert c T := by
    intro h
    rcases mem_insert.mp h with rfl|hx
    · exact Finset.disjoint_left.mp sides.left_cut xa cs
    · exact Finset.disjoint_left.mp sides.apart xa (mem_filter.mp hx).1
  have bound := Graph189TwofoldCover.outside_quota cap (insert c T) self
  rw [filter_eq_self.mpr (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · simp [ed]
    · exact (mem_filter.mp hw).2),card_insert_of_notMem no] at bound
  exact bound
theorem order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u v : V} (ua : u∈A) (up : G.dist u p=1) (uq : G.dist u q=2)
    (va : v∈A) (vp : G.dist v p=2) (vq : G.dist v q=1) :
    B.card+(B.filter (fun y => G.dist p y=1 ∧ G.dist q y=1)).card+2 ≤
      2*G.secondSmallestDegree+(B.filter (fun y => G.dist p y=2 ∧ G.dist q y=2)).card+
      (B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have pos (i : V) (si : i∈S) (y : V) (yb : y∈B) : 1 ≤ G.dist i y := by
    have diff : G.dist i y≠0 := fun eq => Finset.disjoint_left.mp sides.right_cut yb
      ((hc.dist_eq_zero_iff.mp eq) ▸ si)
    omega
  have unit (y : V) (yb : y∈B) := weights (G.dist p y) (G.dist q y) (pos p ps y yb) (pos q qs y yb)
  have atY (y : V) (yb : y∈B) :
      1+(if G.dist p y=1 ∧ G.dist q y=1 then 1 else 0) ≤
        (if Even (G.dist u y) then 1 else 0)+(if Even (G.dist v y) then 1 else 0)+
        (if G.dist p y=2 ∧ G.dist q y=2 then 1 else 0)+(if 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y then 1 else 0) := by
    rw [cross_dist hc sides pair ua yb,cross_dist hc sides pair va yb,up,uq,vp,vq]
    exact unit y yb
  have total := Finset.sum_le_sum atY
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,smul_eq_mul,mul_one,Nat.cast_id] at total
  have U := quota cap sides ua qs uq
  have W := quota cap sides va ps vp
  omega
end Graph189PrivateRepresentativeBound
end

section
namespace Graph189EdgeOrder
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
theorem edge_order (hc : G.Connected) {x y : V} (hxy : G.Adj x y) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) :
    Fintype.card V ≤ 2*k+2+(G.neighborFinset x ∩ G.neighborFinset y).card +
      k*(k+1+(G.neighborFinset x ∩ G.neighborFinset y).card-G.degree y) := by
  classical
  let E (v : V) := Finset.univ.filter (fun w => Even (G.dist v w))
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let C := X ∩ Y
  let A := E x \ Y
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ 3 ≤ G.dist y w ∧ ¬Even (G.dist x w))
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have yw (w : V) (hw : w ∈ Y) : G.Adj y w := (G.mem_neighborFinset _ _).mp hw
  have yn (w : V) (hw : w ∈ Y \ X) : w ∈ E x := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hw
    have htwo := hc.dist_triangle (u := x) (v := y) (w := w)
    rw [dist_eq_one_iff_adj.mpr hxy,dist_eq_one_iff_adj.mpr (yw _ hy)] at htwo
    have notone : G.dist x w ≠ 1 := fun h => hn ((G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp h))
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have asub : A ∪ (Y \ X) ⊆ E x := by
    intro w hw
    exact (mem_union.mp hw).elim (fun ha => (mem_sdiff.mp ha).1) (yn w)
  have dj : Disjoint A (Y \ X) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ac : A.card ≤ k+1+C.card-G.degree y := by
    have hh := (card_le_card asub).trans (ecap x)
    rw [card_union_of_disjoint dj] at hh
    have hs := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at hs
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    change A.card ≤ k+1+(X ∩ Y).card-G.degree y
    omega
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
    obtain ⟨hx,hy,ho⟩ := (mem_filter.mp hw).2
    obtain ⟨a,ha,haw⟩ := predecessor (G := G) (x := x) (z := w) (j := G.dist x w-1) (by omega)
    have he : Even (G.dist x a) := by rw [Nat.even_iff] at ho ⊢; omega
    have hna : a ∉ Y := by
      intro h
      have ht := hc.dist_triangle (u := y) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr (yw _ h),dist_eq_one_iff_adj.mpr haw] at ht
      omega
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hna⟩,
      mem_filter.mpr ⟨hw,haw,by omega⟩⟩
  have tc : T.card ≤ k*A.card := calc
    T.card ≤ (A.biUnion row).card := card_le_card tr
    _ ≤ ∑ a ∈ A, (row a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a _ => rcap a
    _ = _ := by simp [Nat.mul_comm]
  have all : univ ⊆ ((E x ∪ E y) ∪ C) ∪ T := by
    intro v _
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ex⟩)))
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ey⟩)))
    have h1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have h2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at h1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at h2
    have o1 := ex
    have o2 := ey
    rw [Nat.even_iff] at o1 o2
    by_cases large : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,large,by omega,ex⟩)
    · have ax : G.dist x v = 1 := by omega
      have ay : G.dist y v = 1 := by omega
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ax),
         (G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ay)⟩))
  have total := card_le_card all
  rw [card_univ] at total
  have h1 := Finset.card_union_le (E x) (E y)
  have h2 := Finset.card_union_le (E x ∪ E y) C
  have h3 := Finset.card_union_le ((E x ∪ E y) ∪ C) T
  have mul := Nat.mul_le_mul_left k ac
  have ecx := ecap x
  have ecy := ecap y
  change Fintype.card V ≤ 2*k+2+C.card+k*(k+1+C.card-G.degree y)
  omega
end Graph189EdgeOrder
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CleanSideCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
structure Clean (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p q : V) : Prop where
  private_ports : ∀x∈A, ¬(G.Adj x p ∧ G.Adj x q)
  at_two : ∀x∈A, G.secondSmallestDegree ≤ G.degree x → G.dist p x=2 ∨ G.dist q x=2
  nonport : ∀x∈A, G.secondSmallestDegree ≤ G.degree x → G.dist p x≠1 → G.dist q x≠1 →
    G.dist p x=2 ∧ G.dist q x=2
omit [Nontrivial V] in
theorem shell (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) {i : V} (is_ : i∈S) :
    (A.filter (fun x => G.dist i x=2)).card+(B.filter (fun x => G.dist i x=2)).card ≤ G.secondSmallestDegree := by
  classical
  have dis := sides.apart.mono (filter_subset (fun x => G.dist i x=2) A)
    (filter_subset (fun x => G.dist i x=2) B)
  rw [←card_union_of_disjoint dis,←filter_union]
  have quota := Graph189TwofoldCover.outside_quota cap (A∪B) (u:=i) (fun h =>
    (mem_union.mp h).elim (fun a => Finset.disjoint_left.mp sides.left_cut a is_)
      (fun b => Finset.disjoint_left.mp sides.right_cut b is_))
  apply le_trans (card_le_card ?_) quota
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2]; decide⟩
theorem other_weight (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a≠1 ∧ b≠1 then 1 else 0)+(if a=2 ∧ b=2 then 1 else 0) ≤
      (if a=2 then 1 else 0)+(if b=2 then 1 else 0)+(if 3 ≤ a ∧ 3 ≤ b then 1 else 0) := by
  split_ifs <;> omega
theorem anchors (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (clean : Clean G A p q) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card+
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1)).card+
    (B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
    (B.filter (fun x => G.dist p x=2 ∧ G.dist q x=2)).card ≤
    2*G.secondSmallestDegree+(B.filter (fun x => 3 ≤ G.dist p x ∧ 3 ≤ G.dist q x)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have left (x : V) (ax : x∈A) :
      (if G.secondSmallestDegree ≤ G.degree x then 1 else 0)+
      (if G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1 then 1 else 0) ≤
      (if G.dist p x=2 then 1 else 0)+(if G.dist q x=2 then 1 else 0) := by
    by_cases high : G.secondSmallestDegree ≤ G.degree x
    · have atTwo := clean.at_two x ax high
      have both := clean.nonport x ax high
      split_ifs <;> omega
    · simp [high]
  have pos (i : V) (si : i∈S) (y : V) (yb : y∈B) : 1 ≤ G.dist i y := by
    have ne : G.dist i y≠0 := fun eq => Finset.disjoint_left.mp sides.right_cut yb
      ((hc.dist_eq_zero_iff.mp eq) ▸ si)
    omega
  have right (x : V) (bx : x∈B) := other_weight _ _ (pos p ps x bx) (pos q qs x bx)
  have X := Finset.sum_le_sum left
  have Y := Finset.sum_le_sum right
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at X Y
  have P := shell cap sides ps
  have Q := shell cap sides qs
  omega
theorem edge_triangle (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) {x y : V} (xy : G.Adj x y) :
    ∃z,G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra absent
  have empty {a b : V} (no : ¬∃z,G.Adj a z ∧ G.Adj b z) :
      G.neighborFinset a∩G.neighborFinset b=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z mem
    exact no ⟨z,(G.mem_neighborFinset _ _).mp (mem_inter.mp mem).1,
      (G.mem_neighborFinset _ _).mp (mem_inter.mp mem).2⟩
  have deny {a b : V} (edge : G.Adj a b) (high : G.secondSmallestDegree ≤ G.degree b)
      (no : ¬∃z,G.Adj a z ∧ G.Adj b z) : False := by
    have order := Graph189EdgeOrder.edge_order hc edge cap
    rw [empty no,card_empty] at order
    simp only [Nat.add_zero] at order
    have product := Nat.mul_le_mul_left G.secondSmallestDegree
      (show G.secondSmallestDegree+1-G.degree b≤1 by omega)
    omega
  rcases degree_pair (G:=G) x y xy.ne with h|h
  · exact deny xy.symm h (fun ⟨z,yz,xz⟩ => absent ⟨z,xz,yz⟩)
  · exact deny xy h absent
theorem representatives (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (clean : Clean G A p q) :
    (∃ u∈A, G.dist u p=1 ∧ G.dist u q=2) ∧ (∃ v∈A,G.dist v p=2 ∧ G.dist v q=1) := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have contact (i : V) (si : i∈S) : ∃ u∈A, G.secondSmallestDegree ≤ G.degree u ∧ G.Adj u i := by
    obtain ⟨⟨x,xa,xi⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
      Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) si
    obtain ⟨z,xz,iz⟩ := edge_triangle hc cap big xi
    have za : z∈A := by
      rcases sides.cover z with za|zb|zs
      · exact za
      · exact False.elim (sides.no_cross _ xa _ zb xz)
      · have zi : z≠i := iz.ne.symm
        have one : i=p ∨ i=q := by simpa [pair] using si
        have two : z=p ∨ z=q := by simpa [pair] using zs
        rcases one with ip|iq <;> rcases two with zp|zq
        · exact False.elim (zi (zp.trans ip.symm))
        · exact False.elim (clean.private_ports _ xa ⟨ip ▸ xi,zq ▸ xz⟩)
        · exact False.elim (clean.private_ports _ xa ⟨zp ▸ xz,iq ▸ xi⟩)
        · exact False.elim (zi (zq.trans iq.symm))
    rcases degree_pair (G:=G) x z xz.ne with h|h
    · exact ⟨x,xa,h,xi⟩
    · exact ⟨z,za,h,iz.symm⟩
  obtain ⟨u,ua,uh,up⟩ := contact p ps
  obtain ⟨v,va,vh,vq⟩ := contact q qs
  have U := clean.at_two u ua uh
  have W := clean.at_two v va vh
  rw [dist_eq_one_iff_adj.mpr up.symm] at U
  rw [dist_eq_one_iff_adj.mpr vq.symm] at W
  exact ⟨⟨u,ua,dist_eq_one_iff_adj.mpr up,(G.dist_comm (u:=u) (v:=q)).trans (U.resolve_left (by decide))⟩,
    ⟨v,va,(G.dist_comm (u:=v) (v:=p)).trans (W.resolve_right (by decide)),dist_eq_one_iff_adj.mpr vq⟩⟩
end Graph189CleanSideCounts
end

section
open SimpleGraph Finset
namespace Graph189MarkedLowCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem side_contact {A B : Finset V} {z : V}
    (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {z}) :
    ∃ v∈A, G.Adj v z := by
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨p⟩ := hc x z
  have outside : z∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (mem_singleton_self _)
  obtain ⟨a,b,aa,ba,e,_⟩ := Graph189CutSides.walk_exits (·∈A) p hx outside
  rcases sides.cover b with h|h|h
  · exact (ba h).elim
  · exact (sides.no_cross a aa b h e).elim
  · exact ⟨a,aa,(mem_singleton.mp h) ▸ e⟩
theorem of_cut (hc : G.Connected) (z : V) (P : Finset V) {d : ℕ} (two : 2 ≤ d)
    (min : ∀ v, v≠z → d+1 ≤ G.degree v) (order : Fintype.card V≤3*d)
    (marks : 3≤(P.erase z).card) (disc : ¬(G.induce {v : V | v∉({z}:Finset V)}).Connected) :
    ∃ x∈P, ∃ y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  obtain ⟨w,ne⟩ := exists_ne z
  obtain ⟨A,B,l⟩ := Graph189CutSides.exists_cutSides_of_disconnected ({z}:Finset V) ⟨w,by simpa using ne⟩ disc
  have high {R T : Finset V} (sides : Graph189CutSides.CutSides G R T {z}) (a : R) :
      d≤(G.induce (R:Set V)).degree a := by
    have sum := Graph189DenseSideRoute.retained R {z} (fun v vr u e ur => by
      rcases sides.cover u with h|h|h
      · exact (ur h).elim
      · exact (sides.no_cross v vr u h e).elim
      · exact h) a
    have ne : a.val≠z := fun eq => Finset.disjoint_left.mp sides.left_cut a.property (mem_singleton.mpr eq)
    have h := min a.val ne
    rw [card_singleton] at sum
    omega
  have wide {R T : Finset V} (sides : Graph189CutSides.CutSides G R T {z}) : d+1 ≤ R.card := by
    obtain ⟨u,ur⟩ := sides.left_nonempty
    let a : R := ⟨u,ur⟩
    have low := high sides a
    have up := (G.induce (R:Set V)).degree_lt_card_verts a
    change _ < Fintype.card R at up
    rw [Fintype.card_coe] at up
    omega
  have complete {R T : Finset V} (sides : Graph189CutSides.CutSides G R T {z}) (a b : R) (ne : a≠b) :
      ∃ p : (G.induce (R:Set V)).Walk a b, p.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph le_top _
      (Graph189TerminalLeafClosure.complete_prescribed a b ne)
    intro i j _ _
    have ha := high sides i
    have hb := high sides j
    have lower := wide sides.swap
    have n := card_le_card (subset_univ (R∪T))
    rw [card_univ,card_union_of_disjoint sides.apart] at n
    change Fintype.card R+1 ≤ _
    rw [Fintype.card_coe]
    omega
  have route {R T : Finset V} (sides : Graph189CutSides.CutSides G R T {z}) (many : 2≤(R∩P).card) :
      ∃ x∈P, ∃ y, ∃ p : G.Walk x y, p.IsHamiltonian := by
    obtain ⟨a,aR,az⟩ := side_contact hc sides
    obtain ⟨b,bT,bz⟩ := side_contact hc sides.swap
    obtain ⟨u,up,v,vp,ne⟩ := one_lt_card.mp (show 1<(R∩P).card by omega)
    obtain ⟨start,sR,sP,sa⟩ : ∃ start∈R, start∈P ∧ start≠a := by
      by_cases same : u=a
      · exact ⟨v,(mem_inter.mp vp).1,(mem_inter.mp vp).2,by rintro rfl; exact ne same⟩
      · exact ⟨u,(mem_inter.mp up).1,(mem_inter.mp up).2,same⟩
    have bsz:=wide sides.swap
    letI : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    let b' : T := ⟨b,bT⟩
    obtain ⟨end_,ne⟩ := exists_ne b'
    obtain ⟨p,hp⟩ := complete sides ⟨start,sR⟩ ⟨a,aR⟩ (fun eq => sa (congrArg Subtype.val eq))
    obtain ⟨r,hr⟩ := complete sides.swap b' end_ ne.symm
    let f := (Embedding.induce (G:=G) (R:Set V)).toHom
    let g := (Embedding.induce (G:=G) (T:Set V)).toHom
    let p' := p.map f
    let r' := r.map g
    have onL {v : V} (h : v∈p'.support) : v∈R := by
      rw [show p'.support=p.support.map f from Walk.support_map _ _] at h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact t.property
    have onR {v : V} (h : v∈r'.support) : v∈T := by
      rw [show r'.support=r.support.map g from Walk.support_map _ _] at h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact t.property
    have spansR {v : V} (vT : v∈T) : v∈r'.support := by
      rw [show r'.support=r.support.map g from Walk.support_map _ _]
      exact List.mem_map.mpr ⟨⟨v,vT⟩,hr.mem_support _,rfl⟩
    have spansL {v : V} (vR : v∈R) : v∈p'.support := by
      rw [show p'.support=p.support.map f from Walk.support_map _ _]
      exact List.mem_map.mpr ⟨⟨v,vR⟩,hp.mem_support _,rfl⟩
    have notZ : z∉r'.support := fun h => Finset.disjoint_left.mp sides.right_cut (onR h) (mem_singleton_self _)
    let tail : G.Walk z (g end_) := r'.cons bz.symm
    have ht : tail.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hr.isPath.map Subtype.val_injective,notZ⟩
    obtain ⟨q,hq,qs⟩ := Graph189TwoCutSingleton.joined p' (hp.isPath.map Subtype.val_injective) tail ht az (by
      apply List.disjoint_left.mpr
      intro v vl vt
      rcases List.mem_cons.mp (show v∈z::r'.support from vt) with rfl|vr
      · exact Finset.disjoint_left.mp sides.left_cut (onL vl) (mem_singleton_self _)
      · exact Finset.disjoint_left.mp sides.apart (onL vl) (onR vr))
    refine ⟨start,sP,_,q,hq.isHamiltonian_of_mem fun v => ?_⟩
    rw [qs]
    change v∈p'.support++(z::r'.support)
    rcases sides.cover v with vR|vT|vz
    · exact List.mem_append_left _ (spansL vR)
    · exact List.mem_append_right _ (List.mem_cons_of_mem z (spansR vT))
    · apply List.mem_append_right
      exact List.mem_cons.mpr (Or.inl (mem_singleton.mp vz))
  have cover : P.erase z⊆(A∩P)∪(B∩P) := by
    intro v hv
    rcases l.cover v with ha|hb|hz
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,(mem_erase.mp hv).2⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hb,(mem_erase.mp hv).2⟩)
    · exact False.elim ((mem_erase.mp hv).1 (mem_singleton.mp hz))
  have count := (card_le_card cover).trans (card_union_le _ _)
  by_cases large : 2≤(A∩P).card
  · exact route l large
  · exact route l.swap (by omega)
end Graph189MarkedLowCut
end

section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189CleanSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem loss {A B S : Finset V} (sides : Graph189CutSides.CutSides G A B S) {p q : V}
    (pair : S={p,q}) (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q))
    (x : A) : G.degree x.val≤(G.induce (A:Set V)).degree x+1 := by
  classical
  let N := G.neighborFinset x.val
  let T := S.filter (G.Adj x.val)
  have one : T.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨us,xu⟩ := mem_filter.mp hu
    obtain ⟨vs,xv⟩ := mem_filter.mp hv
    have cases (w : V) (ws : w∈S) : w=p ∨ w=q := by simpa [pair] using ws
    rcases cases u us with rfl|rfl <;> rcases cases v vs with rfl|rfl
    · rfl
    · exact (free _ x.property ⟨xu,xv⟩).elim
    · exact (free _ x.property ⟨xv,xu⟩).elim
    · rfl
  have sub : N⊆N.filter (fun v => v∈(A:Set V))∪T := by
    intro v hv
    have e := (G.mem_neighborFinset _ _).mp hv
    rcases sides.cover v with va|vb|vs
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,va⟩)
    · exact (sides.no_cross _ x.property _ vb e).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨vs,e⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  rw [←G.card_neighborFinset_eq_degree]
  exact count.trans (Nat.add_le_add_left one _)
end Graph189CleanSideRoute
end

section
open SimpleGraph Finset
namespace Graph189MarkedException
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem route (hc : G.Connected) (z : V) (P : Finset V) {d : ℕ} (large : 3 ≤ d)
    (minimum : ∀ v, v≠z → d+1 ≤ G.degree v) (bound : Fintype.card V≤2*d+3)
    (marks : 3≤(P.erase z).card) :
    ∃ x∈P, ∃ y, ∃ p : G.Walk x y,p.IsPath ∧ Fintype.card V ≤ p.support.length+3 := by
  classical
  let W := (univ : Finset V).erase z
  have size : W.card+1=Fintype.card V := by simpa [W] using card_erase_add_one (s:=univ) (mem_univ z)
  let H := G.induce (W:Set V)
  by_cases con : H.Connected
  swap
  · have same : {v : V | v∉({z}:Finset V)}=(W:Set V) := by ext v; simp [W]
    have cut : ¬(G.induce {v : V | v∉({z}:Finset V)}).Connected := by rwa [same]
    obtain ⟨x,xP,y,p,hp⟩ := Graph189MarkedLowCut.of_cut hc z P (by omega : 2 ≤ d) minimum (by omega) marks cut
    exact ⟨x,xP,y,p,hp.isPath,by have h := hp.length_support; omega⟩
  let T := (P.erase z).subtype (fun v => v∈W)
  have countT : T.card=(P.erase z).card := by
    change ((P.erase z).subtype (fun v => v∈W)).card=_
    rw [card_subtype,filter_eq_self.mpr (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩)]
  have fit := card_le_univ T
  rw [Fintype.card_coe] at fit
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have minH (x : W) : d ≤ H.degree x := by
    have h := minimum x.val (mem_erase.mp x.property).1
    have keep := Graph189DenseSideRoute.retained (G:=G) W {z} (fun a _ y _ miss => by
      by_contra absent
      exact miss (mem_erase.mpr ⟨fun e => absent (mem_singleton.mpr e),mem_univ _⟩)) x
    rw [card_singleton] at keep
    change G.degree x.val ≤ H.degree x+1 at keep
    omega
  obtain ⟨a,b,p,hp,longest,len⟩ := Graph189SidePathDegree.longest_order con (by omega : 1 ≤ d) minH
  have nW : Fintype.card W=W.card := Fintype.card_coe W
  change p.support.length=Fintype.card W ∨ 2*d+1 ≤ p.support.length at len
  have enough : Fintype.card W ≤ p.support.length+1 := by rcases len with l|l <;> omega
  obtain ⟨x,xT,y,r,hr,near⟩ := Graph189MarkedRotation.from_longest p hp longest T enough (by omega) (by
    change Fintype.card W < H.degree a+H.degree b+T.card
    have A := minH a
    have B := minH b
    omega)
  change Fintype.card W ≤ r.support.length+(1+1) at near
  let f := (Embedding.induce (G:=G) (W:Set V)).toHom
  let q := r.map f
  have xP : x.val∈P := (mem_erase.mp (mem_subtype.mp xT)).2
  exact ⟨x.val,xP,y.val,q,hr.map Subtype.val_injective,by
    change Fintype.card V ≤ q.support.length+3
    have length : q.support.length=r.support.length := by simp [q]
    rw [length]
    omega⟩
end Graph189MarkedException
end

section
open Finset SimpleGraph Graph189DenseSideRoute
namespace Graph189DirtyRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem contacts (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (sc : S.card ≤ G.vertexConnectivity) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) : 2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  obtain ⟨⟨x,xa,xp⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) ps
  obtain ⟨v,xv,pv⟩ := Graph189CleanSideCounts.edge_triangle hc cap big xp
  have va : v∈A := by
    rcases sides.cover v with mem|vb|vs
    · exact mem
    · exact (sides.no_cross x xa v vb xv).elim
    · rcases (show v=p ∨ v=q by simpa [pair] using vs) with e|e
      · exact (pv.ne e.symm).elim
      · exact (free x xa ⟨xp,e ▸ xv⟩).elim
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨xa,xp.symm⟩,v,mem_filter.mpr ⟨va,pv⟩,xv.ne⟩
theorem mark_count (W : Finset V) (pred : V → Prop) [DecidablePred pred] :
    ((W.filter pred).subtype (fun v => v∈W)).card=(W.filter pred).card := by
  rw [card_subtype,filter_eq_self.mpr (fun v h => (mem_filter.mp h).1)]
theorem high_of_five {k : ℕ} (large : 5 ≤ k) (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) (minimum : ∀x∈A,k ≤ G.degree x)
    (small : A.card+1≤2*k) (marks : 2≤(A.filter (G.Adj p)).card) : Route G A p 1 := by
  classical
  let H := G.induce (A:Set V)
  let M := (A.filter (G.Adj p)).subtype (fun v => v∈A)
  have count : M.card=(A.filter (G.Adj p)).card := mark_count A (G.Adj p)
  have mcap := card_le_univ M
  rw [Fintype.card_coe] at mcap
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have minH (v : A) : k-1 ≤ H.degree v := by
    have loss := Graph189CleanSideRoute.loss sides pair free v
    have enough := minimum v.val v.property
    change G.degree v.val ≤ H.degree v+1 at loss
    omega
  obtain ⟨x,xM,y,w,hw,len⟩ := Graph189MarkedRotation.from_two_marks M (by omega) minH
    (by change Fintype.card A≤2*(k-1)+1; rw [Fintype.card_coe]; omega)
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  let r := w.map f
  have port := (mem_filter.mp (mem_subtype.mp xM)).2
  refine ⟨_,_,r,hw.map Subtype.val_injective,port,?_,?_⟩
  · intro v seen
    rw [show r.support=w.support.map f from Walk.support_map _ _] at seen
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
    exact v.property
  · change Fintype.card A ≤ w.support.length+1 at len
    rw [Fintype.card_coe] at len
    have eq : r.support.length=w.support.length := by simp [r]
    omega
theorem exceptional_of_five {k : ℕ} (large : 5 ≤ k) (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) (con : (G.induce (A:Set V)).Connected)
    {z : V} (za : z∈A) (minimum : ∀x∈A,x≠z → k ≤ G.degree x) (small : A.card+1≤2*k)
    (marksP : 2≤(A.filter (G.Adj p)).card) (marksQ : 2≤(A.filter (G.Adj q)).card) :
    Route G A p 3 ∨ Route G A q 3 := by
  classical
  let H := G.induce (A:Set V)
  let z' : A := ⟨z,za⟩
  let pred (v : V) := G.Adj p v ∨ G.Adj q v
  let M := (A.filter pred).subtype (fun v => v∈A)
  have count : M.card=(A.filter pred).card := mark_count A pred
  have dis : Disjoint (A.filter (G.Adj p)) (A.filter (G.Adj q)) := Finset.disjoint_left.mpr (by
    intro x xp xq
    exact free x (mem_filter.mp xp).1 ⟨(mem_filter.mp xp).2.symm,(mem_filter.mp xq).2.symm⟩)
  have total : A.filter pred=A.filter (G.Adj p) ∪ A.filter (G.Adj q) := by
    ext x
    simp only [mem_filter,mem_union,pred]
    tauto
  rw [total,card_union_of_disjoint dis] at count
  have survive : 3≤(M.erase z').card := by
    by_cases inside : z'∈M
    · have split := card_erase_add_one inside
      omega
    · rw [erase_eq_of_notMem inside]
      omega
  have mcap := card_le_univ M
  rw [Fintype.card_coe] at mcap
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have minH (v : A) (diff : v≠z') : k-2+1 ≤ H.degree v := by
    have loss := Graph189CleanSideRoute.loss sides pair free v
    change G.degree v.val ≤ H.degree v+1 at loss
    have enough := minimum v.val v.property (fun e => diff (Subtype.ext e))
    omega
  obtain ⟨x,xM,y,w,hw,len⟩ := Graph189MarkedException.route con z' M (d:=k-2) (by omega) minH
    (by change Fintype.card A≤2*(k-2)+3; rw [Fintype.card_coe]; omega) survive
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  let r := w.map f
  have inside (v : V) (seen : v∈r.support) : v∈A := by
    rw [show r.support=w.support.map f from Walk.support_map _ _] at seen
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
    exact v.property
  change Fintype.card A ≤ w.support.length+3 at len
  rw [Fintype.card_coe] at len
  have length : A.card ≤ r.support.length+3 := by simpa [r] using len
  have pm : pred x.val := (mem_filter.mp (mem_subtype.mp xM)).2
  rcases pm with xp|xq
  · exact Or.inl ⟨_,_,r,hw.map Subtype.val_injective,xp,inside,length⟩
  · exact Or.inr ⟨_,_,r,hw.map Subtype.val_injective,xq,inside,length⟩
end Graph189DirtyRoutes
end

section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189BalancedSideRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem retained_at (W T : Finset V) (a : W)
    (exit : ∀y,G.Adj a.val y → y∉W → y∈T) :
    G.degree a.val≤(G.induce (W:Set V)).degree a+T.card := by
  classical
  let N := (G.neighborFinset a.val).filter (fun y => y∈(W:Set V))
  have sub : G.neighborFinset a.val⊆N∪T := by
    intro y h
    by_cases wy : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨h,wy⟩)
    · exact mem_union_right _ (exit y ((G.mem_neighborFinset _ _).mp h) wy)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact count
end Graph189BalancedSideRoutes
end

section
open SimpleGraph Finset Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallPrivatePair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem common_degrees (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (ne : p≠q) (minimum : 3 ≤ G.minDegree) :
    let J := G.induce (A:Set V)
    let k := G.secondSmallestDegree
    ∃z : A,1 ≤ J.degree z ∧ (∀v : A,v≠z → k-2 ≤ J.degree v) ∧
      (∀v : A,v≠z → ¬G.Adj p v.val → k-1 ≤ J.degree v) ∧ (J.degree z=1 → G.Adj p z.val) := by
  classical
  let k := G.secondSmallestDegree
  let J := G.induce (A:Set V)
  obtain ⟨z,za,others⟩ : ∃z∈A,∀v∈A,v≠z → k ≤ G.degree v := by
    by_cases all : ∀v∈A,k ≤ G.degree v
    · obtain ⟨z,za⟩ := sides.left_nonempty
      exact ⟨z,za,fun v va _ => all v va⟩
    push Not at all
    obtain ⟨z,za,low⟩ := all
    exact ⟨z,za,fun v _ ne => (degree_pair (G:=G) v z ne).resolve_right (not_le.mpr low)⟩
  let z' : A := ⟨z,za⟩
  have outer (v : A) (t : V) (vt : G.Adj v.val t) (ta : t∉A) : t∈S := by
    rcases sides.cover t with h|h|h
    · exact (ta h).elim
    · exact (sides.no_cross _ v.property _ h vt).elim
    · exact h
  have sizeS : S.card=2 := by simp [pair,ne]
  have retained (v : A) : G.degree v.val ≤ J.degree v+2 := by
    have h := Graph189DenseSideRoute.retained (G:=G) A S (fun x xa => outer ⟨x,xa⟩) v
    simpa only [sizeS] using h
  have pos : 1 ≤ J.degree z' := by
    have h := retained z'
    have m := minimum.trans (G.minDegree_le_degree z)
    change G.degree z ≤ J.degree z'+2 at h
    omega
  have high (v : A) (diff : v≠z') : k-2 ≤ J.degree v := by
    have h := retained v
    have deg := others v.val v.property (fun e => diff (Subtype.ext e))
    omega
  have loss (v : A) (np : ¬G.Adj p v.val) : G.degree v.val ≤ J.degree v+1 := by
    have h := Graph189BalancedSideRoutes.retained_at A {q} v (fun t e miss => by
      have si := outer v t e miss
      rcases (show t=p ∨ t=q by simpa [pair] using si) with rfl|rfl
      · exact (np e.symm).elim
      · simp)
    simpa only [card_singleton] using h
  change ∃z : A,1 ≤ J.degree z ∧ (∀v : A,v≠z → k-2 ≤ J.degree v) ∧
    (∀v : A,v≠z → ¬G.Adj p v.val → k-1 ≤ J.degree v) ∧ (J.degree z=1 → G.Adj p z.val)
  refine ⟨z',pos,high,?_,?_⟩
  · intro v diff no
    have h := loss v no
    have deg := others v.val v.property (fun e => diff (Subtype.ext e))
    omega
  · intro one
    by_contra no
    have h := loss z' no
    have m := minimum.trans (G.minDegree_le_degree z)
    change G.degree z ≤ J.degree z'+1 at h
    omega
theorem common_from_marks_sharp (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (ne : p≠q) (con : (G.induce (A:Set V)).Connected)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (P : Finset V) (sub : P⊆A) (two : 2 ≤ P.card)
    (includes : ∀x∈A,G.Adj p x → x∈P)
    (room : A.card<2*(G.secondSmallestDegree-1)+P.card) :
    ∃a∈P, ∃b, ∃w : G.Walk a b,w.IsPath ∧ (∀ v∈w.support,v∈A) ∧
      A.card ≤ w.support.length+min (max 1 (A.card-(2*G.secondSmallestDegree-4))) (max 2 (A.card-(2*G.secondSmallestDegree-3))) := by
  classical
  let k := G.secondSmallestDegree
  let J := G.induce (A:Set V)
  obtain ⟨z',pos,high,unmarked,_⟩ := common_degrees sides pair ne minimum
  let M := P.subtype (fun v => v∈A)
  have mc : M.card=P.card := by
    change (P.subtype (fun v => v∈A)).card=P.card
    rw [card_subtype,filter_eq_self.mpr sub]
  have strong (v : A) (diff : v≠z') (no : v∉M) : k-1 ≤ J.degree v := by
    have absent : ¬G.Adj p v.val := fun e => no (mem_subtype.mpr (includes _ v.property e))
    exact unmarked v diff absent
  have Mfit := card_le_univ M
  let _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have lo : 7 ≤ k := large
  obtain ⟨a,aM,b,Q,hQ,len⟩ := Graph189MarkedHighEnds.leaf_with_bonus (G:=J) con z' (d:=k-2) (u:=k-1) 1 (by decide) (by omega) (by omega)
    pos high M (by omega) strong (by change Fintype.card A<2*(k-1)+M.card; rw [Fintype.card_coe,mc]; exact room)
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  let r := Q.map f
  refine ⟨f a,show f a∈P from mem_subtype.mp aM,f b,r,hQ.map Subtype.val_injective,?_,?_⟩
  · intro v hv
    rw [show r.support=Q.support.map f from Walk.support_map _ _] at hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  · change Fintype.card A ≤ Q.support.length+min (max 1 (Fintype.card A-2*(k-2))) (max 2 (Fintype.card A-(2*(k-2)+1))) at len
    rw [Fintype.card_coe] at len
    rw [show r.support=Q.support.map f from Walk.support_map _ _,List.length_map]
    change A.card ≤ Q.support.length+min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))
    omega
theorem common_from_marks (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (ne : p≠q) (con : (G.induce (A:Set V)).Connected)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (P : Finset V) (sub : P⊆A) (two : 2 ≤ P.card)
    (includes : ∀x∈A,G.Adj p x → x∈P)
    (room : A.card<2*(G.secondSmallestDegree-1)+P.card) :
    ∃a∈P, ∃b, ∃w : G.Walk a b,w.IsPath ∧ (∀ v∈w.support,v∈A) ∧
      A.card ≤ w.support.length+max 1 (A.card-(2*G.secondSmallestDegree-4)) := by
  obtain ⟨a,ap,b,r,hr,inA,len⟩ := common_from_marks_sharp sides pair ne con large minimum P sub two includes room
  exact ⟨a,ap,b,r,hr,inA,by omega⟩
theorem short_common (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (con : (G.induce (A:Set V)).Connected) (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (mark : (A.filter (G.Adj p)).Nonempty) (small : A.card+5≤2*G.secondSmallestDegree) : Route G A p 0 := by
  classical
  let J := G.induce (A:Set V)
  let M := (A.filter (G.Adj p)).subtype (fun v => v∈A)
  obtain ⟨z,pos,high,_,leaf⟩ := common_degrees sides pair ne minimum
  have dz := J.degree_lt_card_verts z
  change J.degree z < Fintype.card A at dz
  change 1 ≤ J.degree z at pos
  let _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,vm⟩ := mark
  have non : M.Nonempty := ⟨⟨v,(mem_filter.mp vm).1⟩,mem_subtype.mpr vm⟩
  obtain ⟨a,am,b,Q,hQ,len⟩ := Graph189MarkedHighEnds.short_marked (G:=J) con z (by omega : 3 ≤ G.secondSmallestDegree-2)
    pos high M non (fun e => mem_subtype.mpr (mem_filter.mpr ⟨z.property,leaf e⟩))
    (by change Fintype.card A+1 ≤ _; rw [Fintype.card_coe]; omega)
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  let r := Q.map f
  refine ⟨f a,f b,r,hQ.map Subtype.val_injective,(mem_filter.mp (mem_subtype.mp am)).2,?_,?_⟩
  · intro v hv
    rw [show r.support=Q.support.map f from Walk.support_map _ _] at hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  · change Fintype.card A ≤ Q.support.length at len
    rw [Fintype.card_coe] at len
    rw [show r.support=Q.support.map f from Walk.support_map _ _,List.length_map]
    omega
end Graph189SmallPrivatePair
end

section
open SimpleGraph Finset Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallPrivatePair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem from_marks (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q})
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) (con : (G.induce (A:Set V)).Connected)
    (minimum : 3 ≤ G.minDegree) (P : Finset V) (sub : P⊆A) (non : P.Nonempty)
    (room : A.card<2*(G.secondSmallestDegree-1)+P.card) :
    ∃a∈P, ∃b, ∃w : G.Walk a b,w.IsPath ∧ (∀ v∈w.support,v∈A) ∧
      A.card ≤ w.support.length+(A.card-(2*G.secondSmallestDegree-2)) := by
  classical
  let k := G.secondSmallestDegree
  let J := G.induce (A:Set V)
  obtain ⟨z,za,others⟩ : ∃z∈A,∀v∈A,v≠z → k ≤ G.degree v := by
    by_cases all : ∀v∈A,k ≤ G.degree v
    · obtain ⟨z,za⟩ := sides.left_nonempty
      exact ⟨z,za,fun v va _ => all v va⟩
    push Not at all
    obtain ⟨z,za,low⟩ := all
    exact ⟨z,za,fun v _ ne => (degree_pair (G:=G) v z ne).resolve_right (not_le.mpr low)⟩
  let z' : A := ⟨z,za⟩
  have two : 2 ≤ J.degree z' := by
    have lost := Graph189CleanSideRoute.loss sides pair free z'
    have m := minimum.trans (G.minDegree_le_degree z)
    change G.degree z ≤ J.degree z'+1 at lost
    omega
  have high (v : A) (ne : v≠z') : k-1 ≤ J.degree v := by
    have lost := Graph189CleanSideRoute.loss sides pair free v
    have deg := others v.val v.property (fun e => ne (Subtype.ext e))
    change G.degree v.val ≤ J.degree v+1 at lost
    omega
  let M := P.subtype (fun v => v∈A)
  have mc : M.card=P.card := by
    change (P.subtype (fun v => v∈A)).card=P.card
    rw [card_subtype,filter_eq_self.mpr sub]
  have zdeg := J.degree_lt_card_verts z'
  change J.degree z' < Fintype.card A at zdeg
  let _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,aM,b,Q,hQ,len⟩ := Graph189MarkedHighEnds.marked con z' two high M
    (card_pos.mp (mc ▸ non.card_pos)) (by change Fintype.card A<2*(k-1)+M.card; rw [Fintype.card_coe,mc]; exact room)
  let f := (Embedding.induce (G:=G) (A:Set V)).toHom
  let r := Q.map f
  refine ⟨f a,show f a∈P from mem_subtype.mp aM,f b,r,hQ.map Subtype.val_injective,?_,?_⟩
  · intro v hv
    rw [show r.support=Q.support.map f from Walk.support_map _ _] at hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  · change Fintype.card A ≤ Q.support.length+(Fintype.card A-2*(k-1)) at len
    rw [Fintype.card_coe] at len
    rw [show r.support=Q.support.map f from Walk.support_map _ _,List.length_map]
    change A.card ≤ Q.support.length+(A.card-(2*k-2))
    omega
end Graph189SmallPrivatePair
end

section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SoleNearestSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
structure Witness (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x i : V) : Prop where
  side : x∈A
  anchor : i∈S
  high : G.secondSmallestDegree ≤ G.degree x
  nonport : ∀ j∈S, ¬G.Adj j x
  two : G.dist i x=2
  unique : ∀ j∈S, G.dist j x=2 → i=j
theorem debit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {x i : V} (w : Witness G A S x i) :
    (B.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 ∧
    ((B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).filter (fun y => ¬G.Adj i y)).card+S.card ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let N := B.filter (G.Adj i)
  let Y := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
  let R := Y.filter (fun y => ¬G.Adj i y)
  have smaller (T : Finset V) (h : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion
    (G:=G) T (h.trans_le sc)
  obtain ⟨v,va,pv⟩ := Graph189TwofoldCover.private_predecessor hc sides.swap w.side w.anchor
    w.two w.nonport w.unique
  have vp : i∈S.filter (G.Adj v) := by rw [pv]; exact mem_singleton_self i
  have vi : G.Adj v i := (mem_filter.mp vp).2
  have nsub : N⊆B := filter_subset _ _
  have nEven : N.filter (fun y => Even (G.dist v y))=N := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,iy⟩ := mem_filter.mp hy
    rw [Graph189PortDifference.cross_two hc sides va yb vi iy]
    decide)
  have left := Graph189BoundaryDebit.even_quota hc sides smaller cap nsub va
  rw [nEven,show Graph189PortLabels.support G S v={i} from pv,card_singleton] at left
  have empty : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨js,e⟩ := mem_filter.mp hj
    exact w.nonport j js e.symm
  have rsub : R⊆B := (filter_subset _ _).trans (filter_subset _ _)
  have rEven : R.filter (fun y => Even (G.dist x y))=R := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨ys,no⟩ := mem_filter.mp hy
    obtain ⟨yb,high⟩ := mem_filter.mp ys
    have near : G.dist y x≤4 := by
      have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=y) (v:=x)).trans
        (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
      have not5 : G.dist y x≠5 := by
        intro d
        rcases five_endpoints hc cap y x d with bad|bad
        · exact (not_lt_of_ge high) bad
        · exact (not_lt_of_ge w.high) bad
      omega
    rw [G.dist_comm (u:=x) (v:=y)]
    by_contra odd
    obtain ⟨j,js,e,d⟩ := Graph189TwofoldCover.odd_noncontact hc sides.swap yb w.side near odd w.nonport
    exact no (by simpa only [w.unique j js d] using e.symm))
  have right := Graph189BoundaryDebit.even_quota hc sides smaller cap rsub w.side
  rw [rEven,empty,card_empty,Nat.add_zero] at right
  exact ⟨left,right⟩
end Graph189SoleNearestSides
end

section
open SimpleGraph Finset Graph189SoleNearestSides
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DeepCommonPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def Deep (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x : V) : Prop :=
  x∈A ∧ G.secondSmallestDegree ≤ G.degree x ∧ ∀i∈S, ¬G.Adj i x
theorem nearest (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {x y : V} (left : Deep G A S x) (right : Deep G B S y) :
    ∃a∈S,G.dist a x=2 ∧ G.dist a y=2 ∧ G.dist x y=4 := by
  have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  have five : G.dist x y≠5 := by
    intro eq
    rcases five_endpoints hc cap x y eq with h|h
    · exact (not_lt_of_ge left.2.1) h
    · exact (not_lt_of_ge right.2.1) h
  obtain ⟨p,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨a,sa,hit⟩ := sides.meets left.1 right.1 p
  have wt := congrArg Walk.length (Walk.take_spec p hit)
  rw [Walk.length_append] at wt
  have l := G.dist_le (p.takeUntil a hit)
  have r := G.dist_le (p.dropUntil a hit)
  rw [G.dist_comm (u:=x) (v:=a)] at l
  have left0 : G.dist a x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut left.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have right0 : G.dist a y≠0 := fun h => Finset.disjoint_left.mp sides.right_cut right.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have left1 : G.dist a x≠1 := fun h => left.2.2 a sa (dist_eq_one_iff_adj.mp h)
  have right1 : G.dist a y≠1 := fun h => right.2.2 a sa (dist_eq_one_iff_adj.mp h)
  exact ⟨a,sa,by omega,by omega,by omega⟩
theorem port_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {p : V}
    (pa : p∈A) (hit : ∀i∈S,G.Adj p i) :
    (B.filter (fun v => ∃i∈S,G.Adj i v)).card ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun v => ∃i∈S,G.Adj i v)
  have out : p∉T := fun h => Finset.disjoint_left.mp sides.apart pa (mem_filter.mp h).1
  have bound := Graph189TwofoldCover.outside_quota cap T out
  rwa [filter_eq_self.mpr (by
    intro v hv
    obtain ⟨vb,i,si,iv⟩ := mem_filter.mp hv
    rw [Graph189PortDifference.cross_two hc sides pa vb (hit i si) iv]
    decide)] at bound
end Graph189DeepCommonPair
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189BalancedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem two_contacts (hc : G.Connected) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (pair : S={p,q}) (nonadj : ¬G.Adj p q) (big : 3*G.secondSmallestDegree+2 < Fintype.card V) :
    2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  obtain ⟨⟨v,va,vp⟩,_⟩ := sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) ps
  obtain ⟨w,vw,pw⟩ := Graph189CleanSideCounts.edge_triangle hc point big vp
  have wa : w∈A := by
    rcases sides.cover w with h|h|h
    · exact h
    · exact (sides.no_cross v va w h vw).elim
    · rcases (show w=p ∨ w=q by simpa [pair] using h) with e|e
      · exact (pw.ne e.symm).elim
      · exact (nonadj (e ▸ pw)).elim
  exact one_lt_card.mpr ⟨v,mem_filter.mpr ⟨va,vp.symm⟩,w,mem_filter.mpr ⟨wa,pw⟩,vw.ne⟩
end Graph189BalancedPair
end

section
open SimpleGraph Finset
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
structure Partition (G : SimpleGraph V) (U : Finset V) (F : V → Finset V) : Prop where
  cover : ∀v,v∈U ↔ ∃i,v∈F i
  separate : ∀i j,i≠j → Disjoint (F i) (F j)
  connected : ∀i,(G.induce (F i:Set V)).Preconnected
def score (F : V → Finset V) : ℕ := ∑i,(F i).card^2
theorem singleton_parts (G : SimpleGraph V) (U : Finset V) :
    Partition G U (fun i => if i∈U then {i} else ∅) := by
  classical
  constructor
  · intro v
    constructor
    · intro hv
      exact ⟨v,by simp [hv]⟩
    rintro ⟨i,hi⟩
    split_ifs at hi with h
    · simpa [(mem_singleton.mp hi)] using h
    simp at hi
  · intro i j ne
    split_ifs <;> simp_all
  · intro i a b
    have ha := a.property
    have hb := b.property
    have eq : a=b := by
      apply Subtype.ext
      split_ifs at ha hb with h <;> simp_all
    subst b
    exact Reachable.refl _
variable [Nonempty V]
theorem exists_optimal (G : SimpleGraph V) :
    ∃a b,∃p : G.Walk a b,∃F : V→Finset V,p.IsPath ∧
    (∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length) ∧
    Partition G p.support.toFinsetᶜ F ∧
    ∀{u v},∀q : G.Walk u v,q.IsPath → q.length=p.length →
      ∀K : V→Finset V,Partition G q.support.toFinsetᶜ K → score K ≤ score F := by
  classical
  obtain ⟨a,b,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) (Classical.arbitrary V)
  let good := (univ : Finset (V→Finset V)).filter (fun F =>
    ∃u v,∃q : G.Walk u v,q.IsPath ∧ q.length=p.length ∧ Partition G q.support.toFinsetᶜ F)
  have non : good.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,a,b,p,hp,rfl,singleton_parts G _⟩⟩
  obtain ⟨F,fg,maximal⟩ := good.exists_max_image score non
  obtain ⟨u,v,q,hq,len,part⟩ := (mem_filter.mp fg).2
  refine ⟨u,v,q,F,hq,fun r hr => (longest r hr).trans_eq len.symm,part,?_⟩
  intro a' b' r hr same K data
  exact maximal K (mem_filter.mpr ⟨mem_univ _,a',b',r,hr,same.trans len,data⟩)
omit [Nonempty V] in
theorem insert_connected {U : Finset V} {x y : V}
    (conn : (G.induce (U:Set V)).Preconnected) (hy : y∈U) (edge : G.Adj x y) :
    (G.induce (insert x U:Set V)).Preconnected := by
  classical
  let T : Set V := insert x U
  let base : T := ⟨y,Set.mem_insert_of_mem _ hy⟩
  have toBase (a : T) : (G.induce T).Reachable a base := by
    rcases (Set.mem_insert_iff.mp a.property) with head|inside
    · exact (show (G.induce T).Adj a base by change G.Adj a.val y; rwa [head]).reachable
    · exact (conn ⟨a,inside⟩ ⟨y,hy⟩).map (G.induceHomOfLE (show (U:Set V)⊆T from Set.subset_insert _ _)).toHom
  intro a b
  exact (toBase a).trans (toBase b).symm
omit [Nonempty V] in
theorem exchange {F : V→Finset V} {U : Finset V} (part : Partition G U F)
    {i j x y z : V} (diff : i≠j) (xi : x∈F i) (outside : y∉U) (zj : z∈F j) (edge : G.Adj y z)
    (noncut : (G.induce ((F i).erase x:Set V)).Preconnected) (order : (F i).card≤(F j).card) :
    ∃K : V→Finset V,Partition G (insert y (U.erase x)) K ∧ score F < score K := by
  classical
  let K (l : V) := if l=i then (F i).erase x else if l=j then insert y (F j) else F l
  have old {v l : V} (h : v∈F l) : v∈U := (part.cover v).mpr ⟨l,h⟩
  have yoff (l : V) : y∉F l := fun h => outside (old h)
  have unique {l l' v : V} (h : v∈F l) (h' : v∈F l') : l=l' := by
    by_contra ne
    exact disjoint_left.mp (part.separate l l' ne) h h'
  have km (l v : V) : v∈K l ↔ (v≠x ∧ v∈F l) ∨ (l=j ∧ v=y) := by
    by_cases li : l=i
    · subst l; simp [K,diff]
    by_cases lj : l=j
    · subst l
      have no : x∉F j := fun h => diff (unique xi h)
      simp [K,li]
      grind
    have no : x∉F l := fun h => li (unique h xi)
    simp [K,li,lj]
    grind
  refine ⟨K,⟨?_,?_,?_⟩,?_⟩
  · intro v
    simp only [mem_insert,mem_erase,km,part.cover]
    grind
  · intro l l' ne
    apply Finset.disjoint_left.mpr
    intro v h h'
    rcases (km l v).mp h with ⟨_,h⟩|⟨lj,vy⟩ <;> rcases (km l' v).mp h' with ⟨_,h'⟩|⟨lj',vy'⟩
    · exact ne (unique h h')
    · exact outside (vy' ▸ old h)
    · exact outside (vy ▸ old h')
    · exact ne (lj.trans lj'.symm)
  · intro l
    by_cases li : l=i
    · rw [show K l = (F i).erase x by simp [K,li]]
      exact noncut
    by_cases lj : l=j
    · rw [show K l = insert y (F j) by simp [K,lj,diff.symm],coe_insert]
      exact insert_connected (part.connected j) zj edge
    rw [show K l = F l by simp [K,li,lj]]
    exact part.connected l
  · let S := (univ.erase i).erase j
    have jin : j∈univ.erase i := mem_erase.mpr ⟨diff.symm,mem_univ _⟩
    have sums (T : V→Finset V) : (∑l∈S,(T l).card^2)+(T j).card^2+(T i).card^2=score T := by
      rw [show (∑l∈S,(T l).card^2)+(T j).card^2=∑l∈univ.erase i,(T l).card^2 from
        sum_erase_add _ (fun l => (T l).card^2) jin]
      exact sum_erase_add _ (fun l => (T l).card^2) (mem_univ _)
    have remain : (∑l∈S,(K l).card^2)=∑l∈S,(F l).card^2 := by
      apply sum_congr rfl
      intro l hl
      simp [K,(mem_erase.mp (mem_erase.mp hl).2).1,(mem_erase.mp hl).1]
    have iCard : (K i).card+1=(F i).card := by simpa [K] using card_erase_add_one xi
    have jCard : (K j).card=(F j).card+1 := by simp [K,diff.symm,yoff j]
    rw [←sums K,←sums F,remain,jCard,←iCard]
    rw [←iCard] at order
    nlinarith
end Graph189OptimalExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_next_contact {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length)
    {F : V→Finset V} (part : Partition G p.support.toFinsetᶜ F)
    {i x w : V} (xi : x∈F i) (wi : w∈F i) {t : ℕ} (valid : t+1 < p.support.length)
    (left : G.Adj (p.getVert t) x) : ¬G.Adj w (p.getVert (t+1)) := by
  classical
  intro edge
  obtain ⟨s,hs⟩ := (part.connected i ⟨x,xi⟩ ⟨w,wi⟩).exists_isPath
  let emb := (Embedding.induce (G:=G) (F i : Set V)).toHom
  let r : G.Walk x w := s.map emb
  have path : r.IsPath := hs.map Subtype.val_injective
  have dis : List.Disjoint r.support p.support := by
    rw [List.disjoint_left]
    intro z hz on
    rw [show r.support=s.support.map emb from Walk.support_map _ _] at hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact (mem_compl.mp ((part.cover _).mpr ⟨i,v.property⟩)) (List.mem_toFinset.mpr on)
  have gap := interval_of_detour p hp longest ⟨t,by omega⟩ ⟨t+1,valid⟩
    (by change t < t+1; omega) r path dis (by simpa only [get_at] using left)
    (by simpa only [get_at] using edge)
  change t+1+r.support.length ≤ t+1 at gap
  have len := r.length_support
  omega
theorem midpoint_low {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length)
    {F : V→Finset V} (part : Partition G p.support.toFinsetᶜ F)
    (optimal : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length=p.length →
      ∀K : V→Finset V,Partition G q.support.toFinsetᶜ K → score K ≤ score F)
    {i x : V} (xi : x∈F i) (noncut : (G.induce ((F i).erase x:Set V)).Preconnected)
    {k : ℕ} (least : ∀j,(∃v∈F j,k ≤ G.degree v) → (F i).card≤(F j).card)
    {t : ℕ} (valid : t+2 < p.support.length)
    (left : G.Adj (p.getVert t) x) (right : G.Adj (p.getVert (t+2)) x)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    G.degree (p.getVert (t+1)) < k := by
  classical
  by_contra! high
  let y := p.getVert (t+1)
  have yon : y∈p.support.toFinset := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have xoff := mem_compl.mp ((part.cover _).mpr ⟨i,xi⟩)
  have ne : x≠y := fun e => xoff (e ▸ yon)
  obtain ⟨u,v,q,hq,len,swap⟩ := swap_contact_midpoint p hp
    (fun h => xoff (List.mem_toFinset.mpr h)) t valid left right
  have newU : q.support.toFinsetᶜ=insert y (p.support.toFinsetᶜ.erase x) := by
    ext z
    rw [swap]
    simp only [mem_compl,mem_insert,mem_erase]
    change (¬(z=x ∨ z≠y ∧ z∈p.support.toFinset)) ↔ z=y ∨ z≠x ∧ z∉p.support.toFinset
    grind
  have yoff : y∉q.support := by
    have h : y∈q.support.toFinsetᶜ := newU ▸ mem_insert_self _ _
    exact fun hy => (mem_compl.mp h) (List.mem_toFinset.mpr hy)
  obtain ⟨⟨z,zo,edge,zh⟩,_⟩ := high_exterior_half q hq
    (fun r hr => (longest r hr).trans_eq len.symm) yoff (quota _) high minimum uniqueLow
  have zout : z∈q.support.toFinsetᶜ := mem_compl.mpr (fun h => zo (List.mem_toFinset.mp h))
  rw [newU] at zout
  have old := (mem_erase.mp ((mem_insert.mp zout).resolve_left edge.ne.symm)).2
  obtain ⟨j,zj⟩ := (part.cover z).mp old
  have diff : i≠j := by
    rintro rfl
    exact no_next_contact p hp longest part xi zj (by omega) left edge.symm
  obtain ⟨K,data,increase⟩ := exchange part diff xi (fun h => mem_compl.mp h yon)
    zj edge noncut (least j ⟨z,zj,zh⟩)
  exact (Nat.not_lt_of_ge (optimal q hq len K (newU ▸ data))) increase
end Graph189OptimalExterior
end

section
open SimpleGraph Finset
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem same_part {U : Finset V} {F : V→Finset V} (part : Partition G U F)
    (best : ∀K : V→Finset V,Partition G U K → score K ≤ score F)
    {i j x y : V} (xi : x∈F i) (yj : y∈F j) (edge : G.Adj x y) : i=j := by
  classical
  by_contra different
  have diff : i≠j := different
  let K (l : V) := if l=i then ∅ else if l=j then F i ∪ F j else F l
  have ki : K i=∅ := by simp [K]
  have kj : K j=F i∪F j := by simp [K,diff.symm]
  have other {l : V} (li : l≠i) (lj : l≠j) : K l=F l := by simp [K,li,lj]
  have unique {l l' v : V} (h : v∈F l) (h' : v∈F l') : l=l' := by
    by_contra ne
    exact Finset.disjoint_left.mp (part.separate l l' ne) h h'
  let dest (l : V) := if l=i then j else l
  have transfer {v l : V} (m : v∈F l) : v∈K (dest l) := by
    by_cases li : l=i
    · subst l; simpa [dest,kj] using (mem_union_left (F j) m)
    by_cases lj : l=j
    · subst l; simpa [dest,diff.symm,kj] using (mem_union_right (F i) m)
    simpa [dest,li,other li lj] using m
  have origin {v l : V} (m : v∈K l) : ∃t,v∈F t ∧ dest t=l := by
    by_cases li : l=i
    · subst l; simp [ki] at m
    by_cases lj : l=j
    · subst l; rw [kj] at m
      rcases mem_union.mp m with h|h
      · exact ⟨i,h,by simp [dest]⟩
      · exact ⟨j,h,by simp [dest,diff.symm]⟩
    exact ⟨l,other li lj ▸ m,by simp [dest,li]⟩
  have next : Partition G U K := by
    constructor
    · intro v
      rw [part.cover]
      constructor
      · rintro ⟨l,m⟩; exact ⟨dest l,transfer m⟩
      rintro ⟨l,m⟩
      obtain ⟨t,ht,_⟩ := origin m
      exact ⟨t,ht⟩
    · intro l l' ne
      apply Finset.disjoint_left.mpr
      intro v vl vl'
      obtain ⟨t,vt,tl⟩ := origin vl
      obtain ⟨s,vs,sl⟩ := origin vl'
      exact ne (tl.symm.trans ((congrArg dest (unique vt vs)).trans sl))
    · intro l
      by_cases li : l=i
      · subst l; rw [ki]; intro z; exact False.elim (notMem_empty _ z.property)
      by_cases lj : l=j
      · subst l
        rw [kj,coe_union]
        exact (G.connected_induce_union (part.connected i) (part.connected j) xi yj edge).preconnected
      rw [other li lj]; exact part.connected l
  let S := (univ.erase i).erase j
  have jin : j∈univ.erase i := mem_erase.mpr ⟨diff.symm,mem_univ _⟩
  have sums (T : V→Finset V) : (∑l∈S,(T l).card^2)+(T j).card^2+(T i).card^2=score T := by
    rw [show (∑l∈S,(T l).card^2)+(T j).card^2=∑l∈univ.erase i,(T l).card^2 from
      sum_erase_add _ (fun l => (T l).card^2) jin]
    exact sum_erase_add _ (fun l => (T l).card^2) (mem_univ _)
  have rem : (∑l∈S,(K l).card^2)=∑l∈S,(F l).card^2 := by
    apply sum_congr rfl
    intro l hl
    rw [other (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]
  have bound := best K next
  rw [←sums K,←sums F,rem,ki,kj,card_union_of_disjoint (part.separate _ _ diff),card_empty] at bound
  have positive := Nat.mul_pos (card_pos.mpr ⟨x,xi⟩) (card_pos.mpr ⟨y,yj⟩)
  nlinarith
end Graph189OptimalExterior
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem shifted_contact (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (out : a ∉ p.support) {i : ℕ} (mark : i∈contactPositions p a) :
    0 < i ∧ i+1 < p.support.length ∧ G.dist a (p.getVert (i-1))=2 ∧ G.dist a (p.getVert (i+1))=2 := by
  obtain ⟨inside,edge⟩ := (mem_contactPositions p a i).mp mark
  have adj : G.Adj p.support[i] a := by rwa [get_at p inside]
  obtain ⟨pos,below⟩ := omitted_contact_internal p hp longest out ⟨i,inside⟩ adj
  change 0 < i at pos
  change i+1 < p.support.length at below
  have ls := p.length_support
  have pred : i-1 < p.support.length := by omega
  have pre (j : ℕ) (inrange : j < p.support.length) (close : j+1=i ∨ i+1=j)
      (step : G.Adj (p.getVert j) (p.getVert i)) : G.dist a (p.getVert j)=2 := by
    have different : a ≠ p.getVert j := by rintro rfl; exact out (p.getVert_mem_support j)
    apply two_step_metric different _ edge.symm step
    intro adjacent
    have other : G.Adj p.support[j] a := by rw [get_at p inrange]; exact adjacent.symm
    rcases close with left | right
    · have bad := omitted_contact_spacing p hp longest out ⟨j,inrange⟩ ⟨i,inside⟩
        (show j < i by omega) other adj
      change j+2 ≤ i at bad
      omega
    · have bad := omitted_contact_spacing p hp longest out ⟨i,inside⟩ ⟨j,inrange⟩
        (show i < j by omega) adj other
      change i+2 ≤ j at bad
      omega
  refine ⟨pos,below,pre _ pred (Or.inl (by omega)) ?_,
    pre _ below (Or.inr rfl) (p.adj_getVert_succ (i:=i) (by omega)).symm⟩
  have e := p.adj_getVert_succ (i:=i-1) (by omega)
  rwa [show i-1+1=i by omega] at e
theorem two_marks_exact (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (out : a ∉ p.support) (quota : (univ.filter (fun z => G.dist a z=2)).card ≤ 3)
    {i j : ℕ} (hi : i∈contactPositions p a) (hj : j∈contactPositions p a) (lt : i < j) :
    i+2=j := by
  classical
  obtain ⟨ir,ie⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨jr,je⟩ := (mem_contactPositions p a j).mp hj
  have sep := omitted_contact_spacing p hp longest out ⟨i,ir⟩ ⟨j,jr⟩ lt
    (by simpa [get_at] using ie) (by simpa [get_at] using je)
  change i+2 ≤ j at sep
  by_contra diff
  obtain ⟨pi,bi,si,ti⟩ := shifted_contact p hp longest out hi
  obtain ⟨pj,bj,sj,tj⟩ := shifted_contact p hp longest out hj
  let W : Finset ℕ := {i-1,i+1,j-1,j+1}
  have card : W.card = 4 := by
    dsimp [W]
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have good (t : ℕ) (h : t∈W) : t < p.support.length ∧ G.dist a (p.getVert t)=2 := by
    simp only [W,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> constructor <;> first | assumption | omega
  have ls := p.length_support
  have inj : Set.InjOn p.getVert ↑W := by
    intro u hu v hv eq
    have := (good u hu).1
    have := (good v hv).1
    exact hp.getVert_injOn (by change u ≤ p.length; omega) (by change v ≤ p.length; omega) eq
  have sub : W.image p.getVert ⊆ univ.filter (fun z => G.dist a z=2) := by
    intro z h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(good t ht).2⟩
  have bad := (card_le_card sub).trans quota
  rw [card_image_of_injOn inj,card] at bad
  omega
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189OptimalExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem shell_count {a b x : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀{u v},∀q : G.Walk u v,q.IsPath → q.length ≤ p.length)
    (out : x∉p.support) {k : ℕ} (C : Finset V) (off : ∀v∈C,v∉p.support)
    (quota : (univ.filter (fun z => G.dist x z=2)).card ≤ k)
    (middle : ∀t,t∈contactPositions p x → t+2∈contactPositions p x → G.degree (p.getVert (t+1)) < k) :
    (C.filter (fun v => G.dist x v=2)).card+2*(contactPositions p x).card ≤
      k+(p.support.toFinset.filter (fun y => G.degree y < k)).card := by
  classical
  let A := contactPositions p x
  let B := A.image (fun i => i-1)
  let D := A.image (fun i => i+1)
  let W := B∪D
  let R := C.filter (fun v => G.dist x v=2)
  let low := p.support.toFinset.filter (fun y => G.degree y < k)
  have shifted {i : ℕ} (hi : i∈A) := shifted_contact p hp longest out hi
  have valid {i : ℕ} (mem : i∈W) : i < p.support.length ∧ G.dist x (p.getVert i)=2 := by
    rcases mem_union.mp mem with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨_,below,dist,_⟩ := shifted hj
      exact ⟨by omega,dist⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(shifted hj).2.1,(shifted hj).2.2.2⟩
  have lens := p.length_support
  have inject : Set.InjOn p.getVert (W:Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid hi).1; omega)
      (by change j ≤ p.length; have := (valid hj).1; omega) eq
  have lowOverlap : (B∩D).image p.getVert⊆low := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_inter.mp hs).1
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_inter.mp hs).2
    change j-1=s at ej
    change i+1=s at ei
    have pos := (shifted hj).1
    have eq : i+2=j := by omega
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),ei ▸ middle i hi (eq ▸ hj)⟩
  have ov := card_le_card lowOverlap
  have sub : ((B∩D : Finset ℕ):Set ℕ)⊆(W:Set ℕ) := fun _ h => mem_union_left _ (mem_inter.mp h).1
  rw [card_image_of_injOn (inject.mono sub)] at ov
  have pred : Set.InjOn (fun i : ℕ => i-1) (A:Set ℕ) := by
    intro i hi j hj h
    have := (shifted hi).1
    have := (shifted hj).1
    change i-1=j-1 at h
    omega
  have counts := card_union_add_card_inter B D
  change W.card+(B∩D).card=B.card+D.card at counts
  rw [show B.card=A.card from card_image_of_injOn pred,
    show D.card=A.card from card_image_of_injective _ (fun i j h => Nat.add_right_cancel h)] at counts
  have dis : Disjoint R (W.image p.getVert) := by
    apply Finset.disjoint_left.mpr
    intro v hr hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact off _ (mem_filter.mp hr).1 (p.getVert_mem_support _)
  have within : R∪W.image p.getVert⊆univ.filter (fun v => G.dist x v=2) := by
    intro v hv
    rcases mem_union.mp hv with hr|hw
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(valid hi).2⟩
  have total := (card_le_card within).trans quota
  rw [card_union_of_disjoint dis,card_image_of_injOn inject] at total
  change R.card+2*A.card ≤ k+low.card
  omega
end Graph189OptimalExterior
end

section
namespace Graph189RootedSplice
open SimpleGraph Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem splice_path (p : G.Walk x y) (hp : p.IsPath)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.support = A ++ q.support ++ B := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  exact ⟨_,_,r,Walk.IsPath.mk' (by rwa [rs]),rs⟩
theorem rooted_gap (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length ∨ root ∈ J := by
  classical
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp A J B split q hq disjoint left right
  by_cases kept : root∈J
  · exact Or.inr kept
  · have member : root∈r.support := by
      rw [rs]
      rw [split] at on
      simp only [List.mem_append] at on ⊢
      tauto
    have max := longest r hr member
    have lhs := r.length_support
    have rhs := p.length_support
    rw [rs] at lhs
    rw [split] at rhs
    simp only [List.length_append] at lhs rhs
    exact Or.inl (by omega)
theorem rooted_interval (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val ∨
      root ∈ (p.support.drop (i.val+1)).take (j.val-(i.val+1)) := by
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
  have bound := rooted_gap p hp on longest _ _ _ split q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  rcases bound with yes|no
  · exact Or.inl (by omega)
  · exact Or.inr no
theorem rooted_contact_internal (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) (i : ℕ) (ri : i < p.support.length) (edge : G.Adj (p.getVert i) a) :
    0 < i ∧ i+1 < p.support.length := by
  classical
  have ext (A B : List V) (split : p.support=A++[]++B)
      (lc : ∀ z∈A.getLast?, G.Adj z a) (rc : ∀ z∈B.head?, G.Adj a z) : False := by
    have s := rooted_gap p hp on longest A [] B split (Walk.nil : G.Walk a a) (by simp)
      (by simpa [List.disjoint_left] using off) lc rc
    simp at s
  constructor
  · by_contra! bad
    obtain rfl : i=0 := by omega
    apply ext [] p.support (by simp) (by simp)
    intro z hz
    rw [List.head?_eq_some_head p.support_ne_nil,p.head_support] at hz
    have eq : x=z := by simpa using hz
    simpa [←eq] using edge.symm
  · by_contra! bad
    have il : i=p.length := by have := p.length_support; omega
    apply ext p.support [] (by simp) ?_ (by simp)
    intro z hz
    rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support] at hz
    have eq : y=z := by simpa using hz
    simpa [il,←eq] using edge
theorem rooted_short_detour (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root ∈ p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {i j : ℕ} (ri : i < p.support.length) (rj : j < p.support.length) (lt : i < j)
    (q : G.Walk a b) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (first : G.Adj (p.getVert i) a) (last : G.Adj b (p.getVert j)) :
    i+1+q.support.length ≤ j ∨ (i+2 ≤ j ∧ (j=i+2 → root=p.getVert (i+1))) := by
  have h := rooted_interval p hp on longest ⟨i,ri⟩ ⟨j,rj⟩ lt q hq dis
    (by simpa [get_at] using first) (by simpa [get_at] using last)
  rcases h with yes|exception
  · exact Or.inl yes
  · change root ∈ (p.support.drop (i+1)).take (j-(i+1)) at exception
    have greater : i+2 ≤ j := by
      by_contra! bad
      have zero : j-(i+1)=0 := by omega
      simp [zero] at exception
    refine Or.inr ⟨greater,?_⟩
    intro h
    have one : j-(i+1)=1 := by omega
    rw [one] at exception
    have valid : i+1 < p.support.length := by omega
    have take : (p.support.drop (i+1)).take 1=[p.support[i+1]] := by
      simpa [List.head?_drop, List.getElem?_eq_getElem valid] using (List.take_one (l:=p.support.drop (i+1)))
    simpa [take, get_at] using exception
end Graph189RootedSplice
end

section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem card_cross_rooted (A B : Finset ℕ) (r : ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨
      (i+2=j ∧ i+1=r) ∨ (j+2=i ∧ j+1=r)) :
    A.card+B.card ≤ (crossIndices A B).card+1 := by
  have ov : (A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1)) ⊆ {r} := by
    intro t ht
    obtain ⟨ht,hw⟩ := Finset.mem_inter.mp ht
    apply Finset.mem_singleton.mpr
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hw
    have := positive i hi
    rcases separated i hi j (Finset.mem_inter.mp hj).2 with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      rcases separated i hi t hb with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      rcases separated i (Finset.mem_inter.mp hi).1 t hb with h | h | h | ⟨h,w⟩ | ⟨h,w⟩ <;> omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  have upper : ((A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1))).card ≤ 1 := by
    simpa using Finset.card_le_card ov
  have sum := Finset.card_union_add_card_inter (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1))
  rw [Finset.card_image_of_injOn inj,Finset.card_image_of_injective _
    (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)] at sum
  rw [crossIndices,Finset.card_union_of_disjoint dis₂]
  omega
theorem own_spacing (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) {i j : ℕ} (hi : i∈contactPositions p a) (hj : j∈contactPositions p a)
    (lt : i < j) : i+2 ≤ j := by
  obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
  have h := rooted_short_detour p hp on longest ri rj lt (Walk.nil : G.Walk a a) (by simp)
    (by simpa [List.disjoint_left] using off) ci cj.symm
  rcases h with yes|no
  · change i+1+1 ≤ j at yes
    omega
  · exact no.1
theorem cross_spacing (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) {i j : ℕ}
    (hi : i∈contactPositions p a) (hj : j∈contactPositions p b) (lt : i < j) :
    i+3 ≤ j ∨ (i+2=j ∧ root=p.getVert (i+1)) := by
  obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
  obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have dis : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl|rfl
    · exact ha h
    · exact hb h
  rcases rooted_short_detour p hp on longest ri rj lt q hq dis ci cj.symm with ok|exception
  · exact Or.inl (by simpa [q] using ok)
  · by_cases h : i+3 ≤ j
    · exact Or.inl h
    · have low := exception.1
      have eq : i+2=j := by omega
      exact Or.inr ⟨eq,exception.2 eq.symm⟩
theorem rooted_cross_positions [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card+1 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact rooted_contact_internal p hp on longest ha i hi hc
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j :=
    own_spacing p hp on longest ha hi hj lt
  obtain ⟨index,valid,eqRoot⟩ := List.mem_iff_getElem.mp on
  have pinned : p.getVert index=root := (get_at p valid).symm.trans eqRoot
  have atRoot (i : ℕ) (range : i < p.support.length) (hi : root=p.getVert i) : i=index :=
    hp.getVert_injOn (by change i ≤ p.length; have := p.length_support; omega)
      (by change index ≤ p.length; have := p.length_support; omega) (hi.symm.trans pinned.symm)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) : i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨
      (i+2=j ∧ i+1=index) ∨ (j+2=i ∧ j+1=index) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rcases cross_spacing p hp on longest ha hb ab hi hj lt with h|⟨h,rootAt⟩
      · exact Or.inr (Or.inl h)
      · have limit := ((mem_contactPositions p b j).mp hj).1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,atRoot _ (by omega) rootAt⟩)))
    · exact Or.inl eq
    · rcases cross_spacing p hp on longest hb ha ab.symm hj hi gt with h|⟨h,rootAt⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · have limit := ((mem_contactPositions p a i).mp hi).1
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,atRoot _ (by omega) rootAt⟩)))
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bound
  exact (card_cross_rooted A B index (fun i h => (inside i h).1) separate).trans (by omega)
theorem rooted_single_shift [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact rooted_contact_internal p hp on longest ha i ri ci
  have spaced (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j :=
    own_spacing p hp on longest ha hi hj lt
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189RootedSplice
end

section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem rooted_contact_degree_raw (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+2+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := rooted_cross_positions p hp on longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card+1 at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+2+C.card
  omega
theorem rooted_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := rooted_contact_degree_raw p hp on longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+2+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+1+(A \ P).card
  omega
theorem exact_quota {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V) {k : ℕ} (cap : G.distEven a ≤ k+1) :
    (exactTwo G a).card ≤ k := by
  classical
  let T := exactTwo G a
  have missing : a ∉ T := by
    intro h
    have two : G.dist a a=2 := (mem_filter.mp h).2
    simp at two
  have cover : insert a T ⊆ univ.filter (fun z => Even (G.dist a z)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · simp
    · rw [show G.dist a v=2 from (mem_filter.mp h).2]; decide
  have sz := card_le_card cover
  rw [card_insert_of_notMem missing] at sz
  change T.card+1 ≤ G.distEven a at sz
  change T.card ≤ k
  omega
theorem rooted_half_exterior [Nontrivial V] (root : V) (least : G.degree root=G.minDegree)
    (p : G.Walk x y) (hp : p.IsPath) (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    {a : V} (off : a∉p.support) (positive : 1 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G) :
    G.secondSmallestDegree/2 ≤ (G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let k := G.secondSmallestDegree
  have high (b : V) (hb : b ∉ p.support) : k ≤ G.degree b := by
    have different : b≠root := fun h => hb (h ▸ on)
    rcases degree_pair (G:=G) b root different with h|h
    · exact h
    · rw [least] at h
      exact h.trans (G.minDegree_le_degree b)
  have quota : (exactTwo G a).card ≤ k := exact_quota a (cap a)
  have neighbors := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [G.card_neighborFinset_eq_degree] at neighbors
  have ha := high a off
  have existsEdge : ∃ b, G.Adj a b ∧ b∉p.support := by
    by_contra! allOn
    have inside : G.neighborFinset a ⊆ p.support.toFinset := fun b hb =>
      List.mem_toFinset.mpr (allOn b ((G.mem_neighborFinset _ _).mp hb))
    have counts := contact_card_neighbors p hp a
    rw [Finset.inter_eq_left.mpr inside,G.card_neighborFinset_eq_degree] at counts
    have pos : (contactPositions p a).Nonempty := Finset.card_pos.mp (by rw [counts]; omega)
    have charge := rooted_single_shift p hp on longest off pos
    have sub : p.support.toFinset.filter (fun v => G.dist a v=2) ⊆ exactTwo G a :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    rw [counts] at charge
    have := (Finset.card_le_card sub).trans quota
    omega
  obtain ⟨b,ab,out⟩ := existsEdge
  have bound := rooted_contact_degree p hp on longest off out ab (k:=k) quota
  have hb := high b out
  change k/2 ≤ _
  omega
theorem rooted_omission [Nontrivial V] (root : V) (least : G.degree root = G.minDegree)
    (notTrace : ¬ Traceable G)
    (positive : 1 ≤ G.secondSmallestDegree) (cap : EvenBoundRight G)
    (p : G.Walk x y) (hp : p.IsPath) (on : root∈p.support) :
    p.support.length+G.secondSmallestDegree/2+1 ≤ Fintype.card V := by
  classical
  let Good (m : ℕ) := ∃ a b, ∃ q : G.Walk a b, q.IsPath ∧ root∈q.support ∧ q.length=m
  have base : Good 0 := ⟨root,root,.nil,by simp,by simp,rfl⟩
  obtain ⟨u,v,q,hq,kept,len⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  have longest {u v} (r : G.Walk u v) (hr : r.IsPath) (inside : root∈r.support) : r.length ≤ q.length := by
    rw [len]
    have h := r.length_support
    have bound := hr.support_nodup.length_le_card
    exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,inside,rfl⟩)
  obtain ⟨a,ha⟩ : ∃ a, a∉q.support := by
    by_contra! allIn
    exact notTrace ⟨u,v,q,hq.isHamiltonian_of_mem allIn⟩
  have half := rooted_half_exterior root least q hq kept longest ha positive cap
  let W := G.neighborFinset a \ q.support.toFinset
  have no : a∉W := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
  have new := card_outside_add_path q hq (insert a W) (by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ha
    · exact fun hv => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv))
  rw [card_insert_of_notMem no] at new
  change G.secondSmallestDegree/2 ≤ W.card at half
  have max := longest p hp on
  have qlen := q.length_support
  have plen := p.length_support
  omega
end Graph189RootedSplice
end
