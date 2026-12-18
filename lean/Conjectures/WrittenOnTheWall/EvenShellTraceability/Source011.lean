import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source010

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle Graph189LayerCover
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem hamilton_connected_rooted_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z)
    (half : 2*G.degree z ≤ G.secondSmallestDegree) (cap : EvenBoundRight G)
    {u v : {b : V | b≠z}} (r : (G.induce {b : V | b≠z}).Walk u v) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    U.card ≤ G.secondSmallestDegree+1-G.degree z ∧
    ∀ a b : U, a≠b → ∃ p : (G.induce (U : Set V)).Walk a b, p.IsHamiltonian := by
  classical
  intro U
  let k := G.secondSmallestDegree
  let d := G.degree z
  have equal : U.card+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have miss {i j} (p : G.Walk i j) (hp : p.IsPath) (hz : z∈p.support) :
       p.support.length+U.card ≤ Fintype.card V := by
    have h := longest p hp hz
    have p1 := p.length_support
    have q1 := q.length_support
    omega
  have lower := order_of_rooted_gap z (by omega) miss r hr
  have upper := Graph189LayerCutoff.order_of_small_degree G connected z G.secondSmallestDegree cap (by omega)
  change (d+1)*(U.card+1) ≤ Fintype.card V at lower
  change Fintype.card V≤1+d+k+d*(k+1-d) at upper
  change 2*d ≤ k at half
  change 3 ≤ d at three
  have small : U.card ≤ k+1-d := by
    by_contra! large
    have lim : k+1-d+2 ≤ U.card+1 := by omega
    have count := (Nat.mul_le_mul_left (d+1) lim).trans lower
    have eq : k+1-d+d=k+1 := by omega
    nlinarith
  refine ⟨small,?_⟩
  intro a b ne
  let H := G.induce (U : Set V)
  have high (i : U) : k/2 ≤ H.degree i := by
    have out : i.val∉q.support := fun h => (mem_sdiff.mp i.property).2 (List.mem_toFinset.mpr h)
    have h := rooted_half_exterior z least q hq on longest out (by omega) cap
    have same : ((G.neighborFinset i.val).filter (fun w => w∈(U : Set V)))=G.neighborFinset i.val \ q.support.toFinset := by
      ext w
      simp [U]
    change _ ≤ (G.induce (U : Set V)).degree i
    rwa [degree_induce_filter,same]
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (le_top : H≤⊤) _ (Graph189TerminalLeafClosure.complete_prescribed a b ne)
  intro i j _ _
  have hi := high i
  have hj := high j
  have size : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  omega
theorem near_spanning_rooted_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    {u v : {b : V | b≠z}} (r : (G.induce {b : V | b≠z}).Walk u v) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    2*G.degree z ≤ G.secondSmallestDegree ∧ U.card ≤ G.secondSmallestDegree+1-G.degree z ∧
    ∀ a b : U, a≠b → ∃ p : (G.induce (U : Set V)).Walk a b, p.IsHamiltonian := by
  classical
  have half : 2*G.degree z ≤ G.secondSmallestDegree := by
    by_contra! bad
    have high (u : V) : G.secondSmallestDegree<2*G.degree u := by
      have := G.minDegree_le_degree u
      omega
    have impossible := deletion_gap z r hr.isPath (high_min_all_paths_gap notTrace k5 cap high)
    simp [hr.mem_support] at impossible
  exact ⟨half,hamilton_connected_rooted_exterior connected z least three half cap r hr q hq on longest⟩
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem kept_gap (p : G.Walk x y) (hp : p.IsPath) {root : V}
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B) (kept : root∈A ∨ root∈B)
    (q : G.Walk a b) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp A J B split q hq dis left right
  have still : root∈r.support := by
    rw [rs]
    simp only [List.mem_append]
    tauto
  have bound := longest r hr still
  have rl := r.length_support
  have pl := p.length_support
  rw [rs] at rl
  rw [split] at pl
  simp only [List.length_append] at rl pl
  omega
theorem in_take (L : List V) (r j : ℕ) (hr : r < L.length) (before : r < j) :
    L[r] ∈ L.take j :=
  List.mem_take_iff_getElem.mpr ⟨r,by omega,rfl⟩
theorem in_drop (L : List V) (r j : ℕ) (hr : r < L.length) (after : j ≤ r) :
    L[r] ∈ L.drop j := by
  refine List.mem_drop_iff_getElem.mpr ⟨r-j,by omega,?_⟩
  simp [Nat.add_sub_of_le after]
theorem kept_prefix (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : i.val ≤ root.val) (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := kept_gap p hp longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (Or.inr (in_drop _ _ _ root.isLt side)) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem kept_suffix (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : root.val≤ i.val) (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := kept_gap p hp longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (Or.inl (in_take _ _ _ root.isLt (by omega))) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
theorem kept_interval (p : G.Walk x y) (hp : p.IsPath)
    (root : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[root.val]∈r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (side : root.val≤ i.val ∨ j.val ≤ root.val) (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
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
  have bound := kept_gap p hp longest _ _ _ split
    (side.elim (fun h => Or.inl (in_take _ _ _ root.isLt (by omega))) (fun h => Or.inr (in_drop _ _ _ root.isLt h))) q hq disjoint (by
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
theorem pack_marks (A : Finset ℕ) (r n m : ℕ)
    (inRange : ∀ i∈A, i < n) (before : ∀ i∈A, i ≤ r → m≤ i)
    (after : ∀ i∈A, r < i → i+m < n)
    (apart : ∀ i∈A, ∀ j∈A, i < j → (j ≤ r ∨ r≤ i) → i+m < j) :
    A.card*(m+1) ≤ n := by
  let position (q : A × Fin (m+1)) := if q.1.val ≤ r then q.1.val-q.2.val else q.1.val+q.2.val
  have bound (q : A × Fin (m+1)) : position q < n := by
    have iq := inRange q.1 q.1.property
    have qt := q.2.isLt
    dsimp [position]
    split <;> rename_i side
    · omega
    · have last := after q.1 q.1.property (by omega)
      omega
  let f (q : A × Fin (m+1)) : Fin n := ⟨position q,bound q⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩ ⟨⟨j,hj⟩,⟨b,hb⟩⟩ eq
    have same := congrArg Fin.val eq
    change (if i ≤ r then i-a else i+a)=(if j ≤ r then j-b else j+b) at same
    have earlier (x y : ℕ) (hx : x∈A) (hy : y∈A) (lt : x < y) : (y ≤ r ∨ r ≤ x) → x+m < y :=
      apart x hx y hy lt
    by_cases l : i ≤ r <;> by_cases rr : j ≤ r <;> simp [l,rr] at same
    · have il := before i hi l
      have jl := before j hj rr
      have eqi : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · have := earlier i j hi hj h (Or.inl rr); omega
        · exact h
        · have := earlier j i hj hi h (Or.inl l); omega
      have eqt : a=b := by omega
      subst j; subst b; rfl
    · omega
    · omega
    · have eqi : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · have := earlier i j hi hj h (Or.inr (by omega)); omega
        · exact h
        · have := earlier j i hj hi h (Or.inr (by omega)); omega
      have eqt : a=b := by omega
      subst j; subst b; rfl
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj
theorem rooted_mark_order (p : G.Walk x y) (hp : p.IsPath) {root : V} (on : root∈p.support)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → root∈r.support → r.length ≤ p.length)
    (A : Finset ℕ) (port : A → V) (inside : ∀ i : A, i.val < p.support.length)
    (attach : ∀ i : A, G.Adj (p.getVert i.val) (port i)) (m : ℕ)
    (routes : ∀ i j : A, i≠j → ExteriorRoute p (port i) (port j) m)
    (left : ∀ i : A, ∃ a, ExteriorRoute p a (port i) m)
    (right : ∀ i : A, ∃ b, ExteriorRoute p (port i) b m) :
    A.card*(m+1) ≤ p.support.length := by
  obtain ⟨r,valid,eq⟩ := List.mem_iff_getElem.mp on
  let R : Fin p.support.length := ⟨r,valid⟩
  have max {u v} (q : G.Walk u v) (hq : q.IsPath) (hr : p.support[R.val]∈q.support) :
      q.length ≤ p.length := longest q hq (eq ▸ hr)
  apply pack_marks A r _ _ (fun i hi => inside ⟨i,hi⟩)
  · intro i hi lr
    obtain ⟨a,q,hq,hd,sz⟩ := left ⟨i,hi⟩
    have h := kept_prefix p hp R max ⟨i,inside ⟨i,hi⟩⟩ q hq hd lr
      (by simpa [get_at] using (attach ⟨i,hi⟩).symm)
    exact sz.trans h
  · intro i hi lr
    obtain ⟨b,q,hq,hd,sz⟩ := right ⟨i,hi⟩
    have h := kept_suffix p hp R max ⟨i,inside ⟨i,hi⟩⟩ q hq hd (by exact lr.le)
      (by simpa [get_at] using attach ⟨i,hi⟩)
    change i+1+q.support.length ≤ p.support.length at h
    omega
  · intro i hi j hj lt side
    have neq : (⟨i,hi⟩ : A) ≠ ⟨j,hj⟩ := fun h => lt.ne (congrArg Subtype.val h)
    obtain ⟨q,hq,hd,sz⟩ := routes _ _ neq
    have h := kept_interval p hp R max ⟨i,inside ⟨i,hi⟩⟩ ⟨j,inside ⟨j,hj⟩⟩ lt q hq hd side.symm
      (by simpa [get_at] using attach ⟨i,hi⟩) (by simpa [get_at] using (attach ⟨j,hj⟩).symm)
    change i+1+q.support.length ≤ j at h
    omega
end Graph189RootedSplice
open SimpleGraph Finset
namespace Graph189RootedSplice
open Graph189ExteriorGap Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem rooted_matching_order {x y : V} (q : G.Walk x y) (hq : q.IsPath) {z : V} (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length)
    (U : Finset V) (out : ∀ w∈U, w∉q.support) (many : 1 < U.card)
    (HC : ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian)
    (A : Finset U) (f : A ↪ ℕ) (good : ∀ i, f i∈contactPositions q i.val.val) :
    U.card+A.card*(U.card+1) ≤ Fintype.card V := by
  classical
  let M := (univ : Finset A).map f
  have cnt : M.card=A.card := by simp [M]
  have repr (i : M) : ∃ w : A, f w=i.val := by
    obtain ⟨a,_,h⟩ := mem_map.mp i.property
    exact ⟨a,h⟩
  let w (i : M) := (repr i).choose
  have identify (i : M) : f (w i)=i.val := (repr i).choose_spec
  have edge (i : M) : i.val < q.support.length ∧ G.Adj (q.getVert i.val) (w i).val.val := by
    have pos := (mem_contactPositions q (w i).val.val _).mp (good (w i))
    rwa [identify] at pos
  have route (i j : U) (ne : i≠j) : ExteriorRoute q i.val j.val U.card := by
    obtain ⟨p,hp⟩ := HC i j ne
    exact route_of_induced_hamilton q U out hp
  have another (i : U) : ∃ j : U, j≠i := by
    obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp many
    by_cases eq : s=i.val
    · exact ⟨⟨t,ht⟩,fun h => ne (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨s,hs⟩,fun h => eq (congrArg Subtype.val h)⟩
  have packed := rooted_mark_order q hq on longest M (fun i => (w i).val.val) (fun i => (edge i).1)
    (fun i => (edge i).2) U.card (fun i j ne => route _ _ (by
      intro same
      have ww : w i=w j := Subtype.ext same
      exact ne (Subtype.ext ((identify i).symm.trans ((congrArg f ww).trans (identify j))))))
    (fun i => by obtain ⟨j,ne⟩ := another (w i).val; exact ⟨j.val,route _ _ ne⟩)
    (fun i => by obtain ⟨j,ne⟩ := another (w i).val; exact ⟨j.val,route _ _ ne.symm⟩)
  rw [cnt] at packed
  have all := card_outside_add_path q hq U out
  omega
theorem exterior_contact_minimum {x y : V} (q : G.Walk x y) (hq : q.IsPath) {z : V} (on : z∈q.support)
    (least : G.degree z=G.minDegree) :
    let U := univ \ q.support.toFinset
    ∀ w : U, G.secondSmallestDegree+1-U.card ≤ (contactPositions q w.val).card := by
  intro U w
  let k := G.secondSmallestDegree
  let m := U.card
  have out (w : V) (hw : w∈U) : w∉q.support := fun h => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
  have wz : w.val≠z := fun h => out _ w.property (h ▸ on)
  have degree : k ≤ G.degree w.val := by
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) w.val z wz with h|h
    · exact h
    · rw [least] at h
      exact h.trans (G.minDegree_le_degree _)
  have size := card_le_card (show G.neighborFinset w.val \ q.support.toFinset ⊆ U.erase w.val from by
    intro y hy
    have h := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h.1).ne.symm,mem_sdiff.mpr ⟨mem_univ _,h.2⟩⟩)
  have cut := card_erase_add_one w.property
  have part := card_sdiff_add_card_inter (G.neighborFinset w.val) q.support.toFinset
  rw [G.card_neighborFinset_eq_degree] at part
  rw [contact_card_neighbors q hq w.val]
  change (U.erase w.val).card+1=m at cut
  change k+1-m ≤ _
  by_cases pos : m ≤ k+1 <;> omega
theorem rooted_matching_cone_order (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    let u := G.secondSmallestDegree+1-U.card
    G.degree z ≤ u ∧ u ≤ U.card ∧
    ∀ l, l ≤ u → (l+1)*(G.secondSmallestDegree-l+2)-1 ≤ Fintype.card V := by
  classical
  intro U u
  obtain ⟨half,small,HC⟩ := near_spanning_rooted_exterior connected z least three k5 notTrace cap r hr q hq on longest
  change U.card ≤ G.secondSmallestDegree+1-G.degree z at small
  change ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian at HC
  let k := G.secondSmallestDegree
  let m := U.card
  have num : m+u=k+1 := by change m+(k+1-m)=k+1; change m ≤ k+1-G.degree z at small; omega
  have equal : m+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have skip := rooted_omission z least notTrace (by omega) cap q hq on
  change q.support.length+k/2+1 ≤ Fintype.card V at skip
  change m ≤ k+1-G.degree z at small
  have many : 1 < U.card := by change 1 < m; change 5 ≤ k at k5; omega
  have um : u ≤ m := by omega
  refine ⟨by omega,um,?_⟩
  intro l le
  obtain ⟨A,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset U)) (show u≤(univ : Finset U).card by simpa using um)
  have high := exterior_contact_minimum q hq on least
  obtain ⟨f,good⟩ := hall_on_dense_vertices (fun w : U => contactPositions q w.val) u A size (fun w _ => high w)
  have packed := rooted_matching_order q hq on longest U (fun w hw h => (mem_sdiff.mp hw).2
    (List.mem_toFinset.mpr h)) many HC A f good
  rw [size] at packed
  change m+u*(m+1) ≤ Fintype.card V at packed
  obtain ⟨d,du⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨e,em⟩ := Nat.exists_eq_add_of_le (le.trans um)
  have eq : k-l+2=l+d+e+1 := by omega
  change (l+1)*(k-l+2)-1 ≤ Fintype.card V
  rw [eq]
  rw [du,em] at packed
  have h : (l+1)*(l+d+e+1) ≤ Fintype.card V+1 := by nlinarith [Nat.zero_le (d*e)]
  omega
omit [Nontrivial V] [DecidableEq V] in
theorem exists_longest_containing (G : SimpleGraph V) (root : V) :
    ∃ x y, ∃ q : G.Walk x y, q.IsPath ∧ root∈q.support ∧
      ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → root∈r.support → r.length ≤ q.length := by
  classical
  let Good (m : ℕ) := ∃ a b, ∃ q : G.Walk a b, q.IsPath ∧ root∈q.support ∧ q.length=m
  have base : Good 0 := ⟨root,root,.nil,by simp,by simp,rfl⟩
  obtain ⟨u,v,q,hq,kept,len⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨u,v,q,hq,kept,?_⟩
  intro a b r hr inside
  rw [len]
  have h := r.length_support
  have bound := hr.support_nodup.length_le_card
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨a,b,r,hr,inside,rfl⟩)
end Graph189RootedSplice
open SimpleGraph Finset
namespace Graph189RootedSplice
open Graph189ExteriorGap Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem forced_uniform {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
    (links : L → Finset R) (u : ℕ) (many : u < Fintype.card L) (high : ∀ a, u≤(links a).card)
    (no : ∀ A : Finset L, ∀ f : A ↪ R, (∀ i, f i∈links i.val) → A.card ≤ u) :
    ∃ T : Finset R, T.card=u ∧ ∀ a, links a=T := by
  classical
  let T := univ.biUnion links
  have sub (a : L) : links a⊆T := fun _ h => mem_biUnion.mpr ⟨a,mem_univ _,h⟩
  obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have lb := (high x).trans (card_le_card (sub x))
  have upper : T.card ≤ u := by
    by_contra! big
    have hall (S : Finset L) : S.card ≤ (S.biUnion links).card + (Fintype.card L-(u+1)) := by
      by_cases emp : S=∅
      · simp [emp]
      by_cases all : S=univ
      · simpa [all,T] using (show Fintype.card L ≤ T.card+(Fintype.card L-(u+1)) by omega)
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      have d := (high a).trans (card_le_card (show links a⊆S.biUnion links from
        fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩))
      have small : S.card < Fintype.card L := by
        simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,all⟩)
      omega
    obtain ⟨A,sz,f,h⟩ := hall_at_least links (u+1) many hall
    have := no A f h
    omega
  exact ⟨T,by omega,fun a => eq_of_subset_of_card_le (sub a) (upper.trans (high a))⟩
theorem common_marks_of_large_exterior (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (notTrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    let u := G.secondSmallestDegree+1-U.card
    u < U.card → ∃ T : Finset ℕ, T.card=u ∧ ∀ w : U, contactPositions q w.val=T := by
  classical
  intro U u large
  obtain ⟨half,small,HC⟩ := near_spanning_rooted_exterior connected z least three k5 notTrace cap r hr q hq on longest
  change U.card ≤ G.secondSmallestDegree+1-G.degree z at small
  change ∀ i j : U, i≠j → ∃ p : (G.induce (U : Set V)).Walk i j, p.IsHamiltonian at HC
  let m := U.card
  let k := G.secondSmallestDegree
  let d := G.degree z
  have num : m+u=k+1 := by change m+(k+1-m)=k+1; change m ≤ k+1-d at small; omega
  have equal : m+q.support.length=Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have skip := rooted_omission z least notTrace (by omega) cap q hq on
  change q.support.length+k/2+1 ≤ Fintype.card V at skip
  change 2*d ≤ k at half
  change m ≤ k+1-d at small
  change 3 ≤ d at three
  have du : d ≤ u := by omega
  have dm : d < m := by omega
  have bound := Graph189LayerCutoff.order_of_small_degree G connected z k cap (by omega)
  change Fintype.card V≤1+d+k+d*(k+1-d) at bound
  have upp : Fintype.card V ≤ m+u+d+m*u := by
    have prod : d*(k+1-d) ≤ m*u := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le dm.le
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le du
      have eq : k+1-d=d+a+b := by omega
      rw [ha,hb,eq]
      nlinarith [Nat.zero_le (a*b)]
    omega
  have high (w : U) : u≤(contactPositions q w.val).card := exterior_contact_minimum q hq on least w
  apply forced_uniform (fun w : U => contactPositions q w.val) u (by simpa using large) high
  intro A f good
  have many : 1 < U.card := by change 1 < m; omega
  have packed := rooted_matching_order q hq on longest U (fun w hw h => (mem_sdiff.mp hw).2
    (List.mem_toFinset.mpr h)) many HC A f good
  change m+A.card*(m+1) ≤ Fintype.card V at packed
  by_contra! big
  have psize := Nat.mul_le_mul_right (m+1) (show u+1 ≤ A.card by omega)
  nlinarith only [packed,equal,upp,dm,psize]
omit [Nontrivial V] in
theorem clique_of_exact_contacts {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (U : Finset V) (complete : ∀ a, a∈U ↔ a∉p.support) {k u : ℕ}
    (balance : U.card+u=k+1) (degree : ∀ a∈U, k ≤ G.degree a)
    (exactContacts : ∀ a∈U, (contactPositions p a).card=u) :
    ∀ a∈U, ∀ b∈U, a≠b → G.Adj a b := by
  intro a ha b hb ne
  let D := G.neighborFinset a \ p.support.toFinset
  have sub : D⊆U.erase a := by
    intro x hx
    obtain ⟨adj,off⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset a x).mp adj).ne.symm,
      (complete x).mpr (fun h => off (List.mem_toFinset.mpr h))⟩
  have split := card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [←contact_card_neighbors p hp a,exactContacts a ha,G.card_neighborFinset_eq_degree] at split
  have one := card_erase_add_one ha
  have high := degree a ha
  change D.card+u=G.degree a at split
  have eq := eq_of_subset_of_card_le sub (by omega)
  have inside := mem_erase.mpr ⟨ne.symm,hb⟩
  rw [←eq] at inside
  exact (G.mem_neighborFinset a b).mp (mem_sdiff.mp inside).1
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] in
theorem connectivity_le_degree (v : V) : G.vertexConnectivity ≤ G.degree v := by
  classical
  let N := G.neighborFinset v
  let U := (N : Set V)ᶜ
  have hn := Fintype.one_lt_card (α:=V)
  unfold vertexConnectivity
  rw [if_neg (by omega : ¬Fintype.card V≤1)]
  apply Nat.sInf_le
  refine ⟨N,G.card_neighborFinset_eq_degree _,?_⟩
  by_cases eq : N.card=Fintype.card V-1
  · exact Or.inr eq
  left
  have count : Fintype.card U=Fintype.card V-N.card := by
    change Fintype.card {z : V // ¬z∈N}=Fintype.card V-N.card
    rw [Fintype.card_subtype_compl (fun z : V => z∈N), Fintype.card_coe]
  have bound := G.degree_lt_card_verts v
  have card : N.card=G.degree v := G.card_neighborFinset_eq_degree _
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have off : v∈U := fun e => G.irrefl ((G.mem_neighborFinset _ _).mp e)
  intro con
  obtain ⟨b,edge⟩ := con.preconnected.exists_adj_of_nontrivial (⟨v,off⟩ : U)
  exact b.property ((G.mem_neighborFinset _ _).mpr edge)
theorem exact_near_counterexample (hc : G.Connected)
    (cap : MaxEvenBound G)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    (z : V) (least : G.degree z=G.minDegree)
    (fail : ¬ Traceable G)
    {u v : {b : V | b≠z}} (p : (G.induce {b : V | b≠z}).Walk u v) (hp : p.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ r : G.Walk c d, r.IsPath → z∈r.support → r.length ≤ q.length) :
    let U := univ \ q.support.toFinset
    G.degree z=G.vertexConnectivity ∧ U.card=G.secondSmallestDegree+1-G.vertexConnectivity ∧
    (∃ T : Finset ℕ, T.card=G.vertexConnectivity ∧ ∀ i : U, Graph189ExteriorGap.contactPositions q i.val=T) ∧
    ∀ a∈U, ∀ b∈U, a≠b → G.Adj a b := by
  classical
  intro U
  let k := G.secondSmallestDegree
  let s := G.vertexConnectivity
  let u := k+1-U.card
  let n := Fintype.card V
  have point (a : V) : G.distEven a ≤ G.secondSmallestDegree+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ a))).trans cap
    omega
  have sd : s ≤ G.degree z := connectivity_le_degree z
  change 5 ≤ s at hs
  change 26 ≤ k at hk
  have three : 3 ≤ G.degree z := by omega
  obtain ⟨su,um,order⟩ := rooted_matching_cone_order hc z least three (by exact (by omega : 5 ≤ k)) fail point p hp q hq on longest
  change G.degree z ≤ u at su
  change u ≤ U.card at um
  change ∀ l, l ≤ u → (l+1)*(k-l+2)-1 ≤ n at order
  have sr : 3*s < k := ratio
  have signed (l : ℕ) (room : l ≤ k) (le : l ≤ u) : ((l:ℤ)+1)*((k:ℤ)-l+2)-1 ≤ n := by
    have lower := order l le
    have bound : (l+1)*(k-l+2) ≤ n+1 := by omega
    have cast : ((l:ℤ)+1)*((↑(k-l) : ℤ)+2)≤(n:ℤ)+1 := by exact_mod_cast bound
    rw [Nat.cast_sub room] at cast
    omega
  have exactU : u=s := by
    by_contra neq
    have base := signed s (by omega) (by omega)
    have lift := signed (s+1) (by omega) (by omega)
    push_cast at lift
    apply fail
    apply Graph189StructuralConclusion.traceable_of_structural_lower_bounds hc cap deletion hs hk ratio
    · exact base
    · intro _ _ _
      let d : ℤ := Graph189EffectiveDeficit.effectiveDeficit G
      change ((s:ℤ)+2)*((k:ℤ)-d-s+1)-1≤(n:ℤ)
      have loss : 0≤((s:ℤ)+2)*d := mul_nonneg (by positivity) (Int.natCast_nonneg _)
      linarith only [lift,loss]
  have dEq : G.degree z=s := by omega
  have mEq : U.card=k+1-s := by
    change k+1-U.card=s at exactU
    omega
  have many : u < U.card := by omega
  obtain ⟨T,size,same⟩ := common_marks_of_large_exterior hc z least three (by exact (by omega : 5 ≤ k)) fail point p hp q hq on longest many
  refine ⟨dEq,mEq,⟨T,size.trans exactU,same⟩,?_⟩
  apply clique_of_exact_contacts q hq U (fun a => by simp [U]) (k:=k) (u:=u) (by omega) _ _
  · intro a ha
    have az : a≠z := fun h => (mem_sdiff.mp ha).2 (List.mem_toFinset.mpr (h ▸ on))
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a z az with h|h
    · exact h
    · rw [least] at h
      exact h.trans (G.minDegree_le_degree _)
  · intro a ha
    rw [same ⟨a,ha⟩]
    exact size
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y : V}
structure TightGap (p : G.Walk x y) (z : V) (m : ℕ) where
  left : List V
  block : List V
  right : List V
  split : p.support = left ++ block ++ right
  size : block.length = m
  before : ∀ t∈left.getLast?, G.Adj t z
  after : ∀ t∈right.head?, G.Adj z t
  unmarked : ∀ t∈block, ¬G.Adj z t
  boundary : ∃ b, b∈left++right ∧ G.Adj z b ∧ ∃ t∈block, G.Adj b t
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def pathSegment (p : G.Walk x y) (lo hi : ℕ) : List V := (p.support.drop lo).take (hi-lo)
theorem segment_split (p : G.Walk x y) (lo hi : ℕ) (ordered : lo ≤ hi) :
    p.support = p.support.take lo ++ pathSegment p lo hi ++ p.support.drop hi := by
  rw [pathSegment,←List.take_add,Nat.add_sub_of_le ordered,List.take_append_drop]
theorem segment_size (p : G.Walk x y) {lo hi : ℕ} (endBound : hi ≤ p.support.length) :
    (pathSegment p lo hi).length=hi-lo := by
  simp only [pathSegment,List.length_take,List.length_drop]
  exact Nat.min_eq_left (Nat.sub_le_sub_right endBound lo)
theorem segment_member (p : G.Walk x y) {lo hi : ℕ} (endBound : hi ≤ p.support.length) (w : V) :
    w∈pathSegment p lo hi ↔ ∃ j, lo ≤ j ∧ j < hi ∧ p.getVert j=w := by
  constructor
  · intro member
    obtain ⟨r,hr,eq⟩ := List.mem_take_iff_getElem.mp member
    have range : r < (p.support.drop lo).length := by omega
    have bound : lo+r < p.support.length := by simp only [List.length_drop] at range; omega
    rw [List.getElem_drop] at eq
    exact ⟨lo+r,by omega,by omega,(get_at p bound).symm.trans eq⟩
  · rintro ⟨j,l,r,rfl⟩
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j-lo,?_,?_⟩
    · simp only [List.length_drop]
      omega
    · rw [List.getElem_drop]
      simpa [Nat.add_sub_of_le l] using get_at p (r.trans_le endBound)
theorem disjoint_segments (p : G.Walk x y) (hp : p.IsPath) {l₁ h₁ l₂ h₂ : ℕ}
    (end₁ : h₁ ≤ p.support.length) (end₂ : h₂ ≤ p.support.length) (separate : h₁ ≤ l₂) :
    List.Disjoint (pathSegment p l₁ h₁) (pathSegment p l₂ h₂) := by
  apply List.disjoint_left.mpr
  intro w a b
  obtain ⟨i,li,hi,fi⟩ := (segment_member p end₁ w).mp a
  obtain ⟨j,lj,hj,fj⟩ := (segment_member p end₂ w).mp b
  have eq := hp.getVert_injOn (show i∈{i | i ≤ p.length} by
    change i ≤ p.length; have := p.length_support; omega) (show j∈{i | i ≤ p.length} by
    change j ≤ p.length; have := p.length_support; omega) (fi.trans fj.symm)
  omega
theorem coordinate_neighbors (p : G.Walk x y) (z : V) (lo hi : ℕ)
    (ordered : lo ≤ hi) (bound : hi ≤ p.support.length)
    (before : 0 < lo → G.Adj (p.getVert (lo-1)) z)
    (after : hi < p.support.length → G.Adj z (p.getVert hi)) :
    (∀ w∈(p.support.take lo).getLast?, G.Adj w z) ∧ (∀ w∈(p.support.drop hi).head?, G.Adj z w) := by
  let A := p.support.take lo
  let B := p.support.drop hi
  have lc (h : 0 < lo) : A.getLast?=some (p.getVert (lo-1)) := by
    let i := lo-1
    have eq : lo=i+1 := by dsimp [i]; omega
    have range := bound
    have valid : i < p.support.length := by omega
    change (p.support.take lo).getLast?=some (p.getVert i)
    rw [eq,List.take_succ_eq_append_getElem valid,List.getLast?_concat,get_at p valid]
  have rc (h : hi < p.support.length) : B.head? = some (p.getVert hi) := by
    simp [B,List.head?_drop,List.getElem?_eq_getElem h,get_at]
  have left (w : V) (hw : w∈A.getLast?) : G.Adj w z := by
    by_cases h : 0 < lo
    · rw [lc h] at hw
      have eq : p.getVert (lo-1)=w := by simpa using hw
      exact eq ▸ before h
    · have small : lo=0 := by omega
      simp [A,small] at hw
  have right (w : V) (hw : w∈B.head?) : G.Adj z w := by
    by_cases h : hi < p.support.length
    · rw [rc h] at hw
      have eq : p.getVert hi=w := by simpa using hw
      exact eq ▸ after h
    · have last : hi=p.support.length := by omega
      simp [B,last] at hw
  exact ⟨left,right⟩
theorem gap_from_coordinates (p : G.Walk x y) (z : V) {lo hi : ℕ}
    (pos : lo < hi) (bound : hi ≤ p.support.length)
    (before : 0 < lo → G.Adj (p.getVert (lo-1)) z)
    (after : hi < p.support.length → G.Adj z (p.getVert hi))
    (nontrivial : 0 < lo ∨ hi < p.support.length)
    (free : ∀ j, lo ≤ j → j < hi → ¬G.Adj z (p.getVert j)) :
    ∃ g : TightGap p z (hi-lo), g.block=pathSegment p lo hi := by
  let A := p.support.take lo
  let J := pathSegment p lo hi
  let B := p.support.drop hi
  obtain ⟨left,right⟩ := coordinate_neighbors p z lo hi pos.le bound before after
  refine ⟨⟨A,J,B,segment_split p lo hi pos.le,segment_size p bound,left,right,?_,?_⟩,rfl⟩
  · intro w hw
    obtain ⟨j,jl,jr,rfl⟩ := (segment_member p bound w).mp hw
    exact free j jl jr
  · rcases nontrivial with head|tail
    · have i : lo-1 < p.support.length := by omega
      have mark : p.getVert (lo-1)∈A := by
        rw [←get_at p i]
        exact inTake p.support (lo-1) lo i (by omega)
      refine ⟨_,List.mem_append_left _ mark,(before head).symm,p.getVert lo,
        (segment_member p bound _).mpr ⟨lo,le_rfl,pos,rfl⟩,?_⟩
      have adj := p.adj_getVert_succ (i:=lo-1) (by have := p.length_support; omega)
      rwa [show lo-1+1=lo by omega] at adj
    · have mark : p.getVert hi∈B := by
        apply List.mem_drop_iff_getElem.mpr
        exact ⟨0,by omega,by simpa using get_at p tail⟩
      refine ⟨_,List.mem_append_right _ mark,after tail,p.getVert (hi-1),
        (segment_member p bound _).mpr ⟨hi-1,by omega,by omega,rfl⟩,?_⟩
      have adj := p.adj_getVert_succ (i:=hi-1) (by have := p.length_support; omega)
      rw [show hi-1+1=hi by omega] at adj
      exact adj.symm
where
  inTake (L : List V) (i j : ℕ) (hi : i < L.length) (small : i < j) : L[i]∈L.take j :=
    List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩
theorem coordinate_gap_lower [Fintype V] (p : G.Walk x y) (hp : p.IsPath) (z : V)
    (off : z∉p.support) (near : p.support.length+1=Fintype.card V) (m lo hi : ℕ)
    (ordered : lo ≤ hi) (bound : hi ≤ p.support.length)
    (left : ∀ t∈(p.support.take lo).getLast?, G.Adj t z)
    (right : ∀ t∈(p.support.drop hi).head?, G.Adj z t)
    (max : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → z∈q.support → q.support.length+m ≤ Fintype.card V) :
    m ≤ hi-lo := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_path p hp _ _ _ (segment_split p lo hi ordered)
    (Walk.nil : G.Walk z z) (by simp) (by simpa [List.disjoint_left] using off) left right
  have h := max r hr (by simp [rs])
  have old := near
  rw [segment_split p lo hi ordered] at old
  rw [rs] at h
  simp only [List.length_append,Walk.support_nil,List.length_singleton] at old h
  rw [segment_size p bound] at old
  omega
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
theorem two_tight_contact_gaps (p : G.Walk x y) (hp : p.IsPath) (z : V) (off : z∉p.support)
    (near : p.support.length+1=Fintype.card V) (m : ℕ) (positive : 1 ≤ m)
    (marksPositive : 1≤(contactPositions p z).card)
    (upper : Fintype.card V ≤ ((contactPositions p z).card+1)*m+2*(contactPositions p z).card)
    (max : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → z∈q.support → q.support.length+m ≤ Fintype.card V) :
    ∃ A B : TightGap p z m, List.Disjoint A.block B.block := by
  classical
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have lower (i : Fin (d+1)) : m ≤ hi i-f i.val := by
    obtain ⟨left,right⟩ := coordinate_neighbors p z (f i.val) (hi i) (loBound i) (endBound i) (before i) (after i)
    exact coordinate_gap_lower p hp z off near m _ _ (loBound i) (endBound i) left right max
  have lengths (i : Fin (d+1)) : m≤ f (i.val+1)-f i.val-1 := by
    have bound := lower i
    have lo := loBound i
    rw [successor]
    omega
  have ending : f (d+1)≤(d+1)*m+2*d := by
    have last : f (d+1) = L+1 := by simp only [f,lt_self_iff_false,dif_neg,not_false_eq_true]
    rw [last]
    change p.support.length+1 ≤ (d+1)*m+2*d
    rw [near]
    exact upper
  obtain ⟨i,j,lt,gi,gj⟩ := two_tight_gaps f positive lengths ending
  have witness (i : Fin (d+1)) (tight : f (i.val+1)-f i.val-1=m) :
      ∃ g : TightGap p z m, g.block=pathSegment p (f i.val) (hi i) := by
    rw [successor] at tight
    have order := loBound i
    have eq : hi i-f i.val=m := by omega
    obtain ⟨g,hg⟩ := gap_from_coordinates p z (by omega : f i.val < hi i) (endBound i)
      (before i) (after i) (oneBound i) (silent i)
    exact eq ▸ ⟨g,hg⟩
  obtain ⟨g,hg⟩ := witness i gi
  obtain ⟨h,hh⟩ := witness j gj
  refine ⟨g,h,?_⟩
  rw [hg,hh]
  apply disjoint_segments p hp (endBound i) (endBound j)
  have ij : i.val < j.val := lt
  rcases j with ⟨j,jr⟩
  cases j with
  | zero => exact (Nat.not_lt_zero _ ij).elim
  | succ b =>
    have br : b < d := by omega
    have ir : i.val < d := by omega
    have le := mark.monotone (show (⟨i.val,ir⟩ : Fin d)≤⟨b,br⟩ from Nat.le_of_lt_succ ij)
    change hi i ≤ f (b+1)
    simp [hi,f,ir,br]
    omega
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [DecidableEq V] in
theorem tight_gap_two (p : G.Walk x y) (hp : p.IsPath) (z : V) (outside : z∉p.support)
    (near : p.support.length+1=Fintype.card V) (m : ℕ) (gap : TightGap p z m)
    (uniform : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m=Fintype.card V →
      ∀ a, a∉r.support → ∀ b, b∉r.support → ∀ t∈r.support, G.Adj t a → G.Adj t b) :
    ∀ w∈gap.block, G.dist z w=2 := by
  obtain ⟨u,v,r,hr,supp⟩ := splice_path p hp gap.left gap.block gap.right gap.split
    (Walk.nil : G.Walk z z) (by simp) (by simpa [List.disjoint_left] using outside) gap.before gap.after
  have kept : z∈r.support := by simp [supp]
  have size : r.support.length+m=Fintype.card V := by
    rw [supp]
    rw [gap.split] at near
    have sz := gap.size
    simp only [Walk.support_nil,List.length_singleton,List.length_append] at near ⊢
    omega
  have old := hp.support_nodup
  rw [gap.split] at old outside
  have out (i : V) (hi : i∈gap.block) : i∉r.support := by
    rw [supp]
    simp only [List.mem_append,Walk.support_nil,List.mem_singleton]
    rintro ((h|rfl)|h)
    · exact List.disjoint_left.mp old.of_append_left.disjoint h hi
    · exact outside (List.mem_append_left _ (List.mem_append_right _ hi))
    · exact List.disjoint_left.mp old.disjoint (List.mem_append_right _ hi) h
  obtain ⟨b,hb,zb,t,ht,bt⟩ := gap.boundary
  have inside : b∈r.support := by
    rw [supp]
    simp only [List.mem_append] at hb ⊢
    tauto
  intro w hw
  have different : z≠w := by
    rintro rfl
    exact outside (List.mem_append_left _ (List.mem_append_right _ hw))
  have edge := uniform r hr kept size t (out t ht) w (out w hw) b inside bt
  exact two_step_metric different (gap.unmarked w hw) zb edge.symm
theorem two_tight_gaps_force_cap (p : G.Walk x y) (hp : p.IsPath) (z : V) (outside : z∉p.support)
    (near : p.support.length+1=Fintype.card V) {m k : ℕ} (g h : TightGap p z m)
    (disjoint : List.Disjoint g.block h.block) (cap : G.distEven z ≤ k+1)
    (uniform : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z∈r.support → r.support.length+m=Fintype.card V →
      ∀ a, a∉r.support → ∀ b, b∉r.support → ∀ t∈r.support, G.Adj t a → G.Adj t b) : 2*m ≤ k := by
  classical
  let S := g.block.toFinset ∪ h.block.toFinset
  have dis : Disjoint g.block.toFinset h.block.toFinset := Finset.disjoint_left.mpr
    (fun i hi hj => List.disjoint_left.mp disjoint (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have nd (a : TightGap p z m) : a.block.Nodup := by
    have n := hp.support_nodup
    rw [a.split] at n
    exact n.of_append_left.of_append_right
  have size : S.card=2*m := by
    simp only [S,card_union_of_disjoint dis,List.toFinset_card_of_nodup (nd g),
      List.toFinset_card_of_nodup (nd h),g.size,h.size]
    omega
  have two (w : V) (hw : w∈S) : G.dist z w=2 := by
    rcases mem_union.mp hw with a|b
    · exact tight_gap_two p hp z outside near m g uniform w (List.mem_toFinset.mp a)
    · exact tight_gap_two p hp z outside near m h uniform w (List.mem_toFinset.mp b)
  have absent : z∉S := by intro h; have := two z h; simp at this
  have cover : insert z S ⊆ univ.filter (fun w => Even (G.dist z w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [two w h]; decide⟩
  have count := card_le_card cover
  rw [card_insert_of_notMem absent,size] at count
  change 2*m+1 ≤ G.distEven z at count
  omega
end Graph189RootedSplice
namespace Graph189RootedSplice
open SimpleGraph Finset Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_near_spanning (hc : G.Connected)
    (cap : MaxEvenBound G)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree)
    (z : V) (least : G.degree z=G.minDegree)
    {u v : {b : V | b≠z}} (r : (G.induce {b : V | b≠z}).Walk u v) (hr : r.IsHamiltonian) :
    Traceable G := by
  classical
  by_contra fail
  let k := G.secondSmallestDegree
  let s := G.vertexConnectivity
  let n := Fintype.card V
  obtain ⟨a,b,q,hq,on,maximal⟩ := exists_longest_containing G z
  let U := univ \ q.support.toFinset
  let m := U.card
  obtain ⟨ds,ms,_,_⟩ := exact_near_counterexample hc cap deletion hs hk ratio z least fail r hr q hq on maximal
  change G.degree z=s at ds
  change m=k+1-s at ms
  have sr : 3*s < k := ratio
  change 5 ≤ s at hs
  have positive : 1 ≤ m := by omega
  have exactSize : m+q.support.length=n := by
    have h := card_sdiff_add_card_inter (univ : Finset V) q.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hq.support_nodup,card_univ] at h
  have allmax {x y} (t : G.Walk x y) (ht : t.IsPath) (hz : z∈t.support) :
      t.support.length+m ≤ Fintype.card V := by
    have bound := maximal t ht hz
    have tl := t.length_support
    have ql := q.length_support
    change t.support.length+m ≤ n
    omega
  have point (w : V) : G.distEven w ≤ k+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ w))).trans cap
    change G.distEven w ≤ G.secondSmallestDegree+1
    omega
  have upper := Graph189LayerCutoff.order_of_small_degree G hc z k point (by omega)
  change n≤1+G.degree z+k+G.degree z*(k+1-G.degree z) at upper
  rw [ds,←ms] at upper
  have nBound : n≤(s+1)*m+2*s := by
    have eq : m+s=k+1 := by omega
    nlinarith only [upper,eq]
  let S := {t : V | t≠z}
  let f := (Embedding.induce (G:=G) S).toHom
  let p := r.map f
  have path : p.IsPath := hr.isPath.map Subtype.val_injective
  have supp : p.support=List.map Subtype.val r.support := Walk.support_map f r
  have off : z ∉ p.support := by
    rw [supp]
    intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    exact v.property eq
  have inside (v : V) (ne : v≠z) : v∈p.support := by
    rw [supp]
    exact List.mem_map.mpr ⟨⟨v,ne⟩,hr.mem_support _,rfl⟩
  have cover : insert z p.support.toFinset=univ := by
    ext w
    simp only [mem_insert,List.mem_toFinset,mem_univ,iff_true]
    exact (em (w=z)).imp_right (inside w)
  have near : p.support.length+1=Fintype.card V := by
    have sz := congrArg Finset.card cover
    rwa [card_insert_of_notMem (fun h => off (List.mem_toFinset.mp h)),List.toFinset_card_of_nodup path.support_nodup,card_univ] at sz
  have marks : (contactPositions p z).card=s := by
    have sub : G.neighborFinset z⊆p.support.toFinset := fun w hw =>
      List.mem_toFinset.mpr (inside w ((G.mem_neighborFinset _ _).mp hw).ne.symm)
    rw [contact_card_neighbors p path z,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree,ds]
  obtain ⟨g,h,dis⟩ := two_tight_contact_gaps p path z off near m positive (by omega)
    (by rw [marks]; exact nBound) allmax
  have even := two_tight_gaps_force_cap p path z off near g h dis (point z) (by
    intro i j t ht member total
    have len : t.length=q.length := by
      have tl := t.length_support
      have ql := q.length_support
      change t.support.length+m=n at total
      omega
    have maximal' {i j} (w : G.Walk i j) (hw : w.IsPath) (hz : z∈w.support) : w.length ≤ t.length := by
      rw [len]
      exact maximal w hw hz
    obtain ⟨_,_,⟨T,_,same⟩,_⟩ := exact_near_counterexample hc cap deletion hs hk ratio z least fail r hr t ht member maximal'
    intro i outside j absent b hb edge
    obtain ⟨v,valid,eq⟩ := List.mem_iff_getElem.mp hb
    have hit : t.getVert v=b := (get_at t valid).symm.trans eq
    have wi : i∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => outside (List.mem_toFinset.mp h)⟩
    have wj : j∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => absent (List.mem_toFinset.mp h)⟩
    have ci : v∈contactPositions t i := (mem_contactPositions t i v).mpr ⟨valid,hit ▸ edge⟩
    have ciEq := same ⟨i,wi⟩
    have cjEq := same ⟨j,wj⟩
    change contactPositions t i=T at ciEq
    change contactPositions t j=T at cjEq
    rw [ciEq,←cjEq] at ci
    have cj := ((mem_contactPositions t j v).mp ci).2
    rwa [hit] at cj)
  omega
end Graph189RootedSplice
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem full_exterior_splice (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (rootOn : root∈p.support) (E : Finset V) (m : ℕ) (size : E.card=m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (A J B : List V) (split : p.support=A++J++B) (retains : root∉J)
    (before : ∀ w∈A.getLast?, G.Adj w a.val) (after : ∀ w∈B.head?, G.Adj a.val w) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ root∈r.support ∧
      r.support.length+J.length=p.support.length+m ∧
      (∀ i∈J, i∉r.support) ∧ ∀ i∈A++B, i∈r.support := by
  classical
  obtain ⟨h,hHam⟩ := routes a b ne
  let emb := Embedding.induce (G:=G) (E : Set V)
  let hG := h.map emb.toHom
  have isPath : hG.IsPath := hHam.isPath.map emb.injective
  have len : hG.support.length=m := by
    change (h.map emb.toHom).support.length=m
    rw [Walk.support_map,List.length_map,hHam.length_support]
    simpa using size
  have dis : List.Disjoint hG.support p.support := by
    apply List.disjoint_left.mpr
    intro v hit on
    change v∈(h.map emb.toHom).support at hit
    rw [Walk.support_map] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact outside i.val i.property on
  have endEdge (v : V) (member : v∈B.head?) : G.Adj b.val v := by
    have on : v∈p.support := by
      rw [split]
      apply List.mem_append_right
      cases eqn : B with
      | nil => simp [eqn] at member
      | cons v₀ vs =>
        simp [eqn] at member
        simp [member]
    exact (uniform v on (after v member).symm).symm
  obtain ⟨u,v,r,hr,order⟩ := splice_path p hp A J B split
    hG isPath dis before endEdge
  have preserve : root∈r.support := by
    rw [order]
    rw [split] at rootOn
    simp only [List.mem_append] at rootOn ⊢
    tauto
  have sizes : r.support.length+J.length=p.support.length+m := by
    rw [order,split]
    simp only [List.length_append]
    omega
  have old := hp.support_nodup
  rw [split] at old
  have blockOn (i : V) (hi : i∈J) : i∈p.support := by simp [split,hi]
  have omitted (i : V) (hi : i∈J) : i∉r.support := by
    rw [order]
    simp only [List.mem_append]
    rintro ((left|middle)|right)
    · exact List.disjoint_left.mp old.of_append_left.disjoint left hi
    · exact List.disjoint_left.mp dis middle (blockOn _ hi)
    · exact List.disjoint_left.mp old.disjoint (List.mem_append_right _ hi) right
  refine ⟨u,v,r,hr,preserve,sizes,omitted,?_⟩
  intro i hi
  rw [order]
  simp only [List.mem_append] at hi ⊢
  tauto
omit [Fintype V] in
theorem full_gap_dist_two (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (rootOn : root∈p.support) (E : Finset V) (m : ℕ) (size : E.card=m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (routeChoice : ∀ {u v}, ∀ t : G.Walk u v, t.IsPath → root∈t.support → t.length=p.length →
      ∀ i, i∉t.support → ∀ j, j∉t.support → ∀ w∈t.support, G.Adj w i → G.Adj w j)
    (gap : TightGap p a.val m) (retains : root∉gap.block) :
    ∀ w∈gap.block, G.dist a.val w=2 := by
  obtain ⟨u,v,r,hr,preserve,sizes,omitted,stays⟩ := full_exterior_splice p hp root rootOn
    E m size outside a b ne routes uniform gap.left gap.block gap.right gap.split retains gap.before gap.after
  have same : r.length=p.length := by
    have lp := p.length_support
    have lr := r.length_support
    have original := gap.size
    omega
  obtain ⟨c,hc,ac,i,hi,ci⟩ := gap.boundary
  intro w hw
  have on : w∈p.support := by simp [gap.split,hw]
  have diff : a.val≠w := fun e => outside a.val a.property (by simpa [e] using on)
  have cw := routeChoice r hr preserve same i (omitted _ hi) w (omitted _ hw) c (stays _ hc) ci
  exact two_step_metric diff (gap.unmarked w hw) ac cw.symm
theorem even_budget_of_full_gaps (p : G.Walk x y) (hp : p.IsPath) (a : V) (m k : ℕ)
    (left right : TightGap p a m) (separate : List.Disjoint left.block right.block)
    (leftHits : ∀ w∈left.block, G.dist a w=2) (rightHits : ∀ w∈right.block, G.dist a w=2)
    (cap : G.distEven a ≤ k+1) : 2*m ≤ k := by
  classical
  let S := left.block.toFinset∪right.block.toFinset
  have dis : Disjoint left.block.toFinset right.block.toFinset := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => List.disjoint_left.mp separate (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂))
  have nodup (g : TightGap p a m) : g.block.Nodup := by
    have nd := hp.support_nodup
    rw [g.split] at nd
    exact nd.of_append_left.of_append_right
  have cnt : S.card=2*m := by
    simp only [S,card_union_of_disjoint dis,List.toFinset_card_of_nodup (nodup left),
      List.toFinset_card_of_nodup (nodup right),left.size,right.size]
    omega
  have two (w : V) (hw : w∈S) : G.dist a w=2 := by
    rcases mem_union.mp hw with h|h
    · exact leftHits w (List.mem_toFinset.mp h)
    · exact rightHits w (List.mem_toFinset.mp h)
  have absent : a∉S := by intro h; have := two a h; simp at this
  have cover : insert a S⊆univ.filter (fun w => Even (G.dist a w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [two w h]; decide⟩
  have c := card_le_card cover
  rw [card_insert_of_notMem absent,cnt] at c
  change 2*m+1 ≤ G.distEven a at c
  omega
end Graph189RootedSplice
end

section
open Finset
namespace Graph189ContactGroupCensus
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
noncomputable def beginnings (ports : Fin q → Finset E) : Finset (Fin q) := by
  classical
  exact univ.filter fun i => ∀ j : Fin q, j.val+1=i.val →
    ∃ a∈ports j, ∃ b∈ports i, a≠b
omit [Fintype E] in
theorem ContactGroupCensus_shared_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {i : Fin q} (shared : 2≤(ports i).card) : i∈beginnings ports := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j _
  obtain ⟨a,ha⟩ := present j
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (by omega : 1<(ports i).card) a
  exact ⟨a,ha,b,hb,ne.symm⟩
omit [Fintype E] in
theorem ContactGroupCensus_first_private_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {x : E} (exists_private : ∃ i, ports i={x}) :
    ∃ i∈beginnings ports, ports i={x} := by
  classical
  let A := univ.filter fun i => ports i={x}
  have nonempty : A.Nonempty := by
    obtain ⟨i,hi⟩ := exists_private
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := A.min' nonempty
  have only : ports i={x} := (mem_filter.mp (A.min'_mem nonempty)).2
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,only⟩
  intro j step
  have before : j < i := by change j.val < i.val; omega
  have earlier : ports j≠{x} := fun hj => (not_lt_of_ge
    (A.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩))) before
  obtain ⟨a,ha,ne⟩ : ∃ a∈ports j, a≠x := by
    by_contra! all
    obtain ⟨w,hw⟩ := present j
    apply earlier
    ext y
    simp only [mem_singleton]
    exact ⟨all y,fun hy => by simpa [hy,all w hw] using hw⟩
  exact ⟨a,ha,x,by simp [only],ne⟩
theorem rows_uniform (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    (u : ℕ) (two : 2 ≤ u) (balanced : u ≤ Fintype.card E)
    (rows : ∀ x : E, u≤(univ.filter fun i => x∈ports i).card)
    (room : q+(beginnings ports).card*Fintype.card E+Fintype.card E+1+2 ≤
      (u+1)*(Fintype.card E+1)+u) : q=u ∧ ∀ i, ports i=univ := by
  classical
  let B := beginnings ports
  have subsetAll : B.card ≤ q := by
    have := card_le_card (subset_univ B)
    simpa using this
  have factor : (u+1)*(Fintype.card E+1)=u*Fintype.card E+u+Fintype.card E+1 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  rw [factor] at room
  have bound : B.card ≤ u := by
    by_contra! bigger
    have prod : (u+1)*Fintype.card E ≤ B.card*Fintype.card E := Nat.mul_le_mul_right _ bigger
    rw [Nat.add_mul,one_mul] at prod
    change q+B.card*Fintype.card E+Fintype.card E+1+2 ≤ _ at room
    omega
  have cost (enough : u ≤ B.card) : q+2≤2*u := by
    have prod := Nat.mul_le_mul_right (Fintype.card E) enough
    change q+B.card*Fintype.card E+Fintype.card E+1+2 ≤ _ at room
    omega
  by_cases allprivate : ∀ x : E, ∃ i, ports i={x}
  · choose mark starts own using fun x => ContactGroupCensus_first_private_begins ports present (allprivate x)
    have inj : Function.Injective mark := by
      intro x y eq
      have sets : ({x} : Finset E)={y} := (own x).symm.trans ((congrArg ports eq).trans (own y))
      simpa using sets
    let image := univ.image mark
    have inside : image⊆B := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact starts _
    have count : image.card=Fintype.card E := by
      simp [image,card_image_of_injective _ inj]
    have covers : B=image := (eq_of_subset_of_card_le inside (by omega)).symm
    have singleton (i : Fin q) : ∃ x, ports i={x} := by
      by_contra! none
      have extra : 2≤(ports i).card := by
        by_contra! small
        have positive := card_pos.mpr (present i)
        obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
        exact none w hw
      have start : i∈B := ContactGroupCensus_shared_begins ports present extra
      rw [covers] at start
      obtain ⟨w,_,rfl⟩ := mem_image.mp start
      exact none w (own w)
    have available : 1<(univ : Finset E).card := by simpa using (show 1 < Fintype.card E by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
    obtain ⟨y,hy,ne⟩ := exists_mem_ne available x
    let X := univ.filter fun i => x∈ports i
    let Y := univ.filter fun i => y∈ports i
    have disjoint : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro i hi hj
      obtain ⟨w,hw⟩ := singleton i
      have hxi := (mem_filter.mp hi).2
      have hyi := (mem_filter.mp hj).2
      rw [hw,mem_singleton] at hxi hyi
      exact ne (hyi.trans hxi.symm))
    have total := card_le_card (subset_univ (X∪Y))
    rw [card_union_of_disjoint disjoint,card_univ,Fintype.card_fin] at total
    have first : u ≤ X.card := rows x
    have second : u ≤ Y.card := rows y
    have budget := cost (by rw [covers,count]; exact balanced)
    omega
  · push Not at allprivate
    obtain ⟨x,none⟩ := allprivate
    let X := univ.filter fun i => x∈ports i
    have shared (i : Fin q) (hi : i∈X) : 2≤(ports i).card := by
      have hxi := (mem_filter.mp hi).2
      have positive := card_pos.mpr (present i)
      by_contra! small
      obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
      rw [hw,mem_singleton] at hxi
      exact none i (by simpa [hxi] using hw)
    have inc : X⊆B := fun _ hi => ContactGroupCensus_shared_begins ports present (shared _ hi)
    have whole : X=B := eq_of_subset_of_card_le inc (bound.trans (rows x))
    have allshared (i : Fin q) : 2≤(ports i).card := by
      by_contra! small
      have positive := card_pos.mpr (present i)
      obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (ports i).card=1)
      obtain ⟨j,hj,single⟩ := ContactGroupCensus_first_private_begins ports present ⟨i,hw⟩
      have contradiction := shared j (whole.symm ▸ hj)
      simp [single] at contradiction
    have total : B=univ := eq_univ_iff_forall.mpr (fun i => ContactGroupCensus_shared_begins ports present (allshared i))
    have qBound : q ≤ u := by simpa [total] using bound
    have qLower : u ≤ q := (rows x).trans (by simpa using card_le_card (subset_univ X))
    refine ⟨by omega,?_⟩
    intro i
    apply eq_univ_iff_forall.mpr
    intro y
    let Y := univ.filter fun j => y∈ports j
    have all : Y=univ := eq_of_subset_of_card_le (subset_univ Y) (by simpa using qBound.trans (rows y))
    exact (mem_filter.mp (show i∈Y from all.symm ▸ mem_univ i)).2
end Graph189ContactGroupCensus
end

section
open Finset
namespace Graph189ContactGroupCensus
theorem protected_gap_sum {I : Type*} [DecidableEq I] (Gaps : Finset I) (len : I→ℕ)
    {g m : ℕ} (count : Gaps.card=g+1) (positive : 1 ≤ m)
    (short_has_vertex : ∀ i∈Gaps, len i < m → 1 ≤ len i)
    (short_unique : ∀ i∈Gaps, ∀ j∈Gaps, len i < m → len j < m → i=j) :
    g*m+1≤∑ i∈Gaps, len i := by
  classical
  by_cases short : ∃ i∈Gaps, len i < m
  · obtain ⟨i,inside,small⟩ := short
    have upper := short_has_vertex i inside small
    have rest := sum_le_sum (s:=Gaps.erase i) (f:=fun _ => m) (g:=len) (by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact le_of_not_gt fun little => ne (short_unique j hj i inside little small))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem inside,count,show g+1-1=g by omega] at rest
    have add := sum_erase_add (s:=Gaps) len inside
    omega
  · have lower := sum_le_sum (s:=Gaps) (f:=fun _ => m) (g:=len) (by
      intro i hi
      exact le_of_not_gt fun little => short ⟨i,hi,little⟩)
    rw [sum_const,Nat.nsmul_eq_mul,count,Nat.add_mul,one_mul] at lower
    omega
theorem two_full_gaps {I : Type*} [DecidableEq I] (Gaps : Finset I) (len : I→ℕ)
    {u m : ℕ} (many : u ≤ Gaps.card) (bound : ∀ i∈Gaps, m ≤ len i)
    (sumRoom : (∑ i∈Gaps, len i)+2 ≤ u*m+u) :
    ∃ a∈Gaps, ∃ b∈Gaps, a≠b ∧ len a=m ∧ len b=m := by
  classical
  let T := Gaps.filter fun i => len i=m
  let R := Gaps \ T
  have split := sum_sdiff (f:=len) (filter_subset (fun i => len i=m) Gaps)
  have cards := card_sdiff_add_card_eq_card (filter_subset (fun i => len i=m) Gaps)
  change (∑ i∈R, len i)+(∑ i∈T, len i)=_ at split
  change R.card+T.card=Gaps.card at cards
  have left := sum_le_sum (s:=T) (f:=fun _ => m) (g:=len) (by
    intro i hi
    exact (mem_filter.mp hi).2.ge)
  have right := sum_le_sum (s:=R) (f:=fun _ => m+1) (g:=len) (by
    intro i hi
    obtain ⟨inside,miss⟩ := mem_sdiff.mp hi
    have ne : len i≠m := fun eq => miss (mem_filter.mpr ⟨inside,eq⟩)
    exact lt_of_le_of_ne (bound i inside) ne.symm)
  rw [sum_const,Nat.nsmul_eq_mul] at left right
  have times := Nat.mul_le_mul_right m many
  have products := congrArg (fun a : ℕ => a*m) cards
  change (R.card+T.card)*m=Gaps.card*m at products
  rw [Nat.add_mul] at products
  rw [Nat.mul_add,Nat.mul_one] at right
  have card : 1 < T.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne card a
  exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,ne.symm,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
end Graph189ContactGroupCensus
end

section
open Finset
namespace Graph189ContactGroupCensus
theorem width_sum (f : ℕ→ℕ) (q : ℕ) (zero : f 0=0)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j) :
    (∑ i∈range (q+1), (f (i+1)-f i-1))+(q+1)=f (q+1) := by
  have result (j : ℕ) (hj : j ≤ q+1) :
      (∑ i∈range j, (f (i+1)-f i-1))+j=f j := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      have last := ih (by omega)
      have grow := strict j (j+1) (by omega) hj
      rw [sum_range_succ]
      omega
  exact result _ le_rfl
theorem path_group_census {E : Type*} [Fintype E] [DecidableEq E]
    {q m L : ℕ} (ports : Fin q → Finset E) (f : ℕ→ℕ) (t : ℕ)
    (zero : f 0=0) (ending : f (q+1)=L+1)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j)
    (positive : 1 ≤ m)
    (detour : ∀ i∈insert q ((beginnings ports).image Fin.val),
      t < f i ∨ f (i+1) ≤ t+1 → m ≤ f (i+1)-f i-1) :
    q+(beginnings ports).card*m+1 ≤ L := by
  classical
  let A := (beginnings ports).image Fin.val
  let I := insert q A
  let h := fun i => f (i+1)-f i-1
  have real (i : ℕ) (member : i∈A) : i < q := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp member
    exact j.isLt
  have miss : q∉A := fun member => (lt_irrefl _) (real _ member)
  have number : I.card=(beginnings ports).card+1 := by
    rw [show I=insert q A from rfl,card_insert_of_notMem miss,
      show A.card=(beginnings ports).card from card_image_of_injective _ Fin.val_injective]
  have limited {i : ℕ} (hi : i∈I) : i ≤ q := by
    rcases mem_insert.mp hi with rfl|inA
    · exact le_rfl
    · exact (real _ inA).le
  have contains (i : ℕ) (hi : i∈I) (small : h i < m) :
      f i ≤ t ∧ t+1 < f (i+1) := by
    have neg : ¬(t < f i ∨ f (i+1) ≤ t+1) := fun safe => (not_lt_of_ge (detour i hi safe)) small
    omega
  have distinct {i j : ℕ} (hi : i∈I) (hj : j∈I) (si : h i < m) (sj : h j < m) (lt : i < j) : False := by
    have coverI := contains i hi si
    have coverJ := contains j hj sj
    have bound := limited hj
    have order : f (i+1) ≤ f j := by
      rcases eq_or_lt_of_le (by omega : i+1 ≤ j) with eq|less
      · exact eq ▸ le_rfl
      · exact (strict (i+1) j less (by omega)).le
    omega
  have cost := protected_gap_sum I h number positive
    (fun i hi low => by have := contains i hi low; dsimp [h]; omega)
    (fun i hi j hj si sj => by
      rcases lt_trichotomy i j with lt|eq|lt
      · exact (distinct hi hj si sj lt).elim
      · exact eq
      · exact (distinct hj hi sj si lt).elim)
  have sub : I⊆range (q+1) := fun i hi => mem_range.mpr (by have := limited hi; omega)
  have total := sum_le_sum_of_subset_of_nonneg (f:=h) sub (fun i _ _ => Nat.zero_le _)
  have sum := width_sum f q zero strict
  rw [ending] at sum
  change (∑ i∈range (q+1),h i)+(q+1)=L+1 at sum
  omega
end Graph189ContactGroupCensus
end

section
open Finset
namespace Graph189ContactGroupCensus
section HighRows
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
omit [Fintype E] in
theorem OrdinaryContactCounts_shared_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {i : Fin q} (shared : 2≤(ports i).card) : i∈beginnings ports := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j _
  obtain ⟨a,ha⟩ := present j
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (by omega : 1<(ports i).card) a
  exact ⟨a,ha,b,hb,ne.symm⟩
omit [Fintype E] in
theorem OrdinaryContactCounts_first_private_begins (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    {x : E} (exists_private : ∃ i, ports i={x}) :
    ∃ i∈beginnings ports, ports i={x} := by
  classical
  let A := univ.filter fun i => ports i={x}
  have nonempty : A.Nonempty := by
    obtain ⟨i,hi⟩ := exists_private
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := A.min' nonempty
  have only : ports i={x} := (mem_filter.mp (A.min'_mem nonempty)).2
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,only⟩
  intro j step
  have before : j < i := by change j.val < i.val; omega
  have earlier : ports j≠{x} := fun hj => (not_lt_of_ge
    (A.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩))) before
  obtain ⟨a,ha,ne⟩ : ∃ a∈ports j, a≠x := by
    by_contra! all
    obtain ⟨w,hw⟩ := present j
    apply earlier
    ext y
    simp only [mem_singleton]
    exact ⟨all y,fun hy => by simpa [hy,all w hw] using hw⟩
  exact ⟨a,ha,x,by simp [only],ne⟩
theorem rows_uniform_on_high (ports : Fin q → Finset E) (present : ∀ i, (ports i).Nonempty)
    (H : Finset E) (u m : ℕ) (two : 2 ≤ u) (many : u ≤ H.card) (size : u < m)
    (private_overflow : 3 ≤ u ∨ u < H.card)
    (rows : ∀ x ∈ H, u ≤ (univ.filter fun i => x ∈ ports i).card)
    (room : q + (beginnings ports).card * m ≤ u * m + 2 * u) :
    q = u ∧ ∀ i, H ⊆ ports i := by
  classical
  let B := beginnings ports
  have pos : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := pos
  let marks (v : E) := univ.filter fun i => v ∈ ports i
  have marks_bound (v : E) : (marks v).card ≤ q := by
    simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (marks v))
  have qLower : u ≤ q := (rows x hx).trans (marks_bound x)
  have groupBound : B.card ≤ u := by
    by_contra! bigger
    have cost := Nat.mul_le_mul_right m (show u + 1 ≤ B.card by omega)
    rw [Nat.add_mul,one_mul] at cost
    change q + B.card * m ≤ u * m + 2 * u at room
    omega
  have positionBound (enough : u ≤ B.card) : q ≤ 2 * u := by
    have cost := Nat.mul_le_mul_right m enough
    change q + B.card * m ≤ u * m + 2 * u at room
    omega
  by_cases allPrivate : ∀ v ∈ H, ∃ i, ports i = {v}
  · choose mark begins owner using fun v : H => OrdinaryContactCounts_first_private_begins ports present
      (allPrivate v.val v.property)
    have injective : Function.Injective mark := by
      intro i j equal
      apply Subtype.ext
      have same : ({i.val} : Finset E) = {j.val} :=
        (owner i).symm.trans ((congrArg ports equal).trans (owner j))
      simpa using same
    let P := (univ : Finset H).image mark
    have included : P ⊆ B := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact begins j
    have count : P.card = H.card := by
      simp [P,card_image_of_injective _ injective,Fintype.card_coe]
    have upper := card_le_card included
    have exactGroups : B = P := (eq_of_subset_of_card_le included (by omega)).symm
    have single (i : Fin q) : ∃ v, ports i = {v} := by
      by_contra! none
      have shared : 2 ≤ (ports i).card := by
        by_contra! few
        have nonempty := card_pos.mpr (present i)
        obtain ⟨v,hv⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
        exact none v hv
      have member : i ∈ B := OrdinaryContactCounts_shared_begins ports present shared
      rw [exactGroups] at member
      obtain ⟨v,_,rfl⟩ := mem_image.mp member
      exact none _ (owner v)
    have apart {v w : E} (different : v ≠ w) : Disjoint (marks v) (marks w) :=
      Finset.disjoint_left.mpr (by
        intro i hv hw
        obtain ⟨a,actual⟩ := single i
        have hi := (mem_filter.mp hv).2
        have hj := (mem_filter.mp hw).2
        rw [actual,mem_singleton] at hi hj
        exact different (hi.trans hj.symm))
    have three : 3 ≤ u := private_overflow.resolve_right (by omega)
    obtain ⟨y,hy,hxy⟩ := exists_mem_ne (show 1 < H.card by omega) x
    have rest : 1 < (H.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨z,hz,hyz⟩ := exists_mem_ne rest y
    obtain ⟨hxz,hz'⟩ := mem_erase.mp hz
    have union_disjoint : Disjoint (marks x ∪ marks y) (marks z) := by
      apply Finset.disjoint_left.mpr
      intro i hit last
      rcases mem_union.mp hit with first | second
      · exact Finset.disjoint_left.mp (apart hxz.symm) first last
      · exact Finset.disjoint_left.mp (apart hyz.symm) second last
    have slots := card_le_card (subset_univ ((marks x ∪ marks y) ∪ marks z))
    rw [card_union_of_disjoint union_disjoint,card_union_of_disjoint (apart hxy.symm),
      card_univ,Fintype.card_fin] at slots
    have first := rows x hx
    have second := rows y hy
    have third := rows z hz'
    change u ≤ (marks x).card at first
    change u ≤ (marks y).card at second
    change u ≤ (marks z).card at third
    have cost := positionBound (by omega)
    omega
  · push Not at allPrivate
    obtain ⟨v,hv,none⟩ := allPrivate
    have shared (i : Fin q) (hit : i ∈ marks v) : 2 ≤ (ports i).card := by
      have vertex := (mem_filter.mp hit).2
      have nonempty := card_pos.mpr (present i)
      by_contra! few
      obtain ⟨w,hw⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
      rw [hw,mem_singleton] at vertex
      exact none i (by simpa only [vertex] using hw)
    have included : marks v ⊆ B :=
      fun i hi => OrdinaryContactCounts_shared_begins ports present (shared i hi)
    have whole : marks v = B := eq_of_subset_of_card_le included (groupBound.trans (rows v hv))
    have allShared (i : Fin q) : 2 ≤ (ports i).card := by
      by_contra! few
      have nonempty := card_pos.mpr (present i)
      obtain ⟨w,hw⟩ := card_eq_one.mp (show (ports i).card = 1 by omega)
      obtain ⟨j,hj,actual⟩ := OrdinaryContactCounts_first_private_begins ports present ⟨i,hw⟩
      have contradiction := shared j (whole.symm ▸ hj)
      simp [actual] at contradiction
    have total : B = univ := eq_univ_iff_forall.mpr (fun i => OrdinaryContactCounts_shared_begins ports present (allShared i))
    have qUpper : q ≤ u := by simpa only [total,card_univ,Fintype.card_fin] using groupBound
    refine ⟨le_antisymm qUpper qLower,?_⟩
    intro i w hw
    have all : marks w = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        simpa only [card_univ,Fintype.card_fin] using qUpper.trans (rows w hw))
    exact (mem_filter.mp (show i ∈ marks w from all.symm ▸ mem_univ i)).2
end HighRows
theorem ordinary_path_group_census {E : Type*} [Fintype E] [DecidableEq E]
    {q m L : ℕ} (ports : Fin q → Finset E) (f : ℕ → ℕ)
    (zero : f 0 = 0) (ending : f (q+1) = L+1)
    (strict : ∀ i j, i < j → j ≤ q+1 → f i < f j)
    (detour : ∀ i ∈ insert q ((beginnings ports).image Fin.val),
      m ≤ f (i+1) - f i - 1) :
    q + ((beginnings ports).card + 1) * m ≤ L := by
  classical
  let A := (beginnings ports).image Fin.val
  let I := insert q A
  let h (i : ℕ) := f (i+1) - f i - 1
  have real (i : ℕ) (member : i ∈ A) : i < q := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp member
    exact j.isLt
  have miss : q ∉ A := fun member => (lt_irrefl _) (real _ member)
  have number : I.card = (beginnings ports).card + 1 := by
    rw [show I = insert q A from rfl,card_insert_of_notMem miss,
      show A.card = (beginnings ports).card from card_image_of_injective _ Fin.val_injective]
  have included : I ⊆ range (q+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_insert.mp hi with rfl | inA
    · omega
    · exact (real i inA).trans (Nat.lt_succ_self q)
  have minimum := sum_le_sum (s:=I) (f:=fun _ => m) (g:=h) detour
  rw [sum_const,Nat.nsmul_eq_mul,number] at minimum
  have total := sum_le_sum_of_subset_of_nonneg (f:=h) included (fun i _ _ => Nat.zero_le _)
  have sum := width_sum f q zero strict
  rw [ending] at sum
  change (∑ i ∈ range (q+1),h i) + (q+1) = L+1 at sum
  omega
end Graph189ContactGroupCensus
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ContactGroupCensus
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem uniform_of_ordinary_census (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (E : Finset V) (outside : ∀ v ∈ E, v ∉ p.support)
    (routes : ∀ a b : E, a ≠ b → ∃ r : (G.induce (E : Set V)).Walk a b, r.IsHamiltonian)
    (H : Finset E) (u : ℕ) (two : 2 ≤ u) (many : u ≤ H.card) (size : u < E.card)
    (private_overflow : 3 ≤ u ∨ u < H.card)
    (rows : ∀ v ∈ H, u ≤ (contactPositions p v.val).card)
    (room : p.support.length ≤ (u+1) * E.card + 2*u) :
    ∃ A : Finset ℕ, A.card = u ∧ (∀ v : E, contactPositions p v.val ⊆ A) ∧
      ∀ v ∈ H, contactPositions p v.val = A := by
  classical
  let A : Finset ℕ := univ.biUnion fun v : E => contactPositions p v.val
  let q := A.card
  let mark := A.orderEmbOfFin (show A.card=q from rfl)
  have find (j : ℕ) (hj : j∈A) : ∃ i, mark i=j := by
    let iso := A.orderIsoOfFin (show A.card=q from rfl)
    exact ⟨iso.symm ⟨j,hj⟩,congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)⟩
  have real (i : Fin q) : mark i < p.support.length := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ((mem_contactPositions p v.val _).mp hit).1
  let F (i : Fin q) : Fin p.support.length := ⟨mark i,real i⟩
  let ports (i : Fin q) := (univ : Finset E).filter fun v => mark i∈contactPositions p v.val
  have present (i) : (ports i).Nonempty := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have touch {i} {a : E} (h : a∈ports i) : G.Adj p.support[(F i).val] a.val := by
    have e := ((mem_contactPositions p a.val _).mp (mem_filter.mp h).2).2
    change G.Adj (p.support[mark i]'(real i)) a.val
    rwa [get_at p (real i)]
  have rowImage (v : E) : (univ.filter fun i => v∈ports i).image mark = contactPositions p v.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (mem_filter.mp hi).2).2
    · intro h
      obtain ⟨i,val⟩ := find a (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa [val] using h⟩⟩,val⟩
  have counts (v : E) (member : v ∈ H) : u≤(univ.filter fun i => v∈ports i).card := by
    have size := congrArg Finset.card (rowImage v)
    rw [card_image_of_injective _ mark.injective] at size
    rw [size]
    exact rows v member
  have exterior : 1<(univ : Finset E).card := by simpa using (show 1 < E.card by omega)
  obtain ⟨one,oneHigh⟩ := card_pos.mp (by omega : 0 < H.card)
  have qpos : 0 < q := by
    have := counts one oneHigh
    have upper := card_le_card (subset_univ (univ.filter fun i => one∈ports i))
    simp only [card_univ,Fintype.card_fin] at upper
    omega
  have other (a : E) : ∃ b : E, b≠a := by
    obtain ⟨b,_,ne⟩ := exists_mem_ne exterior a
    exact ⟨b,ne⟩
  have route (a b : E) (ne : a≠b) : ExteriorRoute p a.val b.val E.card := by
    obtain ⟨r,hr⟩ := routes a b ne
    exact route_of_induced_hamilton p E outside hr
  let f : ℕ→ℕ
    | 0 => 0
    | i+1 => if h : i < q then mark ⟨i,h⟩+1 else p.support.length+1
  have ending : f (q+1)=p.support.length+1 := by simp [f]
  have strict (i j : ℕ) (lt : i < j) (le : j ≤ q+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have iq : i < q := by omega
        simp only [f,dif_pos iq]
        split <;> rename_i h
        · have lower := mark.strictMono (show (⟨i,iq⟩ : Fin q)<⟨j,h⟩ by change i < j; omega)
          omega
        · have lower := real ⟨i,iq⟩
          omega
  have detour (i : ℕ) (eligible : i∈insert q ((beginnings ports).image Fin.val)) :
      E.card ≤ f (i+1)-f i-1 := by
    rcases mem_insert.mp eligible with rfl|start
    · let j : Fin q := ⟨q-1,by omega⟩
      have pos : f q=mark j+1 := by
        have next : q=q-1+1 := by omega
        conv_lhs => rw [next]
        simp [f,j,show q-1 < q by omega]
      rw [pos,ending]
      obtain ⟨a,hit⟩ := present j
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route a b ne.symm
      have bound := protected_suffix_of_detour p hp (F j) (fun r hr _ => longest r hr)
        (F j) le_rfl r hr dis (touch hit)
      change mark j+1+r.support.length ≤ p.support.length at bound
      omega
    obtain ⟨k,inB,rfl⟩ := mem_image.mp start
    have right : f (k.val+1)=mark k+1 := by simp [f,k.isLt]
    rw [right]
    by_cases first : k.val=0
    · have left : f k.val=0 := by simp [first,f]
      rw [left]
      obtain ⟨a,hit⟩ := present k
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route b a ne
      have bound := protected_prefix_of_detour p hp (F k) (fun r hr _ => longest r hr)
        (F k) le_rfl r hr dis (touch hit).symm
      change r.support.length ≤ mark k at bound
      omega
    let j : Fin q := ⟨k.val-1,by have := k.isLt; omega⟩
    have prev : j.val+1=k.val := by change k.val-1+1=k.val; omega
    have left : f k.val=mark j+1 := by
      rw [←prev]
      simp [f,j.isLt]
    rw [left]
    obtain ⟨a,ha,b,hb,ne⟩ := (mem_filter.mp inB).2 j prev
    obtain ⟨r,hr,dis,len⟩ := route a b ne
    have ordered : F j < F k := mark.strictMono (show j < k by change j.val < k.val; omega)
    have bound := protected_interval_of_detour p hp (F j) (fun r hr _ => longest r hr)
      (F j) (F k) ordered (Or.inr le_rfl) r hr dis (touch ha) (touch hb).symm
    change mark j+1+r.support.length ≤ mark k at bound
    omega
  have chart := ordinary_path_group_census ports f rfl ending strict detour
  rw [Nat.add_mul,one_mul] at chart room
  obtain ⟨cards,_⟩ := rows_uniform_on_high ports present H u E.card two many size
    private_overflow counts (by omega)
  have cover (v : E) : contactPositions p v.val ⊆ A := by
    intro i hi
    exact mem_biUnion.mpr ⟨v,mem_univ _,hi⟩
  refine ⟨A,cards,cover,?_⟩
  intro v hv
  exact eq_of_subset_of_card_le (cover v) (by change q ≤ _; rw [cards]; exact rows v hv)
end Graph189ContactGroupCensus
end

section
open SimpleGraph Finset
namespace Graph189QuadraticOrder
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem rooted (hc : G.Connected) (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) :
    4*Fintype.card V ≤ 4*(1+G.degree z+k)+(k+1)^2 := by
  classical
  have covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189LayerCover.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  obtain ⟨t,_,ht,hn⟩ := Graph189LayerCover.order_of_cover G hc z k cap (G.neighborFinset z)
    (fun a ha => (G.mem_neighborFinset z a).mp ha) covers
  have hrow : 4*t*(k+1-t) ≤ (k+1)^2 := by
    zify [ht]
    nlinarith [sq_nonneg ((k:ℤ)+1-2*t)]
  nlinarith only [hrow,hn]
theorem second_attained [Nontrivial V] : ∃ z : V, G.degree z = G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases h : ds with
    | nil => simp [h] at len
    | cons a t =>
      cases h' : t with
      | nil => simp [h,h'] at len
      | cons b t => simp
  have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact ⟨z,hz⟩
theorem order (hc : G.Connected) [Nontrivial V]
    (cap : EvenBoundRight G) :
    4*Fintype.card V ≤ 4+8*G.secondSmallestDegree+(G.secondSmallestDegree+1)^2 := by
  obtain ⟨z,hz⟩ := second_attained (G:=G)
  have bound := rooted hc z G.secondSmallestDegree cap
  rw [hz] at bound
  omega
theorem small_degrees (hc : G.Connected) [Nontrivial V]
    (cap : EvenBoundRight G) :
    (G.secondSmallestDegree=3 → Fintype.card V≤11) ∧
    (G.secondSmallestDegree=4 → Fintype.card V≤15) ∧
    (G.secondSmallestDegree=5 → Fintype.card V≤20) := by
  have bound := order hc cap
  constructor
  · intro h
    rw [h] at bound
    omega
  constructor <;> intro h <;> rw [h] at bound <;> omega
end Graph189QuadraticOrder
end

section
namespace Graph189ThirdWidth
theorem quadratic {k l n : ℤ} (degree : 26 ≤ k)
    (lower : k≤3*l) (upper : 3*l ≤ k+2) (order : (l+1)*(k-l+2)-1 ≤ n) :
    k*k+5*k≤5*n := by
  let r := 3*l-k
  have small : 0 ≤ r ∧ r≤2 := by dsimp [r]; omega
  have l0 : 0 ≤ l := by omega
  have budget := mul_nonneg l0 small.1
  have rr := mul_nonneg small.1 (sub_nonneg.mpr small.2)
  dsimp [r] at budget rr
  nlinarith only [order,budget,rr,sq_nonneg l,lower,upper,l0]
theorem incompatible {k n e w : ℤ} (degree : 26 ≤ k) (quad : k*k+5*k≤5*n)
    (e0 : 0 ≤ e) (e2 : e≤2*k)
    (lower : 2*(n-2*k)+k*e≤(k+1)*w)
    (upper : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  have k0 : 0 < k := by omega
  have six : 6*k ≤ n := by
    nlinarith only [quad,mul_nonneg (show 0 ≤ k-25 by omega) k0.le]
  have first : 0 ≤ n-2*k-e-2 := by omega
  have W1 := mul_le_mul_of_nonneg_right lower first
  have W2 := mul_le_mul_of_nonneg_left upper (show 0 ≤ k+1 by omega)
  have slope : 0≤(k-2)*n-5*k*k+k := by
    have slope₁ := mul_nonneg (show 0 ≤ k-2 by omega) (sub_nonneg.mpr six)
    have slope₂ := mul_nonneg k0.le (show 0 ≤ k-11 by omega)
    nlinarith only [slope₁,slope₂]
  have monotone := mul_nonneg e0 slope
  have curvature := mul_nonneg (mul_nonneg k0.le e0) (sub_nonneg.mpr e2)
  have base : 2*(n-2*k-2)*(n-2*k) ≤ k*k*(k+1) := by
    nlinarith only [W1,W2,monotone,curvature]
  have a : k*(k-6)≤5*(n-2*k-2) := by nlinarith only [quad,degree]
  have b : k*(k-6)≤5*(n-2*k) := by nlinarith only [quad,degree]
  have c := mul_le_mul a b (mul_nonneg k0.le (show 0 ≤ k-6 by omega))
    (show 0≤5*(n-2*k-2) by omega)
  have reduced : 2*(k-6)*(k-6)≤25*(k+1) := by
    apply (mul_le_mul_iff_right₀ (mul_pos k0 k0)).mp
    nlinarith only [base,c]
  have growth := mul_nonneg (show 0 ≤ k-26 by omega) (show 0≤2*k+3 by omega)
  nlinarith only [reduced,growth]
end Graph189ThirdWidth
end

section
namespace Graph189ThirdWidth
def F (k m e : ℤ) : ℤ :=
  (m-2*k-e-2)*(2*(m-2*k)+k*e)-k*(k+1)*(k+e)
theorem of_endpoints {k m n e w : ℤ} (degree : 0 ≤ k)
    (room : 4*k+2 ≤ m) (order : m ≤ n) (left : 0 < F k m 0) (right : 0 < F k m (2*k))
    (e0 : 0 ≤ e) (e2 : e≤2*k)
    (lower : 2*(n-2*k)+k*e≤(k+1)*w)
    (upper : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  have ka := mul_nonneg degree e0
  have first : 0 ≤ n-2*k-e-2 := by omega
  have W1 := mul_le_mul_of_nonneg_right lower first
  have W2 := mul_le_mul_of_nonneg_left upper (show 0 ≤ k+1 by omega)
  have lo : 0≤2*(m-2*k)+k*e := by omega
  have transfer := mul_le_mul (show m-2*k-e-2 ≤ n-2*k-e-2 by omega)
    (show 2*(m-2*k)+k*e≤2*(n-2*k)+k*e by omega) lo first
  have val : F k m e≤0 := by unfold F; nlinarith only [W1,W2,transfer]
  let A := (k-2)*m-5*k*k+k
  have curve := mul_nonneg ka (sub_nonneg.mpr e2)
  unfold F at left right val
  by_cases slope : 0 ≤ A
  · have rise := mul_nonneg e0 slope
    dsimp [A] at rise
    nlinarith only [rise,curve,left,val]
  · have fall := mul_nonneg (sub_nonneg.mpr e2) (show 0≤-A by omega)
    dsimp [A] at fall
    nlinarith only [fall,curve,right,val]
theorem endpoint_values {k l : ℤ} (k0 : 19 ≤ k) (k1 : k≤25)
    (l0 : k≤3*l) (l1 : 3*l ≤ k+2) :
    let m := (l+1)*(k-l+2)-1
    4*k+2 ≤ m ∧ 0 < F k m 0 ∧ 0 < F k m (2*k) := by
  have cases : (k=19 ∧ l=7) ∨ (k=20 ∧ l=7) ∨ (k=21 ∧ l=7) ∨ (k=22 ∧ l=8) ∨
      (k=23 ∧ l=8) ∨ (k=24 ∧ l=8) ∨ (k=25 ∧ l=9) := by omega
  rcases cases with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
theorem room_at_third {k l n : ℤ} (degree : 19 ≤ k) (ll : k≤3*l) (lu : 3*l ≤ k+2)
    (order : (l+1)*(k-l+2)-1 ≤ n) : 4*k+2 ≤ n := by
  by_cases big : 26 ≤ k
  · have quad := quadratic big ll lu order
    nlinarith only [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-25 by omega),quad,big]
  · exact (endpoint_values degree (by omega) ll lu).1.trans order
theorem impossible_at_third {k l n e w : ℤ} (degree : 19 ≤ k) (ll : k≤3*l) (lu : 3*l ≤ k+2)
    (order : (l+1)*(k-l+2)-1 ≤ n) (e0 : 0 ≤ e) (e2 : e≤2*k)
    (lower : 2*(n-2*k)+k*e≤(k+1)*w)
    (upper : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  by_cases big : 26 ≤ k
  · exact incompatible big (quadratic big ll lu order) e0 e2 lower upper
  · obtain ⟨room,left,right⟩ := endpoint_values degree (by omega) ll lu
    exact of_endpoints (by omega) room order left right e0 e2 lower upper
end Graph189ThirdWidth
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem omitted_and_path_order {x y : V} (p : G.Walk x y) (path : p.IsPath) :
    (univ \ p.support.toFinset).card+p.support.length=Fintype.card V := by
  have h := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
  rwa [univ_inter,List.toFinset_card_of_nodup path.support_nodup,card_univ] at h
theorem strict_matching_allowance (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (nontrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (on : z∈q.support)
    (longest : ∀ {c d}, ∀ p : G.Walk c d, p.IsPath → z∈p.support → p.length ≤ q.length) :
    G.degree z < G.secondSmallestDegree+1-(univ \ q.support.toFinset).card := by
  classical
  let k := G.secondSmallestDegree
  let d := G.degree z
  let n := Fintype.card V
  let m := (univ \ q.support.toFinset).card
  obtain ⟨half,budget,_⟩ := near_spanning_rooted_exterior connected z least three k5 nontrace cap r hr q hq on longest
  change 2*d ≤ k at half
  change m ≤ k+1-d at budget
  change d < k+1-m
  by_contra! upperBudget
  have sameSize : m=k+1-d := by omega
  have positive : 1 ≤ m := by omega
  have exactSize : m+q.support.length=n := omitted_and_path_order q hq
  have allMax {u v} (t : G.Walk u v) (ht : t.IsPath) (hz : z∈t.support) :
      t.support.length+m ≤ n := by
    have bound := longest t ht hz
    have tl := t.length_support
    have ql := q.length_support
    omega
  have upper := Graph189LayerCutoff.order_of_small_degree G connected z k cap (by omega)
  change n≤1+d+k+d*(k+1-d) at upper
  rw [←sameSize] at upper
  have nBound : n≤(d+1)*m+2*d := by
    have eq : m+d=k+1 := by omega
    nlinarith only [upper,eq]
  let p := r.map (Embedding.induce (G:=G) {w : V | w≠z}).toHom
  have path : p.IsPath := hr.isPath.map Subtype.val_injective
  have supp : p.support=List.map Subtype.val r.support := Walk.support_map _ r
  have absent : z∉p.support := by
    rw [supp]
    intro hz
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hz
    exact v.property eq
  have inside (w : V) (ne : w≠z) : w∈p.support := by
    rw [supp]
    exact List.mem_map.mpr ⟨⟨w,ne⟩,hr.mem_support _,rfl⟩
  have cover : insert z p.support.toFinset=univ := by
    ext w
    simp only [mem_insert,List.mem_toFinset,mem_univ,iff_true]
    exact (em (w=z)).imp_right (inside w)
  have near : p.support.length+1=n := by
    have sz := congrArg Finset.card cover
    rwa [card_insert_of_notMem (fun h => absent (List.mem_toFinset.mp h)),List.toFinset_card_of_nodup path.support_nodup,card_univ] at sz
  have marks : (contactPositions p z).card=d := by
    have sub : G.neighborFinset z⊆p.support.toFinset := fun w hw =>
      List.mem_toFinset.mpr (inside w ((G.mem_neighborFinset _ _).mp hw).ne.symm)
    rw [contact_card_neighbors p path z,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree]
  obtain ⟨g,h,disjoint⟩ := two_tight_contact_gaps p path z absent near m positive (by omega)
    (by rw [marks]; exact nBound) allMax
  have even := two_tight_gaps_force_cap p path z absent near g h disjoint (cap z) (by
    intro i j t ht member total
    have len : t.length=q.length := by
      have tl := t.length_support
      have ql := q.length_support
      change t.support.length+m=n at total
      omega
    have maximal {u v} (w : G.Walk u v) (hw : w.IsPath) (hz : z∈w.support) : w.length ≤ t.length := by
      rw [len]
      exact longest w hw hz
    have cardEq : (univ \ t.support.toFinset).card=m := by
      have h := omitted_and_path_order t ht
      omega
    have uniform := common_marks_of_large_exterior connected z least three k5 nontrace cap r hr t ht member maximal
    obtain ⟨T,_,same⟩ := uniform (by
      change k+1-(univ \ t.support.toFinset).card < (univ \ t.support.toFinset).card
      rw [cardEq]
      omega)
    intro a aOut b bOut w hw edge
    obtain ⟨j,valid,eq⟩ := List.mem_iff_getElem.mp hw
    have hit : t.getVert j=w := (get_at t valid).symm.trans eq
    have wa : a∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => aOut (List.mem_toFinset.mp h)⟩
    have wb : b∈univ \ t.support.toFinset := mem_sdiff.mpr ⟨mem_univ _,fun h => bOut (List.mem_toFinset.mp h)⟩
    have ai : j∈contactPositions t a := (mem_contactPositions t a j).mpr ⟨valid,hit ▸ edge⟩
    have ae : contactPositions t a=T := same ⟨a,wa⟩
    have be : contactPositions t b=T := same ⟨b,wb⟩
    rw [ae,←be] at ai
    have bi := ((mem_contactPositions t b j).mp ai).2
    rwa [hit] at bi)
  omega
theorem order_of_hamiltonian_deletion_up_to_succ_degree (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (nontrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian)
    (index : ℕ) (bound : index ≤ G.degree z+1) :
    (index+1)*(G.secondSmallestDegree-index+2)-1 ≤ Fintype.card V := by
  obtain ⟨a,b,q,hq,on,longest⟩ := exists_longest_containing G z
  have strict := strict_matching_allowance connected z least three k5 nontrace cap r hr q hq on longest
  obtain ⟨_,_,order⟩ := rooted_matching_cone_order connected z least three k5 nontrace cap r hr q hq on longest
  exact order index (by omega)
theorem traceable_of_small_degree_hamiltonian_deletion (connected : G.Connected) (z : V)
    (least : G.degree z=G.minDegree) (three : 3 ≤ G.degree z)
    (small : 3*G.degree z < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian) :
    Traceable G := by
  by_contra nontrace
  let d := G.degree z
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change 3*d < k at small
  have k5 : 5 ≤ k := by omega
  have lower := order_of_hamiltonian_deletion_up_to_succ_degree connected z least three k5 nontrace cap r hr
    (d+1) (by omega)
  have upper := Graph189LayerCutoff.order_of_small_degree G connected z k cap (by omega)
  change (d+2)*(k-(d+1)+2)-1 ≤ n at lower
  change n≤1+d+k+d*(k+1-d) at upper
  have h : k-(d+1)+2=k+1-d := by omega
  rw [h,add_mul] at lower
  omega
end Graph189RootedSplice
open SimpleGraph Finset
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_hamiltonian_minimum_deletion (connected : G.Connected)
    (cap : MaxEvenBound G)
    (degree : 19 ≤ G.secondSmallestDegree) (z : V) (least : G.degree z=G.minDegree)
    (three : 3 ≤ G.degree z)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian) :
    Traceable G := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  let l := (k+2)/3
  change 19 ≤ k at degree
  have point (w : V) : G.distEven w ≤ k+1 := by
    simpa only [k,Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ w))).trans cap
  by_cases small : 3*G.degree z < k
  · exact traceable_of_small_degree_hamiltonian_deletion connected z least three small point r hr
  by_contra nontrace
  have ll : k≤3*l := by dsimp [l]; omega
  have lu : 3*l ≤ k+2 := by dsimp [l]; omega
  have lc : l ≤ G.degree z+1 := by dsimp [l]; omega
  have lower := order_of_hamiltonian_deletion_up_to_succ_degree connected z least three
    (by change 5 ≤ k; omega) nontrace point r hr l lc
  have zord : ((l:ℤ)+1)*((k:ℤ)-l+2)-1 ≤ n := by
    have b : (l+1)*(k-l+2) ≤ n+1 := by change (l+1)*(k-l+2)-1 ≤ n at lower; omega
    have c : ((l:ℤ)+1)*((↑(k-l) : ℤ)+2)≤(n:ℤ)+1 := by exact_mod_cast b
    rw [Nat.cast_sub (by omega : l ≤ k)] at c
    omega
  have degreeZ : (19:ℤ) ≤ k := by exact_mod_cast degree
  have llZ : (k:ℤ)≤3*l := by exact_mod_cast ll
  have luZ : 3*(l:ℤ) ≤ k+2 := by exact_mod_cast lu
  have strong := Graph189ThirdWidth.room_at_third degreeZ llZ luZ zord
  have order : 4*k+2 ≤ n := by exact_mod_cast strong
  obtain ⟨e0,e2,_,lo,hi⟩ := Graph189ActualScalarWidth.bounds connected cap nontrace order
  exact Graph189ThirdWidth.impossible_at_third degreeZ llZ luZ zord e0 e2 lo hi
end Graph189RootedSplice
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order_room_for_two_exchanges {n k d m u : ℕ} (sum : m+u=k+1)
    (below : d+1 ≤ u) (balanced : u ≤ m)
    (upper : n≤1+d+k+d*(k+1-d)) :
    n+2≤(u+1)*(m+1)+u := by
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le below
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (below.trans balanced)
  have ek : k=2*d+1+a+b := by omega
  have et : k+1-d=d+2+a+b := by omega
  rw [et,ek] at upper
  rw [ea,eb]
  nlinarith [Nat.zero_le (a*b)]
def UniformGapExclusion (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (z : V) (m u k : ℕ), 2 ≤ u → u ≤ m → m+u=k+1 →
    (∀ v, G.distEven v ≤ k+1) →
    Fintype.card V+2≤(u+1)*(m+1)+u →
    (∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ z∈p.support ∧
      (univ \ p.support.toFinset).card=m ∧
      ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → z∈q.support → q.length ≤ p.length) →
    (∀ {a b}, ∀ q : G.Walk a b, q.IsPath → z∈q.support →
      (∀ {x y}, ∀ t : G.Walk x y, t.IsPath → z∈t.support → t.length ≤ q.length) →
      (univ \ q.support.toFinset).card=m →
      let E := univ \ q.support.toFinset
      (∀ x y : E, x≠y → ∃ r : (G.induce (E : Set V)).Walk x y, r.IsHamiltonian) ∧
      ∀ x : E, u≤(contactPositions q x.val).card) → False
theorem traceable_of_minimum_deletion_via_uniform_exchange (exchange : UniformGapExclusion G)
    (hc : G.Connected) (z : V) (least : G.degree z=G.minDegree)
    (three : 3 ≤ G.degree z) (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    {a b : {w : V | w≠z}} (r : (G.induce {w : V | w≠z}).Walk a b) (hr : r.IsHamiltonian) :
    Traceable G := by
  classical
  by_contra fail
  obtain ⟨x,y,p,hp,on,longest⟩ := exists_longest_containing G z
  let k := G.secondSmallestDegree
  let d := G.degree z
  let m := (univ \ p.support.toFinset).card
  let u := k+1-m
  obtain ⟨half,small,_⟩ := near_spanning_rooted_exterior hc z least three k5 fail cap r hr p hp on longest
  obtain ⟨_,balanced,_⟩ := rooted_matching_cone_order hc z least three k5 fail cap r hr p hp on longest
  have strict := strict_matching_allowance hc z least three k5 fail cap r hr p hp on longest
  change 2*d ≤ k at half
  change m ≤ k+1-d at small
  change u ≤ m at balanced
  change d < u at strict
  have sum : m+u=k+1 := by dsimp [u]; omega
  have upper := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by omega)
  change Fintype.card V≤1+d+k+d*(k+1-d) at upper
  have room := order_room_for_two_exchanges sum strict balanced upper
  refine exchange z m u k (by change 3 ≤ d at three; omega) balanced sum cap room
    ⟨x,y,p,hp,on,rfl,longest⟩ ?_
  intro a b q hq member maximal same
  obtain ⟨_,_,routes⟩ := near_spanning_rooted_exterior hc z least three k5 fail cap r hr q hq member maximal
  refine ⟨routes,?_⟩
  intro v
  have high := exterior_contact_minimum q hq member least v
  change G.secondSmallestDegree+1-(univ \ q.support.toFinset).card ≤ _ at high
  rw [same] at high
  exact high
end Graph189RootedSplice
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ContactGroupCensus
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem uniform_of_protected_census (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val]∈r.support → r.length ≤ p.length)
    (E : Finset V) (outside : ∀ v∈E, v∉p.support)
    (routes : ∀ a b : E, a≠b → ∃ h : (G.induce (E : Set V)).Walk a b, h.IsHamiltonian)
    (u : ℕ) (two : 2 ≤ u) (balanced : u ≤ E.card)
    (rows : ∀ v : E, u≤(contactPositions p v.val).card)
    (room : p.support.length+E.card+2≤(u+1)*(E.card+1)+u) :
    ∃ A : Finset ℕ, A.card=u ∧ ∀ v : E, contactPositions p v.val=A := by
  classical
  let A : Finset ℕ := univ.biUnion fun v : E => contactPositions p v.val
  let q := A.card
  let mark := A.orderEmbOfFin (show A.card=q from rfl)
  have find (j : ℕ) (hj : j∈A) : ∃ i, mark i=j := by
    let iso := A.orderIsoOfFin (show A.card=q from rfl)
    exact ⟨iso.symm ⟨j,hj⟩,congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)⟩
  have real (i : Fin q) : mark i < p.support.length := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ((mem_contactPositions p v.val _).mp hit).1
  let F (i : Fin q) : Fin p.support.length := ⟨mark i,real i⟩
  let ports (i : Fin q) := (univ : Finset E).filter fun v => mark i∈contactPositions p v.val
  have present (i) : (ports i).Nonempty := by
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have touch {i} {a : E} (h : a∈ports i) : G.Adj p.support[(F i).val] a.val := by
    have e := ((mem_contactPositions p a.val _).mp (mem_filter.mp h).2).2
    change G.Adj (p.support[mark i]'(real i)) a.val
    rwa [get_at p (real i)]
  have rowImage (v : E) : (univ.filter fun i => v∈ports i).image mark = contactPositions p v.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (mem_filter.mp hi).2).2
    · intro h
      obtain ⟨i,val⟩ := find a (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simpa [val] using h⟩⟩,val⟩
  have counts (v : E) : u≤(univ.filter fun i => v∈ports i).card := by
    have size := congrArg Finset.card (rowImage v)
    rw [card_image_of_injective _ mark.injective] at size
    rw [size]
    exact rows v
  have exterior : 1<(univ : Finset E).card := by simpa using (show 1 < E.card by omega)
  obtain ⟨one,_⟩ := card_pos.mp (by omega : 0<(univ : Finset E).card)
  have qpos : 0 < q := by
    have := counts one
    have upper := card_le_card (subset_univ (univ.filter fun i => one∈ports i))
    simp only [card_univ,Fintype.card_fin] at upper
    omega
  have other (a : E) : ∃ b : E, b≠a := by
    obtain ⟨b,_,ne⟩ := exists_mem_ne exterior a
    exact ⟨b,ne⟩
  have route (a b : E) (ne : a≠b) : ExteriorRoute p a.val b.val E.card := by
    obtain ⟨r,hr⟩ := routes a b ne
    exact route_of_induced_hamilton p E outside hr
  let f : ℕ→ℕ
    | 0 => 0
    | i+1 => if h : i < q then mark ⟨i,h⟩+1 else p.support.length+1
  have ending : f (q+1)=p.support.length+1 := by simp [f]
  have strict (i j : ℕ) (lt : i < j) (le : j ≤ q+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have iq : i < q := by omega
        simp only [f,dif_pos iq]
        split <;> rename_i h
        · have lower := mark.strictMono (show (⟨i,iq⟩ : Fin q)<⟨j,h⟩ by change i < j; omega)
          omega
        · have lower := real ⟨i,iq⟩
          omega
  have detour (i : ℕ) (eligible : i∈insert q ((beginnings ports).image Fin.val))
      (keep : t.val < f i ∨ f (i+1) ≤ t.val+1) : E.card ≤ f (i+1)-f i-1 := by
    rcases mem_insert.mp eligible with rfl|start
    · let j : Fin q := ⟨q-1,by omega⟩
      have pos : f q=mark j+1 := by
        have next : q=q-1+1 := by omega
        conv_lhs => rw [next]
        simp [f,j,show q-1 < q by omega]
      rw [pos,ending] at keep ⊢
      obtain ⟨a,hit⟩ := present j
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route a b ne.symm
      have left : t ≤ F j := by change t.val ≤ mark j; have := t.isLt; omega
      have bound := protected_suffix_of_detour p hp t longest (F j) left r hr dis (touch hit)
      change mark j+1+r.support.length ≤ p.support.length at bound
      omega
    obtain ⟨k,inB,rfl⟩ := mem_image.mp start
    have right : f (k.val+1)=mark k+1 := by simp [f,k.isLt]
    rw [right] at keep ⊢
    by_cases first : k.val=0
    · have left : f k.val=0 := by simp [first,f]
      rw [left] at keep ⊢
      obtain ⟨a,hit⟩ := present k
      obtain ⟨b,ne⟩ := other a
      obtain ⟨r,hr,dis,len⟩ := route b a ne
      have inside : F k ≤ t := by change mark k ≤ t.val; omega
      have bound := protected_prefix_of_detour p hp t longest (F k) inside r hr dis (touch hit).symm
      change r.support.length ≤ mark k at bound
      omega
    let j : Fin q := ⟨k.val-1,by have := k.isLt; omega⟩
    have prev : j.val+1=k.val := by change k.val-1+1=k.val; omega
    have left : f k.val=mark j+1 := by
      rw [←prev]
      simp [f,j.isLt]
    rw [left] at keep ⊢
    obtain ⟨a,ha,b,hb,ne⟩ := (mem_filter.mp inB).2 j prev
    obtain ⟨r,hr,dis,len⟩ := route a b ne
    have ordered : F j < F k := mark.strictMono (show j < k by change j.val < k.val; omega)
    have safe : F k ≤ t ∨ t ≤ F j := by change mark k ≤ t.val ∨ t.val ≤ mark j; omega
    have bound := protected_interval_of_detour p hp t longest _ _ ordered safe r hr dis (touch ha) (touch hb).symm
    change mark j+1+r.support.length ≤ mark k at bound
    omega
  have chart := path_group_census ports f t.val rfl ending strict (by omega : 1 ≤ E.card) detour
  have actual : Fintype.card E=E.card := Fintype.card_coe E
  obtain ⟨size,_⟩ := rows_uniform ports present u two (by rwa [actual]) counts (by rw [actual]; omega)
  refine ⟨A,size,?_⟩
  intro v
  apply eq_of_subset_of_card_le (fun i h => mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
  change q ≤ _
  rw [size]
  exact rows v
end Graph189ContactGroupCensus
end

section
open Finset
namespace Graph189ContactGroupCensus
theorem two_swappable_intervals {u m L : ℕ} (f : ℕ→ℕ) (t : ℕ)
    (zero : f 0=0) (ending : f (u+1)=L+1)
    (strict : ∀ i j, i < j → j ≤ u+1 → f i < f j)
    (balance : u ≤ m) (room : L+m+2≤(u+1)*(m+1)+u)
    (lower : ∀ i ≤ u, t < f i ∨ f (i+1) ≤ t+1 → m ≤ f (i+1)-f i-1) :
    ∃ i j, i < j ∧ j ≤ u ∧ (t < f i ∨ f (i+1) ≤ t+1) ∧ (t < f j ∨ f (j+1) ≤ t+1) ∧
      f (i+1)-f i-1=m ∧ f (j+1)-f j-1=m := by
  classical
  let len := fun i => f (i+1)-f i-1
  let safe := fun i => t < f i ∨ f (i+1) ≤ t+1
  let A := range (u+1)
  have total := width_sum f u zero strict
  rw [ending] at total
  change (∑ i∈A,len i)+(u+1)=L+1 at total
  have capacity : (∑ i∈A,len i)+1 ≤ u*m+u := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at room
    omega
  have count : A.card=u+1 := card_range _
  obtain ⟨v,hv,root⟩ : ∃ v∈A, ¬safe v := by
    by_contra! all
    have high := sum_le_sum (s:=A) (f:=fun _ => m) (g:=len)
      (fun i hi => lower i (Nat.le_of_lt_succ (mem_range.mp hi)) (all i hi))
    rw [sum_const,Nat.nsmul_eq_mul,count,Nat.add_mul,Nat.one_mul] at high
    omega
  let B := A.erase v
  have size : B.card=u := by simp [B,card_erase_of_mem hv,count]
  have insideV : f v ≤ t ∧ t+1 < f (v+1) := by change ¬(_∨_) at root; omega
  have weight : 1 ≤ len v := by dsimp [len]; omega
  have outside {i j : ℕ} (hi : i∈A) (hj : j∈A) (ordered : i < j) :
      safe i ∨ safe j := by
    have ord : f (i+1) ≤ f j := by
      rcases eq_or_lt_of_le (by omega : i+1 ≤ j) with eq|lt
      · rw [eq]
      · exact (strict _ _ lt (Nat.le_of_lt (mem_range.mp hj))).le
    change (_∨_) ∨ (_∨_)
    omega
  have legal (i : ℕ) (hi : i∈B) : safe i := by
    obtain ⟨ne,hit⟩ := mem_erase.mp hi
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (outside hit hv lt).resolve_right root
    · exact (outside hv hit lt).resolve_left root
  have part := sum_erase_add (s:=A) len hv
  change (∑ i∈B,len i)+len v=_ at part
  obtain ⟨i,hi,j,hj,ne,li,lj⟩ := two_full_gaps B len size.ge
    (fun i h => lower i (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp h).2)) (legal i h)) (by omega)
  have ib : i ≤ u := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
  have jb : j ≤ u := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,j,lt,jb,legal i hi,legal j hj,li,lj⟩
  · exact ⟨j,i,lt,ib,legal j hj,legal i hi,lj,li⟩
end Graph189ContactGroupCensus
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ContactGroupCensus
namespace Graph189RootedSplice
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem two_full_gaps_on_protected_path (p : G.Walk x y) (hp : p.IsPath)
    (root : V) (t : Fin p.support.length) (index : p.getVert t.val=root)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → root∈r.support → r.length ≤ p.length)
    (E : Finset V) (m u : ℕ) (size : E.card=m) (two : 2 ≤ u) (balanced : u ≤ m)
    (outside : ∀ v∈E, v∉p.support) (a b : E) (ne : a≠b)
    (routes : ∀ i j : E, i≠j → ∃ h : (G.induce (E : Set V)).Walk i j, h.IsHamiltonian)
    (uniform : ∀ v∈p.support, G.Adj v a.val → G.Adj v b.val)
    (marks : (contactPositions p a.val).card=u) (room : p.support.length+m+2≤(u+1)*(m+1)+u) :
    ∃ I J : TightGap p a.val m, List.Disjoint I.block J.block ∧ root∉I.block ∧ root∉J.block := by
  classical
  let z := a.val
  have marksPositive : 1≤(contactPositions p z).card := by dsimp [z]; omega
  let A := contactPositions p z
  let d := A.card
  let L := p.support.length
  let mark : Fin d ↪o ℕ := A.orderEmbOfFin rfl
  have real (i : Fin d) : mark i < L ∧ G.Adj (p.getVert (mark i)) z :=
    (mem_contactPositions p z _).mp (A.orderEmbOfFin_mem rfl i)
  let f : ℕ → ℕ
    | 0 => 0
    | j+1 => if h : j < d then mark ⟨j,h⟩+1 else L+1
  let hi (i : Fin (d+1)) := if h : i.val < d then mark ⟨i.val,h⟩ else L
  have successor (i : Fin (d+1)) : f (i.val+1)=hi i+1 := by
    by_cases h : i.val < d <;> simp [f,hi,h]
  have endBound (i : Fin (d+1)) : hi i ≤ L := by
    dsimp [hi]
    split <;> rename_i h
    · exact (real ⟨i.val,h⟩).1.le
    · rfl
  have loBound (i : Fin (d+1)) : f i.val ≤ hi i := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f]
    | succ j =>
      have jd : j < d := by omega
      change f (j+1) ≤ if t : j+1 < d then mark ⟨j+1,t⟩ else L
      simp only [f,dif_pos jd]
      split <;> rename_i h
      · exact mark.strictMono (show (⟨j,jd⟩ : Fin d) < ⟨j+1,h⟩ by exact Nat.lt_succ_self j)
      · exact (real ⟨j,jd⟩).1
  have before (i : Fin (d+1)) (positive : 0 < f i.val) : G.Adj (p.getVert (f i.val-1)) z := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero => simp [f] at positive
    | succ j =>
      have jd : j < d := by omega
      simpa [f,jd] using (real ⟨j,jd⟩).2
  have after (i : Fin (d+1)) (below : hi i < L) : G.Adj z (p.getVert (hi i)) := by
    by_cases h : i.val < d
    · simpa [hi,h] using (real ⟨i.val,h⟩).2.symm
    · simp [hi,h] at below
  have oneBound (i : Fin (d+1)) : 0 < f i.val ∨ hi i < L := by
    rcases i with ⟨i,ir⟩
    cases i with
    | zero =>
      have h : 0 < d := marksPositive
      exact Or.inr (by simpa [hi,h] using (real ⟨0,h⟩).1)
    | succ j =>
      have jd : j < d := by omega
      exact Or.inl (by simp [f,jd])
  have silent (i : Fin (d+1)) (t : ℕ) (lt : f i.val ≤ t) (tr : t < hi i) : ¬G.Adj z (p.getVert t) := by
    intro edge
    have trange : t < p.support.length := tr.trans_le (endBound i)
    have tin : t∈A := (mem_contactPositions p z t).mpr ⟨trange,edge.symm⟩
    let iso := A.orderIsoOfFin (show A.card=d from rfl)
    let pos : Fin d := iso.symm ⟨t,tin⟩
    have value : mark pos=t := congrArg Subtype.val (iso.apply_symm_apply ⟨t,tin⟩)
    by_cases less : pos.val < i.val
    · rcases i with ⟨iv,ir⟩
      cases iv with
      | zero => exact (Nat.not_lt_zero _ less).elim
      | succ j =>
        have jd : j < d := by omega
        have le : pos≤(⟨j,jd⟩ : Fin d) := by change pos.val ≤ j; exact Nat.le_of_lt_succ less
        have bound := mark.monotone le
        change f (j+1) ≤ t at lt
        rw [show f (j+1)=mark ⟨j,jd⟩+1 by simp [f,jd]] at lt
        omega
    · have iRange : i.val < d := by have := pos.isLt; omega
      have le : (⟨i.val,iRange⟩ : Fin d) ≤ pos := by change i.val ≤ pos.val; omega
      have mono := mark.monotone le
      rw [show hi i=mark ⟨i.val,iRange⟩ by simp [hi,iRange]] at tr
      omega
  have dEqual : d=u := marks
  have fStrict (i j : ℕ) (ij : i < j) (endj : j ≤ d+1) : f i < f j := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [f]
        split <;> omega
      | succ i =>
        have id : i < d := by omega
        simp only [f,dif_pos id]
        split <;> rename_i h
        · have order := mark.strictMono (show (⟨i,id⟩ : Fin d)<⟨j,h⟩ by change i < j; omega)
          omega
        · have limit := (real ⟨i,id⟩).1
          omega
  have insideRoot : root∈p.support := by
    rw [←index,←get_at p t.isLt]
    exact List.getElem_mem _
  have keeps (i : Fin (d+1)) (safe : t.val < f i.val ∨ f (i.val+1) ≤ t.val+1) :
      root∉pathSegment p (f i.val) (hi i) := by
    intro hit
    obtain ⟨j,lo,up,value⟩ := (segment_member p (endBound i) root).mp hit
    have same := hp.getVert_injOn (show j∈{i | i ≤ p.length} by
      have := endBound i; have := p.length_support; change j ≤ p.length; omega)
      (show t.val∈{i | i ≤ p.length} by have := p.length_support; have := t.isLt; change t.val ≤ p.length; omega)
      (value.trans index.symm)
    rw [successor] at safe
    omega
  have full (i : Fin (d+1)) (safe : t.val < f i.val ∨ f (i.val+1) ≤ t.val+1) :
      m ≤ f (i.val+1)-f i.val-1 := by
    obtain ⟨lc,rc⟩ := coordinate_neighbors p z _ _ (loBound i) (endBound i) (before i) (after i)
    obtain ⟨c,v,r,hr,on,sz,_,_⟩ := full_exterior_splice p hp root insideRoot E m size outside
      a b ne routes uniform _ _ _ (by rw [pathSegment,←List.take_add,Nat.add_sub_of_le (loBound i),List.take_append_drop]) (keeps i safe) lc rc
    have atMost := longest r hr on
    have rp := r.length_support
    have pp := p.length_support
    have seg := segment_size p (lo:=f i.val) (endBound i)
    rw [successor]
    omega
  have last : f (d+1)=L+1 := by simp [f]
  obtain ⟨i,j,lt,limit,si,sj,ti,tj⟩ := two_swappable_intervals f t.val rfl last fStrict
    (by omega : d ≤ m) (by simpa [L,dEqual] using room)
    (fun h eh safe => full ⟨h,by omega⟩ safe)
  let I : Fin (d+1) := ⟨i,by omega⟩
  let J : Fin (d+1) := ⟨j,by omega⟩
  have construct (g : Fin (d+1)) (tight : f (g.val+1)-f g.val-1=m) :
      ∃ A : TightGap p z m, A.block=pathSegment p (f g.val) (hi g) := by
    rw [successor] at tight
    have lower := loBound g
    have positive : 0 < m := by omega
    have eq : hi g-f g.val=m := by omega
    obtain ⟨A,hA⟩ := gap_from_coordinates p z (by omega : f g.val < hi g) (endBound g)
      (before g) (after g) (oneBound g) (silent g)
    exact eq ▸ ⟨A,hA⟩
  obtain ⟨X,hX⟩ := construct I ti
  obtain ⟨Y,hY⟩ := construct J tj
  refine ⟨X,Y,?_,by rw [hX]; exact keeps I si,by rw [hY]; exact keeps J sj⟩
  rw [hX,hY]
  apply disjoint_segments p hp (endBound I) (endBound J)
  have beforeJ : f (I.val+1) ≤ f J.val := by
    rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with eq|less
    · change f (i+1) ≤ f j
      rw [eq]
    · exact (fStrict _ _ less (by omega)).le
  rw [successor] at beforeJ
  omega
end Graph189RootedSplice
end
