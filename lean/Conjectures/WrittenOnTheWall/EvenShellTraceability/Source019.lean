import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source018

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FourSingleNeighbor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : V}
theorem ordered_three {A : Finset ℕ} (size : 3 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ l ∈ A, i < j ∧ j < l := by
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp size
  rcases lt_or_gt_of_ne ij with h|h <;> rcases lt_or_gt_of_ne il with t|t <;>
    rcases lt_or_gt_of_ne jl with r|r <;> first
    | exact ⟨i,hi,j,hj,l,hl,by omega,by omega⟩
    | exact ⟨i,hi,l,hl,j,hj,by omega,by omega⟩
    | exact ⟨j,hj,i,hi,l,hl,by omega,by omega⟩
    | exact ⟨j,hj,l,hl,i,hi,by omega,by omega⟩
    | exact ⟨l,hl,i,hi,j,hj,by omega,by omega⟩
    | exact ⟨l,hl,j,hj,i,hi,by omega,by omega⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem port_window (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (off : List.Disjoint q.support p.support)
    {s : ℕ} (mark : s ∈ contactPositions p x) :
    q.support.length ≤ s ∧ s+1+q.support.length ≤ p.support.length := by
  obtain ⟨sr,adj⟩ := (mem_contactPositions p x s).mp mark
  have link : G.Adj p.support[s] x := by rwa [get_at p sr]
  have rev : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using off
  have front := prefix_of_detour p hp longest ⟨s,sr⟩ q.reverse hq.reverse rev link.symm
  have back := suffix_of_detour p hp longest ⟨s,sr⟩ q hq off link
  simp only [Walk.support_reverse,List.length_reverse] at front
  exact ⟨front,back⟩
theorem high_exterior_neighbors (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (low : G.degree z=2) (high : ∀ v, v≠z → 4 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 4)
    (order : Fintype.card V ≤ 13) {x : V} (xz : x≠z) (outside : x∉p.support) :
    2 ≤ (G.neighborFinset x \ p.support.toFinset).card := by
  classical
  let E := G.neighborFinset x \ p.support.toFinset
  change 2 ≤ E.card
  by_contra! small
  have sum := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
  have row := contact_card_neighbors p hp x
  change E.card + _ = G.degree x at sum
  have large := high x xz
  have row3 : 3 ≤ (contactPositions p x).card := by omega
  have shell := single_positions_lt_path_shell p hp longest outside (card_pos.mp (by omega : 0 < (contactPositions p x).card))
  have sub : p.support.toFinset.filter (fun w => G.dist x w=2) ⊆ univ.filter (fun w => G.dist x w=2) :=
    fun w h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have use := (card_le_card sub).trans (quota x)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < E.card by omega)
  have ey := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have yo : y∉p.support := fun mem => (mem_sdiff.mp hy).2 (List.mem_toFinset.mpr mem)
  have yz : y=z := by
    by_contra ne
    have cross := cross_contact_degree p hp longest outside yo ey (quota x)
    have gy := high y ne
    change _ + G.degree y ≤ 4+E.card at cross
    omega
  subst y
  obtain ⟨i,hi,j,hj,l,hl,ij,jl⟩ := ordered_three row3
  obtain ⟨eq1,eq2⟩ := Graph189FourNarrowPorts.three_marks_exact p hp longest outside (quota x) hi hj hl ij jl
  by_cases third : ∃ w, G.Adj z w ∧ w∉p.support ∧ w≠x
  · obtain ⟨w,zw,wo,wx⟩ := third
    let q : G.Walk x w := .cons ey (.cons zw .nil)
    have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,xz,wx.symm,zw.ne])
    have dis : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,outside,yo,wo]
    have wi := port_window p hp longest q hq dis hi
    have wl := port_window p hp longest q hq dis hl
    simp only [q,Walk.support_cons,Walk.support_nil,List.length_cons,List.length_nil] at wi wl
    have total := card_outside_add_path p hp ({x,z,w} : Finset V) (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption)
    simp [xz,wx.symm,zw.ne] at total
    have := p.length_support
    omega
  · have only : G.neighborFinset z \ p.support.toFinset ⊆ {x} := by
      intro w hw
      apply mem_singleton.mpr
      by_contra ne
      exact third ⟨w,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1,
        fun on => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr on),ne⟩
    have lim := card_le_card only
    rw [card_singleton] at lim
    have part := card_sdiff_add_card_inter (G.neighborFinset z) p.support.toFinset
    have contact := contact_card_neighbors p hp z
    change _+_ = G.degree z at part
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (contactPositions p z).card by omega)
    have pair {u v : V} (uo : u∉p.support) (vo : v∉p.support) (adj : G.Adj u v)
        {s : ℕ} (hs : s∈contactPositions p u) : 2 ≤ s ∧ s+3 ≤ p.support.length := by
      let q : G.Walk u v := .cons adj .nil
      have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,adj.ne])
      have dis : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,uo,vo]
      have bound := port_window p hp longest q hq dis hs
      simpa [q,Nat.add_assoc] using bound
    have sep {s : ℕ} (hs : s∈contactPositions p x) : s=t ∨ s+3 ≤ t ∨ t+3 ≤ s := by
      obtain ⟨sr,se⟩ := (mem_contactPositions p x s).mp hs
      obtain ⟨tr,te⟩ := (mem_contactPositions p z t).mp ht
      have A : G.Adj p.support[s] x := by rwa [get_at p sr]
      have B : G.Adj p.support[t] z := by rwa [get_at p tr]
      rcases lt_trichotomy s t with less|same|more
      · exact Or.inr (Or.inl (adjacent_omitted_contact_spacing p hp longest outside yo ey
          ⟨s,sr⟩ ⟨t,tr⟩ less A B))
      · exact Or.inl same
      · exact Or.inr (Or.inr (adjacent_omitted_contact_spacing p hp longest yo outside ey.symm
          ⟨t,tr⟩ ⟨s,sr⟩ more B A))
    have wi := pair outside yo ey hi
    have wl := pair outside yo ey hl
    have wt := pair yo outside ey.symm ht
    have s₁ := sep hi
    have s₂ := sep hj
    have s₃ := sep hl
    have total := card_outside_add_path p hp ({x,z} : Finset V) (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption)
    simp [xz] at total
    have := p.length_support
    omega
end Graph189FourSingleNeighbor
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FourOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem three_deletion (z : V) (zdeg : G.degree z=3) (k4 : G.secondSmallestDegree=4)
    (cap : EvenBoundRight G) (order : Fintype.card V ≤ 14)
    {c d : {v : V | v≠z}} (P : (G.induce {v : V | v≠z}).Walk c d) (hP : P.IsHamiltonian) :
    Traceable G := by
  classical
  obtain ⟨a,b,p,hp,t,eq,longest⟩ := exists_longest_through G z
  refine ⟨a,b,p,hp.isHamiltonian_of_mem (fun x => ?_)⟩
  by_contra omitted
  let E := (p.support.toFinsetᶜ : Finset V)
  let X : E := ⟨x,by simpa [E] using omitted⟩
  have mx : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val]∈r.support → r.length ≤ p.length :=
    fun r hr h => longest r hr (eq ▸ h)
  have low : G.degree p.support[t.val] < G.secondSmallestDegree := by rw [eq,zdeg,k4]; decide
  have gap := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  rw [zdeg] at gap
  change 1+3+(3+1)*E.card ≤ Fintype.card V at gap
  have deg := protected_exterior_minimum p hp t mx low cap X
  rw [k4] at deg
  change 2 ≤ (G.induce (E : Set V)).degree X at deg
  have ub := (G.induce (E : Set V)).degree_lt_card_verts X
  change (G.induce (E : Set V)).degree X < Fintype.card E at ub
  rw [Fintype.card_coe] at ub
  omega
theorem low_traceable (hc : G.Connected)
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (k4 : G.secondSmallestDegree=4) (cap : EvenBoundRight G)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 4)
    (z : V) (zdeg : G.degree z=2 ∨ G.degree z=3) (high : ∀ w, w≠z → 4 ≤ G.degree w) :
    Traceable G := by
  classical
  have order : Fintype.card V ≤ 11+G.degree z := by
    have bound := Graph189QuadraticOrder.rooted hc z 4 (fun v => by simpa only [k4] using cap v)
    omega
  obtain ⟨a,b,p,hp,maximal⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  have retain {c d} (r : G.Walk c d) (hr : r.IsPath) (same : r.length=p.length)
      (w : V) (wz : w≠z) (off : w∉r.support) : 2 ≤ (G.neighborFinset w \ r.support.toFinset).card := by
    have mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ r.length :=
      fun q hq => same ▸ maximal q hq
    rcases zdeg with two|three
    · exact Graph189FourSingleNeighbor.high_exterior_neighbors r hr mx z two high quota (by omega) wz off
    · have minimum (v : V) : 3 ≤ G.degree v := by
        by_cases e : v=z
        · rw [e,three]
        · exact (high v e).trans' (by decide)
      have uniqueLow (u v : V) (hu : G.degree u<4) (hv : G.degree v<4) : u=v := by
        have uz : u=z := by by_contra h; have := high u h; omega
        have vz : v=z := by by_contra h; have := high v h; omega
        exact uz.trans vz.symm
      have wh := high w wz
      have half := (high_exterior_half r hr mx off (quota w) wh minimum uniqueLow).2
      omega
  have every (w : V) (wz : w≠z) : w∈p.support := by
    by_contra off
    have size := Graph189FourLowExterior.three_omitted p hp maximal cuts z zdeg high (retain p hp rfl)
      quota order wz off
    exact Graph189FourLowTriangle.no_triangle p hp maximal z high retain quota (by omega) size
  by_cases present : z∈p.support
  · exact ⟨a,b,p,hp.isHamiltonian_of_mem (fun w => by
      by_cases wz : w=z
      · exact wz ▸ present
      · exact every w wz)⟩
  let S := {w : V | w≠z}
  have sub : ∀ w∈p.support, w∈S := fun w hw e => present (e ▸ hw)
  let q := p.induce S sub
  let f := (Embedding.induce (G:=G) S).toHom
  have mapped : q.map f=p := Walk.map_induce p sub
  have path : q.IsPath := (Walk.isPath_map_iff_of_injective (f:=f) Subtype.val_injective).mp
    (by rw [mapped]; exact hp)
  have hq : q.IsHamiltonian := path.isHamiltonian_of_mem (by
    intro w
    have belongs := every w.val w.property
    have supp : List.map Subtype.val q.support=p.support := by
      calc
        List.map Subtype.val q.support = (q.map f).support := (Walk.support_map f q).symm
        _ = p.support := congrArg (fun r : G.Walk a b => r.support) mapped
    rw [←supp] at belongs
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp belongs
    exact (Subtype.ext eq : t=w) ▸ ht)
  rcases zdeg with two|three
  · exact Graph189FourProtected.traceable_of_two_deletion hc z two k4 cap q hq
  · exact three_deletion z three k4 cap (by omega) q hq
theorem traceable_four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (k4 : G.secondSmallestDegree=4) : Traceable G := by
  classical
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ z : V, (G.induce {v : V | v≠z}).Connected
  · by_cases tie : G.minDegree=4
    · exact Graph189FourTiedOriginal.traceable_tied_four hc cap tie k4
    have cuts (U : Finset V) (small : U.card < 2) : (G.induce {v : V | v∉U}).Connected := by
      by_cases empty : U=∅
      · subst U
        rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
        exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
      exact uncut v
    have minimum := Graph189CutBounds.two_le_degree hc localCap (by omega)
    obtain ⟨z,eq⟩ := G.exists_minimal_degree_vertex
    have least : G.minDegree ≤ G.secondSmallestDegree := by
      let ds := G.degreeSequence
      have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
      have mem : G.secondSmallestDegree ∈ ds := by
        change ds.getD 1 0 ∈ ds
        cases e : ds with
        | nil => simp [e] at len
        | cons a t =>
          cases f : t with
          | nil => simp [e,f] at len
          | cons b r => simp
      have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
        simpa [ds,degreeSequence] using mem
      obtain ⟨w,_,hw⟩ := Multiset.mem_map.mp hm
      exact hw ▸ G.minDegree_le_degree w
    have zlow := minimum z
    have zdeg : G.degree z=2 ∨ G.degree z=3 := by omega
    have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card ≤ 4 := by
      let T := univ.filter (fun w => G.dist v w=2)
      have self : v∉T := by simp [T]
      have sub : insert v T ⊆ univ.filter (fun w => Even (G.dist v w)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bound := card_le_card sub
      rw [card_insert_of_notMem self] at bound
      change T.card+1 ≤ G.distEven v at bound
      have := localCap v
      change T.card ≤ 4
      omega
    apply low_traceable hc cuts k4 (fun v => by simpa [Nat.add_comm] using localCap v) quota z zdeg
    intro w ne
    have pair := degree_pair (G:=G) w z ne
    omega
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189FourOriginal
end

section
open Finset SimpleGraph
namespace Graph189FiveExteriorRoots
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
theorem extend_edge (degrees : ∀ w, 3 ≤ H.degree w) {u a : W} (ua : H.Adj u a) :
    ∃ b c, H.Adj a b ∧ H.Adj b c ∧ u≠b ∧ u≠c ∧ a≠c := by
  classical
  obtain ⟨b,hb,bu⟩ := exists_mem_ne (show 1 < (H.neighborFinset a).card by
    rw [H.card_neighborFinset_eq_degree]; have := degrees a; omega) u
  have ab := (H.mem_neighborFinset _ _).mp hb
  obtain ⟨c,hc⟩ := exists_mem_notMem_of_card_lt_card (s:={u,a}) (t:=H.neighborFinset b) (by
    rw [card_pair ua.ne,H.card_neighborFinset_eq_degree]
    exact degrees b)
  exact ⟨b,c,ab,(H.mem_neighborFinset _ _).mp hc.1,bu.symm,fun e => hc.2 (by simp [e]),fun e => hc.2 (by simp [e])⟩
omit [DecidableEq W] in
theorem four_from (degrees : ∀ w, 3 ≤ H.degree w) (u : W) :
    ∃ v, ∃ q : H.Walk u v, q.IsPath ∧ 4 ≤ q.support.length := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (H.neighborFinset u).card by
    rw [H.card_neighborFinset_eq_degree]; have := degrees u; omega)
  have ua := (H.mem_neighborFinset _ _).mp ha
  obtain ⟨b,c,ab,bc,ub,uc,ac⟩ := extend_edge H degrees ua
  let q : H.Walk u c := .cons ua (.cons ab (.cons bc .nil))
  exact ⟨c,q,Walk.IsPath.mk' (by simp [q,ua.ne,ab.ne,bc.ne,ub,uc,ac]),by simp [q]⟩
theorem last_neighbors (degrees : ∀ w, 3 ≤ H.degree w) {u a b c : W}
    (short : ¬ ∃ v, ∃ q : H.Walk u v, q.IsPath ∧ 5 ≤ q.support.length)
    (ua : H.Adj u a) (ab : H.Adj a b) (bc : H.Adj b c) (ub : u≠b) (uc : u≠c) (ac : a≠c) :
    H.neighborFinset c={u,a,b} := by
  classical
  apply eq_of_subset_of_card_le
  · intro w hw
    by_contra skip
    have cw := (H.mem_neighborFinset _ _).mp hw
    have wu : w≠u := fun e => skip (by simp [e])
    have wa : w≠a := fun e => skip (by simp [e])
    have wb : w≠b := fun e => skip (by simp [e])
    let q : H.Walk u w := .cons ua (.cons ab (.cons bc (.cons cw .nil)))
    exact short ⟨w,q,Walk.IsPath.mk' (by simp [q,ua.ne,ab.ne,bc.ne,cw.ne,ub,uc,ac,wu.symm,wa.symm,wb.symm]),by simp [q]⟩
  · simpa [ua.ne,ub,ab.ne] using degrees c
theorem tetrahedron (degrees : ∀ w, 3 ≤ H.degree w) {u a : W}
    (short : ¬ ∃ v, ∃ q : H.Walk u v, q.IsPath ∧ 5 ≤ q.support.length) (ua : H.Adj u a) :
    ∃ b c, u≠b ∧ u≠c ∧ a≠b ∧ a≠c ∧ b≠c ∧ H.Adj u b ∧ H.Adj u c ∧
      H.neighborFinset a={u,b,c} ∧ H.neighborFinset b={u,a,c} ∧ H.neighborFinset c={u,a,b} := by
  classical
  obtain ⟨b,c,ab,bc,ub,uc,ac⟩ := extend_edge H degrees ua
  have Nc := last_neighbors H degrees short ua ab bc ub uc ac
  have ucE : H.Adj u c := ((H.mem_neighborFinset _ _).mp (by rw [Nc]; simp)).symm
  have acE : H.Adj a c := ((H.mem_neighborFinset _ _).mp (by rw [Nc]; simp)).symm
  have Nb := last_neighbors H degrees short ua acE bc.symm uc ub ab.ne
  have ubE : H.Adj u b := ((H.mem_neighborFinset _ _).mp (by rw [Nb]; simp)).symm
  have Na := last_neighbors H degrees short ubE bc acE.symm uc ua.ne ab.ne.symm
  exact ⟨b,c,ub,uc,ab.ne,ac,bc.ne,ubE,ucE,Na,Nb,Nc⟩
theorem deficient (connected : H.Connected) (degrees : ∀ w, 3 ≤ H.degree w) (u : W)
    (short : ¬ ∃ v, ∃ q : H.Walk u v, q.IsPath ∧ 5 ≤ q.support.length) :
    (∀ v, v≠u → H.Adj u v ∧ H.degree v=3) ∧ (Fintype.card W=4 ∨ 7 ≤ Fintype.card W) := by
  classical
  let T := insert u (H.neighborFinset u)
  have closed (v : W) (hv : v∈T) (w : W) (edge : H.Adj v w) : w∈T := by
    rcases mem_insert.mp hv with rfl|near
    · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr edge)
    have uv := (H.mem_neighborFinset _ _).mp near
    obtain ⟨b,c,_,_,_,_,_,ub,uc,Nv,_,_⟩ := tetrahedron H degrees short uv
    have hit := (H.mem_neighborFinset _ _).mpr edge
    rw [Nv] at hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr ub)
    · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr uc)
  have universal (v : W) (vu : v≠u) : H.Adj u v := by
    have inside : v∈T := by
      by_contra missing
      obtain ⟨w⟩ := connected u v
      obtain ⟨e,_,ein,eout⟩ := w.exists_boundary_dart (T : Set W) (mem_insert_self _ _) missing
      exact eout (closed _ ein _ e.adj)
    exact (H.mem_neighborFinset _ _).mp ((mem_insert.mp inside).resolve_left vu)
  have deg (v : W) (vu : v≠u) : H.degree v=3 := by
    have edge := universal v vu
    obtain ⟨b,c,ub,uc,_,_,bc,_,_,Nv,_,_⟩ := tetrahedron H degrees short edge
    rw [←H.card_neighborFinset_eq_degree,Nv]
    simp [ub,uc,bc]
  refine ⟨fun v h => ⟨universal v h,deg v h⟩,?_⟩
  by_cases four : Fintype.card W=4
  · exact Or.inl four
  apply Or.inr
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (H.neighborFinset u).card by
    rw [H.card_neighborFinset_eq_degree]; have := degrees u; omega)
  have ua := (H.mem_neighborFinset _ _).mp ha
  obtain ⟨b,c,ub,uc,ab,ac,bc,_,_,Na,Nb,Nc⟩ := tetrahedron H degrees short ua
  let B : Finset W := {u,a,b,c}
  have size : B.card=4 := by simp [B,ua.ne,ub,uc,ab,ac,bc]
  have lb := B.card_le_univ
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card (s:=B) (t:=univ) (by rw [card_univ]; omega)
  have bound (t : W) (Hxt : H.Adj x t) (ht : t∈B) : t=u := by
    have no : x≠u ∧ x≠a ∧ x≠b ∧ x≠c := by simpa [B] using hx.2
    have hit := (H.mem_neighborFinset _ _).mpr Hxt.symm
    simp only [B,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · rfl
    all_goals simp_all
  have inc : insert x (H.neighborFinset x \ {u}) ⊆ Bᶜ := by
    intro t ht
    apply mem_compl.mpr
    rcases mem_insert.mp ht with rfl|inN
    · exact hx.2
    · intro tB
      obtain ⟨ed,tu⟩ := mem_sdiff.mp inN
      exact tu (mem_singleton.mpr (bound t ((H.mem_neighborFinset _ _).mp ed) tB))
  have cBound := card_le_card inc
  rw [card_insert_of_notMem (by simp),card_compl,size] at cBound
  have rem := card_sdiff_add_card_inter (H.neighborFinset x) ({u} : Finset W)
  have cap := card_le_card (inter_subset_right (s₁:=H.neighborFinset x) (s₂:={u}))
  rw [card_singleton] at cap
  rw [H.card_neighborFinset_eq_degree] at rem
  have := degrees x
  omega
end Graph189FiveExteriorRoots
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FivePortOrder
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
theorem three_between (size : Fintype.card W ≤ 7) (degrees : ∀ w, 3 ≤ H.degree w) (u v : W) (ne : u≠v) :
    ∃ q : H.Walk u v, q.IsPath ∧ 3 ≤ q.support.length := by
  classical
  let K := H.deleteEdges {s(u,v)}
  let N (r : W) := insert r (H.neighborFinset r)
  have three (r : W) : 4 ≤ (N r).card := by
    rw [show N r=insert r (H.neighborFinset r) from rfl,card_insert_of_notMem (by simp),H.card_neighborFinset_eq_degree]
    have := degrees r
    omega
  have keep {r z : W} (ru : r≠u) (rv : r≠v) (edge : H.Adj r z) : K.Adj r z :=
    SimpleGraph.deleteEdges_adj.mpr ⟨edge,by simp [ru,rv]⟩
  have oneSide {r : W} (ru : r≠u) (rv : r≠v) (z : W) (hz : z∈N r) : K.Reachable r z := by
    rcases mem_insert.mp hz with rfl|on
    · exact Reachable.rfl
    · exact (keep ru rv ((H.mem_neighborFinset _ _).mp on)).reachable
  obtain ⟨c,hc,cv⟩ := exists_mem_ne (show 1 < (H.neighborFinset u).card by have := degrees u; rw [H.card_neighborFinset_eq_degree]; omega) v
  obtain ⟨d,hd,du⟩ := exists_mem_ne (show 1 < (H.neighborFinset v).card by have := degrees v; rw [H.card_neighborFinset_eq_degree]; omega) u
  have uc := (H.mem_neighborFinset _ _).mp hc
  have vd := (H.mem_neighborFinset _ _).mp hd
  have uc' := (keep uc.ne.symm cv uc.symm).reachable.symm
  have vd' := (keep du vd.ne.symm vd.symm).reachable.symm
  have reach : K.Reachable u v := by
    by_contra no
    have dis : Disjoint (N c) (N d) := disjoint_left.mpr (by
      intro z h₁ h₂
      exact no ((uc'.trans (oneSide uc.ne.symm cv z h₁)).trans
        (vd'.trans (oneSide du vd.ne.symm z h₂)).symm))
    have count := (N c ∪ N d).card_le_univ
    rw [card_union_of_disjoint dis] at count
    have := three c
    have := three d
    omega
  obtain ⟨q,hq⟩ := reach.exists_isPath
  have zero : q.length≠0 := fun eq => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,eq⟩)
  have one : q.length≠1 := by
    intro eq
    have edge := Walk.adj_of_length_eq_one eq
    simp [K] at edge
  let incl : K ≤ H := deleteEdges_le _
  refine ⟨q.mapLe incl,hq.mapLe incl,?_⟩
  rw [Walk.length_support,Walk.length_mapLe]
  omega
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mapped {W : Finset V} (p : G.Walk a b) (outside : ∀ z∈W, z∉p.support)
    {u v : W} (q : (G.induce (W : Set V)).Walk u v) (hq : q.IsPath) :
    ∃ r : G.Walk u.val v.val, r.IsPath ∧ List.Disjoint r.support p.support ∧ r.support.length=q.support.length := by
  let inc := (Embedding.induce (G:=G) (W : Set V)).toHom
  have ds : List.Disjoint (q.map inc).support p.support := by
    rw [Walk.support_map,List.disjoint_left]
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact outside t.val t.property
  have len : (q.map inc).support.length=q.support.length := by rw [Walk.support_map,List.length_map]
  exact ⟨q.map inc,hq.map Subtype.val_injective,ds,len⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem order (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support)
    {i j : Fin p.support.length} {u v : W}
    (ij : i < j) (left : G.Adj p.support[i.val] u.val) (right : G.Adj p.support[j.val] v.val)
    (l s d : ℕ)
    (leftTail : ∃ w, ∃ q : (G.induce (W : Set V)).Walk u w, q.IsPath ∧ l ≤ q.support.length)
    (rightTail : ∃ w, ∃ q : (G.induce (W : Set V)).Walk v w, q.IsPath ∧ s ≤ q.support.length)
    (inner : ∃ q : (G.induce (W : Set V)).Walk u v, q.IsPath ∧ d ≤ q.support.length) :
    l+s+d+2 ≤ p.support.length := by
  obtain ⟨_,q,hq,l⟩ := leftTail
  obtain ⟨r,hr,dis,len⟩ := mapped p outside q hq
  have rc : List.Disjoint r.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have f := prefix_of_detour p hp longest i r.reverse hr.reverse rc left.symm
  rw [Walk.support_reverse,List.length_reverse,len] at f
  obtain ⟨_,q',hq',l'⟩ := rightTail
  obtain ⟨r',hr',dis',len'⟩ := mapped p outside q' hq'
  have g := suffix_of_detour p hp longest j r' hr' dis' right
  rw [len'] at g
  obtain ⟨q'',hq'',l''⟩ := inner
  obtain ⟨r'',hr'',dis'',len''⟩ := mapped p outside q'' hq''
  have h := interval_of_detour p hp longest i j ij r'' hr'' dis'' left right.symm
  rw [len''] at h
  omega
end Graph189FivePortOrder
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189FourExterior
namespace Graph189FiveTiedExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem four_omissions (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (minimum : ∀ w, 5 ≤ G.degree w) (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5)
    (limit : Fintype.card V ≤ 20) {x : V} (miss : x∉p.support) : (p.support.toFinsetᶜ : Finset V).card=4 := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=4
  obtain ⟨W,xW,conn,out,bd⟩ := exterior_component p miss
  let H := G.induce (W : Set V)
  have raw (w : V) (off : w∉p.support) : 3 ≤ (G.neighborFinset w \ p.support.toFinset).card := by
    have v := minimum w
    have h := (high_exterior_half p hp maximal off (quota w) v
      (fun t => by have := minimum t; omega) (fun t _ th _ => by have := minimum t; omega)).2
    omega
  have deg (w : W) : 3 ≤ H.degree w := by
    change 3 ≤ (G.induce (W : Set V)).degree w
    rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
    exact raw w (out _ w.property)
  have large : 4 ≤ W.card := by
    let x' : W := ⟨x,xW⟩
    have lower := deg x'
    have ub := H.degree_lt_card_verts x'
    change H.degree x' < Fintype.card W at ub
    rw [Fintype.card_coe] at ub
    omega
  have sub : W ⊆ E := fun t ht => by simpa [E] using out t ht
  have le := card_le_card sub
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have space : 2 ≤ p.support.length := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
      rw [G.card_neighborFinset_eq_degree]; have := minimum x; omega)
    have e := (G.mem_neighborFinset _ _).mp hy
    have bound := maximal e.toWalk e.isPath_toWalk
    rw [e.length_toWalk] at bound
    have := p.length_support
    omega
  obtain ⟨i,j,u,v,ij,ne,left,right⟩ := two_ports p hp W out bd (by omega) space cuts
  by_cases small : W.card ≤ 5
  · have routes (s t : W) (diff : s≠t) : ∃ q : H.Walk s t, q.IsPath ∧ W.card ≤ q.support.length := by
      obtain ⟨q,hq⟩ := Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top (by
        intro w y _ _
        change Fintype.card W+1 ≤ H.degree w+H.degree y
        rw [Fintype.card_coe]
        have := deg w
        have := deg y
        omega) (Graph189TerminalLeafClosure.complete_prescribed s t diff)
      exact ⟨q,hq.isPath,by rw [hq.length_support]; change W.card ≤ Fintype.card W; rw [Fintype.card_coe]⟩
    have tails (s : W) : ∃ t, ∃ q : H.Walk s t, q.IsPath ∧ W.card ≤ q.support.length := by
      by_cases eq : s=u
      · exact ⟨v,routes s v (eq ▸ ne)⟩
      · exact ⟨u,routes s u eq⟩
    have length := detour_order p hp maximal W out ij left right W.card W.card tails (routes u v ne)
    have four : W.card=4 := by omega
    by_contra diff
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (E \ W).card by rw [card_sdiff_of_subset sub]; omega)
    obtain ⟨zE,zW⟩ := mem_sdiff.mp hz
    let N := G.neighborFinset z \ p.support.toFinset
    have incl : insert z N ⊆ E \ W := by
      intro t ht
      rcases mem_insert.mp ht with rfl|member
      · exact hz
      obtain ⟨edge,off⟩ := mem_sdiff.mp member
      refine mem_sdiff.mpr ⟨mem_compl.mpr off,fun tw => ?_⟩
      have bad := bd t tw z ((G.mem_neighborFinset _ _).mp edge).symm zW
      exact (mem_compl.mp zE) (List.mem_toFinset.mpr bad)
    have bound := card_le_card incl
    have notself : z∉N := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
    rw [card_insert_of_notMem notself,card_sdiff_of_subset sub] at bound
    have lower : 3 ≤ N.card := raw z (by simpa [E] using zE)
    omega
  have near : ∃ q : H.Walk u v, q.IsPath ∧ 2 ≤ q.support.length := by
    obtain ⟨q,hq⟩ := conn.exists_isPath u v
    have nz : q.length≠0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,h⟩)
    exact ⟨q,hq,by have := q.length_support; omega⟩
  let Good (w : W) := ∃ t, ∃ q : H.Walk w t, q.IsPath ∧ 5 ≤ q.support.length
  have other (s t : W) (st : s≠t) (bad : ¬Good s) : 7 ≤ W.card ∧ Good t := by
    obtain ⟨all,size⟩ := Graph189FiveExteriorRoots.deficient H conn deg s bad
    change Fintype.card W=4 ∨ 7 ≤ Fintype.card W at size
    rw [Fintype.card_coe] at size
    refine ⟨by omega,?_⟩
    by_contra second
    obtain ⟨univT,_⟩ := Graph189FiveExteriorRoots.deficient H conn deg t second
    have nb : H.neighborFinset t=univ.erase t := by
      ext w
      simp only [H.mem_neighborFinset,mem_erase,mem_univ,and_true]
      exact ⟨fun e => e.ne.symm,fun h => (univT w h).1⟩
    have nc := congrArg Finset.card nb
    rw [H.card_neighborFinset_eq_degree,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_coe] at nc
    have th := (all t st.symm).2
    omega
  have far (bound : W.card ≤ 7) := Graph189FivePortOrder.three_between H
    (by change Fintype.card W ≤ 7; rwa [Fintype.card_coe]) deg u v ne
  have rooted := Graph189FiveExteriorRoots.four_from H deg
  by_cases first : Good u
  · by_cases second : Good v
    · have len := Graph189FivePortOrder.order p hp maximal W out ij left right 5 5 2 first second near
      have more := Graph189FivePortOrder.order p hp maximal W out ij left right 5 5 3 first second (far (by omega))
      omega
    · have bs := (other v u ne.symm second).1
      have len := Graph189FivePortOrder.order p hp maximal W out ij left right 5 4 2 first (rooted v) near
      have more := Graph189FivePortOrder.order p hp maximal W out ij left right 5 4 3 first (rooted v) (far (by omega))
      omega
  · obtain ⟨bs,second⟩ := other u v ne first
    have len := Graph189FivePortOrder.order p hp maximal W out ij left right 4 5 2 (rooted u) second near
    have more := Graph189FivePortOrder.order p hp maximal W out ij left right 4 5 3 (rooted u) second (far (by omega))
    omega
end Graph189FiveTiedExterior
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189OrdinaryTwoMarks
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem exterior_degree (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {m : ℕ} (room : 3 ≤ m) (minimum : ∀ v, m+1 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ m+1)
    (x : (p.support.toFinsetᶜ : Finset V)) :
    m+1 ≤ 2*(G.induce ((p.support.toFinsetᶜ : Finset V) : Set V)).degree x := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  have outside : x.val ∉ p.support := fun h => (mem_compl.mp x.property) (List.mem_toFinset.mpr h)
  have half := (high_exterior_half p hp longest outside (quota _) (minimum _)
    (fun v => by have := minimum v; omega) (fun u _ hu _ => by have := minimum u; omega)).2
  change m+1 ≤ 2*(G.induce (E : Set V)).degree x
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  have same : (G.neighborFinset x.val).filter (fun v => v ∈ (E : Set V)) =
      G.neighborFinset x.val \ p.support.toFinset := by ext v; simp [E]
  rw [same]
  have := minimum x.val
  omega
theorem two_marks (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {m : ℕ} (room : 3 ≤ m) (minimum : ∀ v, m+1 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ m+1)
    (order : Fintype.card V ≤ 4*m+4) (size : (p.support.toFinsetᶜ : Finset V).card = m) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin p.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=m at size
  have out (w : V) (hw : w ∈ E) : w ∉ p.support :=
    fun h => (mem_compl.mp hw) (List.mem_toFinset.mpr h)
  let H := G.induce (E : Set V)
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro u v _ _
    have du := exterior_degree p hp longest room minimum quota u
    have dv := exterior_degree p hp longest room minimum quota v
    change m+1 ≤ 2*H.degree u at du
    change m+1 ≤ 2*H.degree v at dv
    change Fintype.card E+1 ≤ H.degree u + H.degree v
    rw [Fintype.card_coe,size]
    omega
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let A := E.biUnion N
  have rows (w : V) (hw : w ∈ E) : 2 ≤ (N w).card := by
    have d := Graph189DenseExteriorOrder.neighbors_on_path p E
      (fun _ _ v _ no => by simpa [E] using no) hw
    change G.degree w+1 ≤ E.card+(N w).card at d
    have := minimum w
    omega
  have bound : A.card ≤ 2 := by
    by_contra! extra
    obtain ⟨B,n,f,edge⟩ := Graph189ExteriorAttachment.extra_port p E 2 (by omega) rows extra
    have bd := exterior_hamilton_connected_matching p hp longest E (by omega) out routes B
      (card_pos.mp (by omega)) f edge
    rw [n,size] at bd
    omega
  have sub {w : V} (hw : w∈E) : N w ⊆ A := fun _ hi => mem_biUnion.mpr ⟨w,hw,hi⟩
  have same {w : V} (hw : w∈E) : N w=A := eq_of_subset_of_card_le (sub hw) (bound.trans (rows w hw))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  exact ⟨routes,A,le_antisymm bound ((rows w hw).trans (card_le_card (sub hw))),fun v hv i => by
    rw [← same hv]
    simp [N]⟩
end Graph189OrdinaryTwoMarks
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189OrdinaryTwoMarks
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem exclude (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {m : ℕ} (room : 3 ≤ m) (minimum : ∀ v, m+1 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ m+1)
    (order : Fintype.card V ≤ 4*m+4) (size : (p.support.toFinsetᶜ : Finset V).card = m) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=m at size
  obtain ⟨routes,M,card,contacts⟩ := two_marks p hp longest room minimum quota order size
  obtain ⟨u,v,une,pair⟩ := card_eq_two.mp card
  obtain ⟨i,j,ij,pair⟩ : ∃ i j : Fin p.support.length, i < j ∧ M={i,j} := by
    rcases lt_or_gt_of_ne une with h|h
    · exact ⟨u,v,h,pair⟩
    · exact ⟨v,u,h,by simpa [Finset.pair_comm] using pair⟩
  have first : i∈M := by simp [pair]
  have last : j∈M := by simp [pair]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {w : V} (hw : w∈E) : w∉p.support := by simpa [E] using hw
  obtain ⟨w,hw⟩ := routes X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro z hz
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact out c.property
  have qlen : q.support.length=m := by
    change (w.map inc).support.length=m
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=m
    rwa [Fintype.card_coe]
  have touch (t : Fin p.support.length) (ht : t∈M) : G.Adj p.support[t.val] x ∧ G.Adj p.support[t.val] y :=
    ⟨(contacts x hx t).mpr ht,(contacts y hy t).mpr ht⟩
  have front := prefix_of_detour p hp longest i q hq dis (touch i first).2.symm
  have middle := interval_of_detour p hp longest i j ij q hq dis (touch i first).1 (touch j last).2.symm
  have back := suffix_of_detour p hp longest j q hq dis (touch j last).1
  rw [qlen] at front middle back
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have tight : i.val=m ∨ p.support.length-(j.val+1)=m ∨ j.val-(i.val+1)=m := by omega
  have marks (t : Fin p.support.length) : G.Adj p.support[t.val] x ↔ t.val=i.val ∨ t.val=j.val := by
    rw [contacts x hx t,pair]
    simp only [mem_insert,mem_singleton,Fin.ext_iff]
  have naturalMarks : contactPositions p x = {i.val,j.val} := by
    ext l
    constructor
    · intro h
      obtain ⟨hl,edge⟩ := (mem_contactPositions p x l).mp h
      have value := (marks ⟨l,hl⟩).mp (by simpa only [get_at] using edge)
      simpa only [mem_insert,mem_singleton] using value
    · intro h
      rcases mem_insert.mp h with rfl|other
      · exact (mem_contactPositions p x i.val).mpr ⟨i.isLt,by simpa only [get_at] using (touch i first).1⟩
      obtain rfl := mem_singleton.mp other
      exact (mem_contactPositions p x j.val).mpr ⟨j.isLt,by simpa only [get_at] using (touch j last).1⟩
  have uniform (t : Fin p.support.length) {c d} (r : G.Walk c d) (hr : r.IsPath) (_ : p.support[t.val] ∈ r.support)
      (same : r.length=p.length) (z : V) (hz : z∈r.support) (u : V) (hu : u∉r.support)
      (v : V) (hv : v∉r.support) (edge : G.Adj z u) : G.Adj z v := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨_,N,_,common⟩ := two_marks r hr (fun t h => by rw [same]; exact longest t h)
      room minimum quota order (by omega)
    obtain ⟨l,hl,value⟩ := List.mem_iff_getElem.mp hz
    let pos : Fin r.support.length := ⟨l,hl⟩
    rw [←value] at edge ⊢
    exact (common v (by simpa using hv) pos).mpr ((common u (by simpa using hu) pos).mp edge)
  rcases tight with tightLeft|tightRight|tightMiddle
  · have via := interval_exchange_witnesses p hp j M q hq dis touch (uniform j)
      (lo:=0) (hi:=i.val) (by omega) i.isLt.le (by omega) (Or.inr ij.le) (Or.inl rfl)
      (Or.inr ⟨i,first,rfl⟩) (Or.inr i.isLt)
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks i.isLt.le (by omega : 0+m=i.val) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp i M q hq dis touch (uniform i)
      (lo:=j.val+1) (hi:=p.support.length) (by omega) le_rfl (by omega) (Or.inl (by omega))
      (Or.inr ⟨j,last,rfl⟩) (Or.inl rfl) (Or.inl (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks le_rfl (by omega : j.val+1+m=p.support.length) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp i M q hq dis touch (uniform i)
      (lo:=i.val+1) (hi:=j.val) (by omega) j.isLt.le (by omega) (Or.inl (by omega))
      (Or.inr ⟨i,first,rfl⟩) (Or.inr ⟨j,last,rfl⟩) (Or.inl (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks j.isLt.le (by omega : i.val+1+m=j.val) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
end Graph189OrdinaryTwoMarks
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveTiedOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_tied_five (hc : G.Connected)
    (cap : MaxEvenBound G)
    (least : G.minDegree=5) (degree : G.secondSmallestDegree=5) :
    Traceable G := by
  classical
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ z : V, (G.induce {v : V | v≠z}).Connected
  · have minimum (v : V) : 5 ≤ G.degree v := least ▸ G.minDegree_le_degree v
    have order := (Graph189QuadraticOrder.small_degrees hc (fun v => by simpa only [Nat.add_comm] using localCap v)).2.2 degree
    have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card ≤ 5 := by
      let T := univ.filter (fun w => G.dist v w=2)
      have self : v∉T := by simp [T]
      have sub : insert v T ⊆ univ.filter (fun w => Even (G.dist v w)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bound := card_le_card sub
      rw [card_insert_of_notMem self] at bound
      change T.card+1 ≤ G.distEven v at bound
      have := localCap v
      change T.card ≤ 5
      omega
    have cuts (U : Finset V) (small : U.card < 2) : (G.induce {v : V | v∉U}).Connected := by
      by_cases empty : U=∅
      · subst U
        rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
        exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
      exact uncut v
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨a,b,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) x
    refine ⟨a,b,p,hp.isHamiltonian_of_mem (fun v => ?_)⟩
    by_contra missing
    have size := Graph189FiveTiedExterior.four_omissions p hp longest cuts minimum quota order missing
    exact Graph189OrdinaryTwoMarks.exclude p hp longest (m:=4) (by decide) minimum quota order size
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189FiveTiedOriginal
end

section
open SimpleGraph Finset
namespace Graph189FiveOneLowRoots
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
theorem confined {u a b c : W} (short : ¬∃ v, ∃ p : H.Walk u v, p.IsPath ∧ 5 ≤ p.support.length)
    (ua : H.Adj u a) (ab : H.Adj a b) (bc : H.Adj b c) (ub : u≠b) (uc : u≠c) (ac : a≠c) :
    H.neighborFinset c ⊆ {u,a,b} := by
  intro w hw
  by_contra skip
  have cw := (H.mem_neighborFinset _ _).mp hw
  have wu : w≠u := fun e => skip (by simp [e])
  have wa : w≠a := fun e => skip (by simp [e])
  have wb : w≠b := fun e => skip (by simp [e])
  let q : H.Walk u w := .cons ua (.cons ab (.cons bc (.cons cw .nil)))
  exact short ⟨w,q,Walk.IsPath.mk' (by simp [q,ua.ne,ab.ne,bc.ne,cw.ne,ub,uc,ac,wu.symm,wa.symm,wb.symm]),by simp [q]⟩
omit [DecidableEq W] in
theorem high_neighbor (low : ∀ v, 2 ≤ H.degree v)
    (pair : ∀ a b, a≠b → 3 ≤ H.degree a ∨ 3 ≤ H.degree b) (u : W) :
    ∃ a, H.Adj u a ∧ 3 ≤ H.degree a := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (H.neighborFinset u).card from low u)
  rcases pair a b ab with high|high
  · exact ⟨a,(H.mem_neighborFinset _ _).mp ha,high⟩
  · exact ⟨b,(H.mem_neighborFinset _ _).mp hb,high⟩
theorem five_from (low : ∀ v, 2 ≤ H.degree v)
    (pair : ∀ a b, a≠b → 3 ≤ H.degree a ∨ 3 ≤ H.degree b)
    (room : 5 ≤ Fintype.card W) (bound : Fintype.card W ≤ 6) (u : W) :
    ∃ v, ∃ p : H.Walk u v, p.IsPath ∧ 5 ≤ p.support.length := by
  classical
  by_contra short
  obtain ⟨a,ua,highA⟩ := high_neighbor H low pair u
  have rem : 2 ≤ ((H.neighborFinset a).erase u).card := by
    have eq := card_erase_add_one ((H.mem_neighborFinset a u).mpr ua.symm)
    rw [H.card_neighborFinset_eq_degree] at eq
    omega
  obtain ⟨b₁,h₁,b₂,h₂,ne⟩ := one_lt_card.mp rem
  obtain ⟨b,ub,ab,highB⟩ : ∃ b, u≠b ∧ H.Adj a b ∧ 3 ≤ H.degree b := by
    rcases pair _ _ ne with h|h
    · exact ⟨_,(mem_erase.mp h₁).1.symm,(H.mem_neighborFinset _ _).mp (mem_erase.mp h₁).2,h⟩
    · exact ⟨_,(mem_erase.mp h₂).1.symm,(H.mem_neighborFinset _ _).mp (mem_erase.mp h₂).2,h⟩
  obtain ⟨c,hc⟩ := exists_mem_notMem_of_card_lt_card (s:={u,a}) (t:=H.neighborFinset b)
    (by rw [card_pair ua.ne,H.card_neighborFinset_eq_degree]; exact highB)
  have bc := (H.mem_neighborFinset _ _).mp hc.1
  have uc : u≠c := fun e => hc.2 (by simp [e])
  have ac : a≠c := fun e => hc.2 (by simp [e])
  have Nc := confined H short ua ab bc ub uc ac
  have edgeAC : H.Adj a c := by
    by_contra no
    have sub : H.neighborFinset c ⊆ {u,b} := by
      intro v hv
      have h := Nc hv
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact (no ((H.mem_neighborFinset _ _).mp hv).symm).elim
      · exact Or.inr rfl
    have eq : H.neighborFinset c={u,b} := eq_of_subset_of_card_le sub (by rw [card_pair ub]; exact low c)
    have ucE : H.Adj u c := ((H.mem_neighborFinset _ _).mp (by rw [eq]; simp)).symm
    have Na := confined H short ucE bc.symm ab.symm ub ua.ne ac.symm
    have full : H.neighborFinset a={u,c,b} := eq_of_subset_of_card_le Na (by simpa [uc,ub,bc.ne.symm] using highA)
    exact no ((H.mem_neighborFinset _ _).mp (by rw [full]; simp))
  have Nb := confined H short ua edgeAC bc.symm uc ub ab.ne
  have Nb' : H.neighborFinset b={u,a,c} := eq_of_subset_of_card_le Nb (by simpa [ua.ne,uc,ac] using highB)
  have ubE : H.Adj u b := ((H.mem_neighborFinset _ _).mp (by rw [Nb']; simp)).symm
  have Na := confined H short ubE bc edgeAC.symm uc ua.ne ab.ne.symm
  let T : Finset W := {u,a,b,c}
  have size : T.card=4 := by simp [T,ua.ne,ub,uc,ab.ne,ac,bc.ne]
  have boundary (x : W) (outside : x∉T) (t : W) (edge : H.Adj x t) (inside : t∈T) : t=u := by
    have no : x≠u ∧ x≠a ∧ x≠b ∧ x≠c := by simpa [T] using outside
    have e := (H.mem_neighborFinset _ _).mpr edge.symm
    simp only [T,mem_insert,mem_singleton] at inside
    rcases inside with rfl|rfl|rfl|rfl
    · rfl
    · have := Na e
      simp_all
    · have := Nb e
      simp_all
    · have := Nc e
      simp_all
  have debit (x : W) (ox : x∉T) : H.degree x ≤ Tᶜ.card := by
    have inc : insert x (H.neighborFinset x \ {u}) ⊆ Tᶜ := by
      intro t ht
      apply mem_compl.mpr
      rcases mem_insert.mp ht with rfl|inN
      · exact ox
      · intro hT
        obtain ⟨ed,tu⟩ := mem_sdiff.mp inN
        exact tu (mem_singleton.mpr (boundary x ox t ((H.mem_neighborFinset _ _).mp ed) hT))
    have cnt := card_le_card inc
    rw [card_insert_of_notMem (by simp)] at cnt
    have parts := card_sdiff_add_card_inter (H.neighborFinset x) ({u} : Finset W)
    have cap := card_le_card (inter_subset_right (s₁:=H.neighborFinset x) (s₂:={u}))
    rw [card_singleton] at cap
    rw [H.card_neighborFinset_eq_degree] at parts
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Tᶜ.card by rw [card_compl,size]; omega)
  have dx := debit x (mem_compl.mp hx)
  have lx := low x
  obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp (show 1 < Tᶜ.card by omega)
  have d₁ := debit s (mem_compl.mp hs)
  have d₂ := debit t (mem_compl.mp ht)
  have either := pair _ _ st
  rw [card_compl,size] at d₁ d₂
  omega
end Graph189FiveOneLowRoots
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveOneLowRoutes
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
theorem three_between (size : Fintype.card W ≤ 7) (degrees : ∀ w, 2 ≤ H.degree w)
    (pair : ∀ a b, a≠b → 3 ≤ H.degree a ∨ 3 ≤ H.degree b) (u v : W) (ne : u≠v) :
    ∃ q : H.Walk u v, q.IsPath ∧ 3 ≤ q.support.length := by
  classical
  let K := H.deleteEdges {s(u,v)}
  let N (r : W) := insert r (H.neighborFinset r)
  have three (r : W) (high : 3 ≤ H.degree r) : 4 ≤ (N r).card := by
    rw [show N r=insert r (H.neighborFinset r) from rfl,card_insert_of_notMem (by simp),H.card_neighborFinset_eq_degree]
    have := degrees r
    omega
  have keep {r z : W} (ru : r≠u) (rv : r≠v) (edge : H.Adj r z) : K.Adj r z :=
    SimpleGraph.deleteEdges_adj.mpr ⟨edge,by simp [ru,rv]⟩
  have oneSide {r : W} (ru : r≠u) (rv : r≠v) (z : W) (hz : z∈N r) : K.Reachable r z := by
    rcases mem_insert.mp hz with rfl|on
    · exact Reachable.rfl
    · exact (keep ru rv ((H.mem_neighborFinset _ _).mp on)).reachable
  have port (s t : W) : ∃ c ∈ H.neighborFinset s, c≠t ∧ 3 ≤ H.degree c := by
    by_cases high : 3 ≤ H.degree s
    · have lb : 2 ≤ ((H.neighborFinset s).erase t).card := by
        by_cases near : t∈H.neighborFinset s
        · have sz := card_erase_add_one near
          rw [H.card_neighborFinset_eq_degree] at sz
          omega
        · rw [erase_eq_of_notMem near,H.card_neighborFinset_eq_degree]
          omega
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp lb
      rcases pair a b ab with qa|qb
      · exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1,qa⟩
      · exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1,qb⟩
    · obtain ⟨a,ha,ne⟩ := exists_mem_ne (show 1 < (H.neighborFinset s).card from degrees s) t
      exact ⟨a,ha,ne,(pair s a ((H.mem_neighborFinset _ _).mp ha).ne).resolve_left high⟩
  obtain ⟨c,hc,cv,dC⟩ := port u v
  obtain ⟨d,hd,du,dD⟩ := port v u
  have uc := (H.mem_neighborFinset _ _).mp hc
  have vd := (H.mem_neighborFinset _ _).mp hd
  have uc' := (keep uc.ne.symm cv uc.symm).reachable.symm
  have vd' := (keep du vd.ne.symm vd.symm).reachable.symm
  have reach : K.Reachable u v := by
    by_contra no
    have dis : Disjoint (N c) (N d) := disjoint_left.mpr (by
      intro z h₁ h₂
      exact no ((uc'.trans (oneSide uc.ne.symm cv z h₁)).trans
        (vd'.trans (oneSide du vd.ne.symm z h₂)).symm))
    have count := (N c ∪ N d).card_le_univ
    rw [card_union_of_disjoint dis] at count
    have := three c dC
    have := three d dD
    omega
  obtain ⟨q,hq⟩ := reach.exists_isPath
  have zero : q.length≠0 := fun eq => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,eq⟩)
  have one : q.length≠1 := by
    intro eq
    have edge := Walk.adj_of_length_eq_one eq
    simp [K] at edge
  let incl : K ≤ H := deleteEdges_le _
  refine ⟨q.mapLe incl,hq.mapLe incl,?_⟩
  rw [Walk.length_support,Walk.length_mapLe]
  omega
end Graph189FiveOneLowRoutes
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189FourExterior
namespace Graph189FiveLowComponent
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem classify (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (z : V) (low : 3 ≤ G.degree z) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (retain : ∀ w, w≠z → w∉p.support → 3 ≤ (G.neighborFinset w \ p.support.toFinset).card)
    (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5)
    (limit : Fintype.card V ≤ 19) {x : V} (xz : x≠z) (miss : x∉p.support) :
    (p.support.toFinsetᶜ : Finset V).card=4 ∨
      ((p.support.toFinsetᶜ : Finset V).card=5 ∧ z∉p.support ∧ G.neighborFinset z ⊆ p.support.toFinset) := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=4 ∨ E.card=5 ∧ _ ∧ _
  obtain ⟨W,xW,conn,out,bd⟩ := exterior_component p miss
  let H := G.induce (W : Set V)
  have deg (w : W) (wz : w.val≠z) : 3 ≤ H.degree w := by
    change 3 ≤ (G.induce (W : Set V)).degree w
    rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
    exact retain w wz (out _ w.property)
  have large : 4 ≤ W.card := by
    let x' : W := ⟨x,xW⟩
    have lower := deg x' xz
    have ub := H.degree_lt_card_verts x'
    change H.degree x' < Fintype.card W at ub
    rw [Fintype.card_coe] at ub
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have all (w : W) : 2 ≤ H.degree w := by
    by_cases wz : w.val=z
    · obtain ⟨v,hv⟩ := conn.preconnected.exists_adj_of_nontrivial w
      have vz : v.val≠z := fun e => hv.ne (Subtype.ext (wz.trans e.symm))
      have l := half_degree_outside_longest p hp maximal (out w.val w.property) (out v.val v.property)
        (show G.Adj w.val v.val from hv) (quota w.val) (high v.val vz)
      change 2 ≤ (G.induce (W : Set V)).degree w
      rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
      have dw : 3 ≤ G.degree w.val := wz ▸ low
      omega
    · exact (deg w wz).trans' (by decide)
  have pair (u v : W) (ne : u≠v) : 3 ≤ H.degree u ∨ 3 ≤ H.degree v := by
    by_cases uz : u.val=z
    · exact Or.inr (deg v (fun e => ne (Subtype.ext (uz.trans e.symm))))
    · exact Or.inl (deg u uz)
  have sub : W ⊆ E := fun t ht => by simpa [E] using out t ht
  have le := card_le_card sub
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have space : 2 ≤ p.support.length := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
      rw [G.card_neighborFinset_eq_degree]; have := high x xz; omega)
    have e := (G.mem_neighborFinset _ _).mp hy
    have bound := maximal e.toWalk e.isPath_toWalk
    rw [e.length_toWalk] at bound
    have := p.length_support
    omega
  obtain ⟨i,j,u,v,ij,ne,left,right⟩ := two_ports p hp W out bd (by omega) space cuts
  have base : ∃ q : H.Walk u v, q.IsPath ∧ 2 ≤ q.support.length := by
    obtain ⟨q,hq⟩ := conn.exists_isPath u v
    have nz : q.length≠0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,h⟩)
    exact ⟨q,hq,by have := q.length_support; omega⟩
  have path4 (w : W) := Graph189RootedOneLow.rooted_path (H:=H) w
    (conn.preconnected.exists_adj_of_nontrivial w) pair
  have bound := detour_order p hp maximal W out ij left right 4 2 path4 base
  have more := Graph189FiveOneLowRoutes.three_between H (by change Fintype.card W ≤ 7; rw [Fintype.card_coe]; omega) all pair u v ne
  have bound' := detour_order p hp maximal W out ij left right 4 3 path4 more
  have four : W.card=4 := by
    by_contra other
    have paths := Graph189FiveOneLowRoots.five_from H all pair
      (by change 5 ≤ Fintype.card W; rw [Fintype.card_coe]; omega)
      (by change Fintype.card W ≤ 6; rw [Fintype.card_coe]; omega)
    have impossible := detour_order p hp maximal W out ij left right 5 3 paths more
    omega
  have clique (s t : W) (ne : s≠t) : H.Adj s t := by
    have full (w : W) (wz : w.val≠z) : H.neighborFinset w=univ.erase w := by
      apply eq_of_subset_of_card_le (fun a h => mem_erase.mpr ⟨((H.mem_neighborFinset _ _).mp h).ne.symm,mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ w),card_univ,H.card_neighborFinset_eq_degree]
      rw [Fintype.card_coe,four]
      exact deg w wz
    by_cases sz : s.val=z
    · have f := full t (fun e => ne (Subtype.ext (sz.trans e.symm)))
      exact ((H.mem_neighborFinset _ _).mp (f ▸ mem_erase.mpr ⟨ne,mem_univ _⟩)).symm
    · exact (H.mem_neighborFinset _ _).mp ((full s sz) ▸ mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
  have top : (⊤ : SimpleGraph W) ≤ H := fun s t e => clique s t e.ne
  obtain ⟨q,hq⟩ := Graph189TerminalLeafClosure.complete_prescribed u v ne
  have inner : ∃ q : H.Walk u v, q.IsPath ∧ 4 ≤ q.support.length := by
    refine ⟨q.mapLe top,hq.isPath.mapLe top,?_⟩
    rw [Walk.length_support,Walk.length_mapLe,←q.length_support,hq.length_support,Fintype.card_coe,four]
  have fullLen := detour_order p hp maximal W out ij left right 4 4 path4 inner
  by_cases equal : E.card=4
  · exact Or.inl equal
  have five : E.card=5 := by omega
  have only (t : V) (tE : t∈E) (tW : t∉W) : t=z := by
    by_contra diff
    let N := G.neighborFinset t \ p.support.toFinset
    have inc : N ⊆ E \ W := by
      intro w hw
      obtain ⟨edge,off⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_compl.mpr off,fun wW => ?_⟩
      have bad := bd w wW t ((G.mem_neighborFinset _ _).mp edge).symm tW
      exact (mem_compl.mp tE) (List.mem_toFinset.mpr bad)
    have highT : 3 ≤ N.card := retain t diff (by simpa [E] using tE)
    have count := card_le_card inc
    rw [card_sdiff_of_subset sub] at count
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (E \ W).card by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨tE,tW⟩ := mem_sdiff.mp ht
  obtain rfl := only t tE tW
  refine Or.inr ⟨five,by simpa [E] using tE,?_⟩
  intro w hw
  by_contra off
  have wE : w∈E := mem_compl.mpr off
  have edge := (G.mem_neighborFinset _ _).mp hw
  by_cases wW : w∈W
  · exact (mem_compl.mp tE) (List.mem_toFinset.mpr (bd w wW t edge.symm tW))
  · exact edge.ne (only w wE wW).symm
end Graph189FiveLowComponent
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveLowMarks
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem data (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (degree : ∀ v, v≠z → 5 ≤ G.degree v)
    (retained : ∀ v, v≠z → v∉p.support → 3 ≤ (G.neighborFinset v \ p.support.toFinset).card)
    (order : Fintype.card V ≤ 19) (size : (p.support.toFinsetᶜ : Finset V).card = 4) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ u v : E, u≠v → ∃ q : (G.induce (E : Set V)).Walk u v, q.IsHamiltonian) ∧
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      ∀ v∈E, v≠z → ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card=4 at size
  have out {x : V} (hx : x∈E) : x∉p.support := by simpa [E] using hx
  have completeRow {x : V} (hx : x∈E) (nz : x≠z) :
      G.neighborFinset x \ p.support.toFinset=E.erase x := by
    have sub : G.neighborFinset x \ p.support.toFinset ⊆ E.erase x := by
      intro y hy
      obtain ⟨edge,off⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm,mem_compl.mpr off⟩
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hx,size]
    exact retained x nz (out hx)
  have links {x y : E} (ne : x≠y) (xz : x.val≠z) : H.Adj x y := by
    have inRow : y.val∈G.neighborFinset x.val \ p.support.toFinset := by
      rw [completeRow x.property xz]
      exact mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),y.property⟩
    exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp inRow).1
  have allAdj {x y : E} (ne : x≠y) : H.Adj x y := by
    by_cases xz : x.val=z
    · exact (links ne.symm (fun yz => ne (Subtype.ext (xz.trans yz.symm)))).symm
    · exact links ne xz
  have eqTop : H=⊤ := by
    ext x y
    exact ⟨fun h => h.ne,fun h => allAdj h⟩
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    rw [eqTop]
    exact Graph189TerminalLeafClosure.complete_prescribed x y ne
  let K := E.erase z
  have ksize : 2 < K.card := by
    by_cases hz : z∈E
    · have cnt := card_erase_add_one hz
      change 2 < (E.erase z).card
      omega
    · simp [K,erase_eq_of_notMem hz,size]
  let N (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  let A := K.biUnion N
  have rows (v : V) (hv : v∈K) : 2 ≤ (N v).card := by
    obtain ⟨vz,vE⟩ := mem_erase.mp hv
    have lower := degree v vz
    have amount := Graph189DenseExteriorOrder.neighbors_on_path p E
      (fun _ _ t _ absent => by simpa [E] using absent) vE
    change G.degree v+1 ≤ E.card+(N v).card at amount
    omega
  have bound : A.card ≤ 2 := by
    by_contra! extra
    obtain ⟨B,n,f,edge⟩ := Graph189ExteriorAttachment.extra_port p K 2 ksize rows extra
    let inc : K ↪ E := ⟨fun w => ⟨w.val,(mem_erase.mp w.property).2⟩,fun _ _ h => Subtype.ext (congrArg (fun w : E => w.val) h)⟩
    have deb := exterior_hamilton_connected_matching p hp maximal E (by omega) (fun _ hw => out hw) routes
      B (card_pos.mp (by omega)) (f.trans inc) (fun i => edge i)
    rw [size,n] at deb
    omega
  have sub (v : V) (hv : v∈K) : N v ⊆ A := fun _ hi => mem_biUnion.mpr ⟨v,hv,hi⟩
  have same (v : V) (hv : v∈K) : N v=A := eq_of_subset_of_card_le (sub v hv) (bound.trans (rows v hv))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < K.card by omega)
  refine ⟨routes,A,le_antisymm bound ((rows w hw).trans (card_le_card (sub w hw))),?_⟩
  intro v vE vz i
  rw [←same v (mem_erase.mpr ⟨vz,vE⟩)]
  simp [N]
end Graph189FiveLowMarks
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveLowExchange
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem no_four_through (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (on : z∈p.support) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (retain : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length=p.length →
      ∀ w, w≠z → w∉r.support → 3 ≤ (G.neighborFinset w \ r.support.toFinset).card)
    (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5)
    (order : Fintype.card V ≤ 19) (size : (p.support.toFinsetᶜ : Finset V).card=4) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=4 at size
  obtain ⟨routes,M,card,links⟩ := Graph189FiveLowMarks.data p hp longest z high (retain p hp rfl) order size
  have contacts (v : V) (hv : v∈E) := links v hv (fun e => (mem_compl.mp hv) (List.mem_toFinset.mpr (e ▸ on)))
  obtain ⟨u,v,une,pair⟩ := card_eq_two.mp card
  obtain ⟨i,j,ij,pair⟩ : ∃ i j : Fin p.support.length, i < j ∧ M={i,j} := by
    rcases lt_or_gt_of_ne une with h|h
    · exact ⟨u,v,h,pair⟩
    · exact ⟨v,u,h,by simpa [Finset.pair_comm] using pair⟩
  have first : i∈M := by simp [pair]
  have last : j∈M := by simp [pair]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {w : V} (hw : w∈E) : w∉p.support := by simpa [E] using hw
  obtain ⟨w,hw⟩ := routes X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro z hz
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact out c.property
  have qlen : q.support.length=4 := by
    change (w.map inc).support.length=4
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=4
    rwa [Fintype.card_coe]
  have touch (t : Fin p.support.length) (ht : t∈M) : G.Adj p.support[t.val] x ∧ G.Adj p.support[t.val] y :=
    ⟨(contacts x hx t).mpr ht,(contacts y hy t).mpr ht⟩
  have front := prefix_of_detour p hp longest i q hq dis (touch i first).2.symm
  have middle := interval_of_detour p hp longest i j ij q hq dis (touch i first).1 (touch j last).2.symm
  have back := suffix_of_detour p hp longest j q hq dis (touch j last).1
  rw [qlen] at front middle back
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  obtain ⟨n,nr,ev⟩ := List.mem_iff_getElem.mp on
  let t : Fin p.support.length := ⟨n,nr⟩
  have tight : (i.val=4 ∧ i.val ≤ n) ∨
      (p.support.length-(j.val+1)=4 ∧ n ≤ j.val) ∨
      (j.val-(i.val+1)=4 ∧ (n < i.val+1 ∨ j.val ≤ n)) := by omega
  have marks (t : Fin p.support.length) : G.Adj p.support[t.val] x ↔ t.val=i.val ∨ t.val=j.val := by
    rw [contacts x hx t,pair]
    simp only [mem_insert,mem_singleton,Fin.ext_iff]
  have naturalMarks : contactPositions p x = {i.val,j.val} := by
    ext l
    constructor
    · intro h
      obtain ⟨hl,edge⟩ := (mem_contactPositions p x l).mp h
      have value := (marks ⟨l,hl⟩).mp (by simpa only [get_at] using edge)
      simpa only [mem_insert,mem_singleton] using value
    · intro h
      rcases mem_insert.mp h with rfl|other
      · exact (mem_contactPositions p x i.val).mpr ⟨i.isLt,by simpa only [get_at] using (touch i first).1⟩
      obtain rfl := mem_singleton.mp other
      exact (mem_contactPositions p x j.val).mpr ⟨j.isLt,by simpa only [get_at] using (touch j last).1⟩
  have uniform {c d} (r : G.Walk c d) (hr : r.IsPath) (keep : p.support[t.val] ∈ r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (u : V) (hu : u∉r.support)
      (v : V) (hv : v∉r.support) (edge : G.Adj w u) : G.Adj w v := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    have retained : z∈r.support := by simpa only [t,ev] using keep
    obtain ⟨_,N,_,common⟩ := Graph189FiveLowMarks.data r hr (fun q h => by rw [same]; exact longest q h)
      z high (retain r hr same) order (by omega)
    obtain ⟨l,hl,value⟩ := List.mem_iff_getElem.mp hw
    let pos : Fin r.support.length := ⟨l,hl⟩
    rw [←value] at edge ⊢
    exact (common v (by simpa using hv) (fun e => hv (e ▸ retained)) pos).mpr
      ((common u (by simpa using hu) (fun e => hu (e ▸ retained)) pos).mp edge)
  rcases tight with ⟨tightLeft,safe⟩|⟨tightRight,safe⟩|⟨tightMiddle,safe⟩
  · have via := interval_exchange_witnesses p hp t M q hq dis touch uniform
      (lo:=0) (hi:=i.val) (by omega) i.isLt.le (by omega) (Or.inr safe) (Or.inl rfl)
      (Or.inr ⟨i,first,rfl⟩) (Or.inr i.isLt)
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks i.isLt.le (by omega : 0+4=i.val) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp t M q hq dis touch uniform
      (lo:=j.val+1) (hi:=p.support.length) (by omega) le_rfl (by omega) (Or.inl (by change n < j.val+1; omega))
      (Or.inr ⟨j,last,rfl⟩) (Or.inl rfl) (Or.inl (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks le_rfl (by omega : j.val+1+4=p.support.length) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
  · have via := interval_exchange_witnesses p hp t M q hq dis touch uniform
      (lo:=i.val+1) (hi:=j.val) (by omega) j.isLt.le (by omega) safe
      (Or.inr ⟨i,first,rfl⟩) (Or.inr ⟨j,last,rfl⟩) (Or.inl (by omega))
    apply Graph189FourTerminalGap.impossible_of_exact_length p hp (out hx)
      (by omega) (by omega) (by omega) naturalMarks j.isLt.le (by omega : i.val+1+4=j.val) _ via (quota x)
    intro l hl
    have := mem_Ico.mp hl
    omega
end Graph189FiveLowExchange
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveLowInsertion
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem isolated (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {z : V} (off : z∉p.support) (all : G.neighborFinset z ⊆ p.support.toFinset)
    (quota : (univ.filter (fun w => G.dist z w=2)).card < 2*G.degree z) :
    ∃ c d, ∃ q : G.Walk c d, q.IsPath ∧ q.length=p.length ∧ z∈q.support := by
  classical
  by_contra no
  have wide (i : ℕ) (hi : i∈contactPositions p z) (j : ℕ) (hj : j∈contactPositions p z) (ij : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions p z i).mp hi
    obtain ⟨jr,jc⟩ := (mem_contactPositions p z j).mp hj
    have spaced := omitted_contact_spacing p hp maximal off ⟨i,ir⟩ ⟨j,jr⟩ ij
      (by simpa [get_at] using ic) (by simpa [get_at] using jc)
    by_contra! small
    have eq : j=i+2 := by change i+2 ≤ j at spaced; omega
    obtain ⟨c,d,q,hq,same,supp⟩ := swap_contact_midpoint p hp off i (eq ▸ jr) ic (eq ▸ jc)
    apply no ⟨c,d,q,hq,same,?_⟩
    apply List.mem_toFinset.mp
    rw [supp]
    exact mem_insert_self _ _
  have costs := double_positions_le_path_shell p hp maximal off wide
  rw [contact_card_neighbors p hp,inter_eq_left.mpr all,G.card_neighborFinset_eq_degree] at costs
  have sub : p.support.toFinset.filter (fun v => G.dist z v=2) ⊆ univ.filter (fun v => G.dist z v=2) :=
    fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  have := card_le_card sub
  omega
theorem tetrahedron (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {z : V} (old : z∉p.support) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (retain : ∀ w, w≠z → w∉p.support → 3 ≤ (G.neighborFinset w \ p.support.toFinset).card)
    (order : Fintype.card V ≤ 19) (size : (p.support.toFinsetᶜ : Finset V).card=4) :
    ∃ c d, ∃ q : G.Walk c d, q.IsPath ∧ q.length=p.length ∧ z∈q.support := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=4 at size
  obtain ⟨routes,M,card,links⟩ := Graph189FiveLowMarks.data p hp maximal z high retain order size
  obtain ⟨u,v,une,pair⟩ := card_eq_two.mp card
  obtain ⟨i,j,ij,pair⟩ : ∃ i j : Fin p.support.length, i < j ∧ M={i,j} := by
    rcases lt_or_gt_of_ne une with h|h
    · exact ⟨u,v,h,pair⟩
    · exact ⟨v,u,h,by simpa [Finset.pair_comm] using pair⟩
  have first : i∈M := by simp [pair]
  have last : j∈M := by simp [pair]
  have zE : z∈E := by simpa [E] using old
  have many := card_erase_add_one zE
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (E.erase z).card by omega)
  obtain ⟨xz,xE⟩ := mem_erase.mp hx
  obtain ⟨yz,yE⟩ := mem_erase.mp hy
  have get {x y : V} (hx : x∈E) (hy : y∈E) (ne : x≠y) :
      ∃ q : G.Walk x y, q.IsPath ∧ List.Disjoint q.support p.support ∧ q.support.length=4 := by
    let X : E := ⟨x,hx⟩
    let Y : E := ⟨y,hy⟩
    obtain ⟨r,hr⟩ := routes X Y (fun eq => ne (congrArg Subtype.val eq))
    obtain ⟨q,hq,dis,lower⟩ := route_of_induced_hamilton p E (fun _ hw => by simpa [E] using hw) hr
    have sub : q.support.toFinset ⊆ E := by
      intro t ht
      apply mem_compl.mpr
      exact fun on => (List.disjoint_left.mp dis (List.mem_toFinset.mp ht)) (List.mem_toFinset.mp on)
    have ub := card_le_card sub
    rw [List.toFinset_card_of_nodup hq.support_nodup] at ub
    exact ⟨q,hq,dis,by omega⟩
  obtain ⟨q,hq,dis,qlen⟩ := get xE yE xy
  have xi := (links x xE xz i).mpr first
  have yi := (links y yE yz i).mpr first
  have xj := (links x xE xz j).mpr last
  have yj := (links y yE yz j).mpr last
  have front := prefix_of_detour p hp maximal i q hq dis yi.symm
  have middle := interval_of_detour p hp maximal i j ij q hq dis xi yj.symm
  have back := suffix_of_detour p hp maximal j q hq dis xj
  rw [qlen] at front middle back
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have tight : i.val=4 ∨ p.support.length=j.val+1+4 := by omega
  rcases tight with L|R
  · obtain ⟨s,hs,sd,sl⟩ := get zE xE xz.symm
    obtain ⟨c,d,r,hr,supp⟩ := splice_support p hp [] (p.support.take i.val) (p.support.drop i.val)
      (by simp) s hs sd (by simp) (by
        intro v hv
        have head : (p.support.drop i.val).head?=some p.support[i.val] := by simp [List.head?_drop]
        have value : p.support[i.val]=v := by simpa only [head,Option.mem_def,Option.some.injEq] using hv
        exact value ▸ xi.symm)
    have len := congrArg List.length supp
    simp only [List.length_append,List.length_nil,List.length_drop,sl] at len
    refine ⟨c,d,r,hr,by have := p.length_support; have := r.length_support; omega,?_⟩
    rw [supp,List.nil_append,List.mem_append]
    exact Or.inl s.start_mem_support
  · obtain ⟨s,hs,sd,sl⟩ := get xE zE xz
    obtain ⟨c,d,r,hr,supp⟩ := splice_support p hp (p.support.take (j.val+1)) (p.support.drop (j.val+1)) []
      (by simp) s hs sd (by
        intro v hv
        have last' : (p.support.take (j.val+1)).getLast?=some p.support[j.val] :=
          (congrArg List.getLast? (List.take_succ_eq_append_getElem j.isLt)).trans List.getLast?_concat
        have value : p.support[j.val]=v := by simpa only [last',Option.mem_def,Option.some.injEq] using hv
        exact value ▸ xj) (by simp)
    have len := congrArg List.length supp
    simp only [List.length_append,List.length_nil,List.length_take,sl] at len
    refine ⟨c,d,r,hr,by have := p.length_support; have := r.length_support; omega,?_⟩
    rw [supp,List.append_nil,List.mem_append]
    exact Or.inr s.end_mem_support
end Graph189FiveLowInsertion
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FiveHighMinimum
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem low_traceable
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (z : V) (low : 3 ≤ G.degree z) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5) (order : Fintype.card V ≤ 19) :
    Traceable G := by
  classical
  obtain ⟨a,b,p,hp,longest⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  have uniq (u v : V) (hu : G.degree u<5) (hv : G.degree v<5) : u=v := by
    have uz : u=z := by by_contra no; have := high u no; omega
    have vz : v=z := by by_contra no; have := high v no; omega
    exact uz.trans vz.symm
  have minD (w : V) : 3 ≤ G.degree w := by
    by_cases e : w=z
    · exact e ▸ low
    · exact (high w e).trans' (by decide)
  have raw {c d} (r : G.Walk c d) (hr : r.IsPath) (len : r.length=p.length)
      (w : V) (ne : w≠z) (absent : w∉r.support) : 3 ≤ (G.neighborFinset w \ r.support.toFinset).card := by
    have h := high w ne
    have half := (high_exterior_half r hr (fun q hq => len ▸ longest q hq) absent (quota w) h minD uniq).2
    omega
  have through {c d} (r : G.Walk c d) (hr : r.IsPath) (len : r.length=p.length) (inside : z∈r.support) :
      r.IsHamiltonian := by
    apply hr.isHamiltonian_of_mem
    intro w
    by_contra off
    have wz : w≠z := fun e => off (e ▸ inside)
    have mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ r.length :=
      fun q hq => len ▸ longest q hq
    rcases Graph189FiveLowComponent.classify r hr mx cuts z low high (raw r hr len) quota order wz off with four|solo
    · exact Graph189FiveLowExchange.no_four_through r hr mx z inside high
        (fun q hq same => raw q hq (same.trans len)) quota order four
    · exact solo.2.1 inside
  by_cases on : z∈p.support
  · exact ⟨a,b,p,through p hp rfl on⟩
  have charge := quota z
  have insertZ (all : G.neighborFinset z ⊆ p.support.toFinset) :
      ∃ c d, ∃ q : G.Walk c d, q.IsPath ∧ q.length=p.length ∧ z∈q.support :=
    Graph189FiveLowInsertion.isolated p hp longest on all (by omega)
  suffices h : ∃ c d, ∃ q : G.Walk c d, q.IsPath ∧ q.length=p.length ∧ z∈q.support by
    obtain ⟨c,d,q,hq,l,keep⟩ := h
    exact ⟨c,d,q,through q hq l keep⟩
  by_cases other : ∃ w, w≠z ∧ w∉p.support
  · obtain ⟨w,wz,off⟩ := other
    rcases Graph189FiveLowComponent.classify p hp longest cuts z low high (raw p hp rfl) quota order wz off with four|solo
    · exact Graph189FiveLowInsertion.tetrahedron p hp longest on high (raw p hp rfl) order four
    · exact insertZ solo.2.2
  · apply insertZ
    intro w hw
    apply List.mem_toFinset.mpr
    by_contra absent
    exact other ⟨w,((G.mem_neighborFinset _ _).mp hw).ne.symm,absent⟩
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (k5 : G.secondSmallestDegree=5) (three : 3 ≤ G.minDegree) :
    Traceable G := by
  classical
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ z : V, (G.induce {v : V | v≠z}).Connected
  · by_cases tie : G.minDegree=5
    · exact Graph189FiveTiedOriginal.traceable_tied_five hc cap tie k5
    obtain ⟨w,hw⟩ := Graph189QuadraticOrder.second_attained (G:=G)
    obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
    have mBound := G.minDegree_le_degree w
    have zlow : G.degree z<5 := by omega
    have cuts (U : Finset V) (small : U.card < 2) : (G.induce {v : V | v∉U}).Connected := by
      by_cases empty : U=∅
      · subst U
        rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
        exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      rw [show {t : V | t∉({v} : Finset V)}={t : V | t≠v} by ext; simp]
      exact uncut v
    have order : Fintype.card V ≤ 19 := by
      have o := Graph189QuadraticOrder.rooted hc z 5 (fun t => by simpa [k5,Nat.add_comm] using localCap t)
      omega
    have quota (v : V) : (univ.filter (fun t => G.dist v t=2)).card ≤ 5 := by
      let T := univ.filter (fun t => G.dist v t=2)
      have self : v∉T := by simp [T]
      have sub : insert v T ⊆ univ.filter (fun t => Even (G.dist v t)) := by
        intro t ht
        rcases mem_insert.mp ht with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bound := card_le_card sub
      rw [card_insert_of_notMem self] at bound
      change T.card+1 ≤ G.distEven v at bound
      have := localCap v
      change T.card ≤ 5
      omega
    apply low_traceable cuts z (by omega) _ quota order
    intro v ne
    have := degree_pair (G:=G) v z ne
    omega
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189FiveHighMinimum
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveLeafPorts
theorem marks_exact {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (outside : x∉p.support) (quota : (univ.filter (fun z => G.dist x z=2)).card ≤ 5)
    {i j l r : ℕ} (hi : i∈contactPositions p x) (hj : j∈contactPositions p x) (hl : l∈contactPositions p x)
    (hr : r∈contactPositions p x) (ij : i < j) (jl : j < l) (lr : l < r) : i+2=j ∧ j+2=l ∧ l+2=r := by
  classical
  have apart {m n : ℕ} (hm : m∈contactPositions p x) (hn : n∈contactPositions p x) (lt : m < n) : m+2 ≤ n := by
    obtain ⟨mv,me⟩ := (mem_contactPositions p x m).mp hm
    obtain ⟨nv,ne⟩ := (mem_contactPositions p x n).mp hn
    exact omitted_contact_spacing p hp longest outside ⟨m,mv⟩ ⟨n,nv⟩ lt
      (by simpa [get_at] using me) (by simpa [get_at] using ne)
  have first := apart hi hj ij
  have second := apart hj hl jl
  have third := apart hl hr lr
  obtain ⟨ip,ib,im,ia⟩ := shifted_contact p hp longest outside hi
  obtain ⟨jp,jb,jm,ja⟩ := shifted_contact p hp longest outside hj
  obtain ⟨lp,lb,lm,la⟩ := shifted_contact p hp longest outside hl
  obtain ⟨rp,rb,rm,ra⟩ := shifted_contact p hp longest outside hr
  let A : Finset ℕ := {i-1,i+1,j+1,l+1,r+1}
  have acard : A.card=5 := by
    dsimp [A]
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have full (s : ℕ) (inPath : s < p.support.length) (two : G.dist x (p.getVert s)=2) : s∈A := by
    by_contra missing
    let S := insert s A
    have good (t : ℕ) (ht : t∈S) : t < p.support.length ∧ G.dist x (p.getVert t)=2 := by
      simp only [S,A,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> first | assumption | omega
    have inj : Set.InjOn p.getVert (S : Set ℕ) := by
      intro m hm n hn eq
      have := (good m hm).1
      have := (good n hn).1
      have := p.length_support
      exact hp.getVert_injOn (by change m ≤ p.length; omega) (by change n ≤ p.length; omega) eq
    have sub : S.image p.getVert ⊆ univ.filter (fun z => G.dist x z=2) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(good t ht).2⟩
    have c := (card_le_card sub).trans quota
    rw [card_image_of_injOn inj,show S=insert s A from rfl,card_insert_of_notMem missing,acard] at c
    omega
  have m := full (j-1) (by omega) jm
  have n := full (l-1) (by omega) lm
  have o := full (r-1) (by omega) rm
  simp only [A,mem_insert,mem_singleton] at m n o
  omega
theorem four_marks {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → q.length ≤ p.length)
    (outside : x∉p.support) (quota : (univ.filter (fun z => G.dist x z=2)).card ≤ 5)
    (many : 4 ≤ (contactPositions p x).card) :
    ∃ i, i∈contactPositions p x ∧ i+2∈contactPositions p x ∧ i+4∈contactPositions p x ∧ i+6∈contactPositions p x := by
  let N := contactPositions p x
  let A := N.orderEmbOfCardLe many
  have hit (i : Fin 4) : A i∈N := N.orderEmbOfCardLe_mem many i
  obtain ⟨l,m,r⟩ := marks_exact p hp longest outside quota (hit 0) (hit 1) (hit 2) (hit 3)
    (A.strictMono (by decide)) (A.strictMono (by decide)) (A.strictMono (by decide))
  refine ⟨A 0,hit 0,?_,?_,?_⟩
  · rw [l]; exact hit 1
  · rw [show A 0+4=A 2 by omega]; exact hit 2
  · rw [show A 0+6=A 3 by omega]; exact hit 3
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem port_window (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {x y : V} (q : G.Walk x y) (hq : q.IsPath) (off : List.Disjoint q.support p.support)
    {s : ℕ} (mark : s ∈ contactPositions p x) :
    q.support.length ≤ s ∧ s+1+q.support.length ≤ p.support.length := by
  obtain ⟨sr,adj⟩ := (mem_contactPositions p x s).mp mark
  have link : G.Adj p.support[s] x := by rwa [get_at p sr]
  have rev : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using off
  have front := prefix_of_detour p hp longest ⟨s,sr⟩ q.reverse hq.reverse rev link.symm
  have back := suffix_of_detour p hp longest ⟨s,sr⟩ q hq off link
  simp only [Walk.support_reverse,List.length_reverse] at front
  exact ⟨front,back⟩
theorem has_neighbor (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {x : V} (off : x∉p.support) (high : 5 ≤ G.degree x)
    (quota : (univ.filter (fun w => G.dist x w=2)).card ≤ 5) :
    ∃ w, G.Adj x w ∧ w∉p.support := by
  classical
  by_contra! allOn
  have covered : G.neighborFinset x ⊆ p.support.toFinset :=
    fun w hw => List.mem_toFinset.mpr (allOn w ((G.mem_neighborFinset _ _).mp hw))
  have count := contact_card_neighbors p hp x
  rw [inter_eq_left.mpr covered,G.card_neighborFinset_eq_degree] at count
  have shell := single_positions_lt_path_shell p hp maximal off (card_pos.mp (by omega : 0 < (contactPositions p x).card))
  have sub : p.support.toFinset.filter (fun w => G.dist x w=2) ⊆ univ.filter (fun w => G.dist x w=2) :=
    fun w h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have := (card_le_card sub).trans quota
  omega
theorem charged_midpoint (p : G.Walk a b) (hp : p.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {x z : V} (off : x∉p.support) (zo : z∉p.support)
    (only : ∀ v, v∉p.support → v=x ∨ v=z) (high : ∀ v, v≠z → 5 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 5)
    {i : ℕ} (first : i∈contactPositions p x) (last : i+2∈contactPositions p x) :
    G.Adj z (p.getVert (i+1)) := by
  classical
  obtain ⟨_,ad⟩ := (mem_contactPositions p x i).mp first
  obtain ⟨ir,bd⟩ := (mem_contactPositions p x (i+2)).mp last
  obtain ⟨u,v,q,hq,len,supp⟩ := swap_contact_midpoint p hp off i ir ad bd
  let t := p.getVert (i+1)
  have tx : t≠x := fun e => off (e ▸ p.getVert_mem_support _)
  have tz : t≠z := fun e => zo (e ▸ p.getVert_mem_support _)
  have missing : t∉q.support := by
    intro mem
    have on := List.mem_toFinset.mpr mem
    rw [supp] at on
    exact (mem_insert.mp on).elim tx (fun h => (mem_erase.mp h).1 rfl)
  obtain ⟨w,edge,absent⟩ := has_neighbor q hq (fun r hr => len ▸ maximal r hr) missing (high t tz) (quota t)
  have wo : w∉p.support := by
    intro on
    apply absent
    apply List.mem_toFinset.mp
    rw [supp]
    exact mem_insert_of_mem (mem_erase.mpr ⟨edge.ne.symm,List.mem_toFinset.mpr on⟩)
  rcases only w wo with wx|wz
  · apply False.elim
    apply absent
    apply List.mem_toFinset.mp
    rw [supp,wx]
    exact mem_insert_self _ _
  · exact wz ▸ edge.symm
end Graph189FiveLeafPorts
end

section
open SimpleGraph Finset Graph189ExteriorGap Graph189FiveLeafPorts
namespace Graph189FiveLeafNeighbors
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem three (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (z : V) (degree : G.degree z=2) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5)
    (order : Fintype.card V ≤ 16) {x : V} (xz : x≠z) (off : x∉p.support) :
    3 ≤ (G.neighborFinset x \ p.support.toFinset).card := by
  classical
  let N := G.neighborFinset x \ p.support.toFinset
  change 3 ≤ N.card
  by_contra! few
  have large := high x xz
  have sole (w : V) (xw : G.Adj x w) (ow : w∉p.support) : w=z := by
    by_contra wz
    have half := half_degree_outside_longest p hp longest off ow xw (quota x) (high w wz)
    change G.degree x ≤ 2*N.card at half
    omega
  obtain ⟨w,xw,wo⟩ := has_neighbor p hp longest off large (quota x)
  have eq := sole w xw wo
  subst w
  have ed : G.Adj x z := xw
  have zOff : z∉p.support := wo
  have singleton : N={z} := by
    ext v
    constructor
    · intro h
      exact mem_singleton.mpr (sole v ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
        (fun on => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr on)))
    · rintro h
      obtain rfl := mem_singleton.mp h
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ed,fun on => zOff (List.mem_toFinset.mp on)⟩
  have four {v u : V} (nv : G.neighborFinset v \ p.support.toFinset ⊆ {u}) (h : 5 ≤ G.degree v) :
      4 ≤ (contactPositions p v).card := by
    have sz := card_le_card nv
    rw [card_singleton] at sz
    rw [contact_card_neighbors p hp]
    have count := card_sdiff_add_card_inter (G.neighborFinset v) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree] at count
    omega
  obtain ⟨i,h₀,h₂,h₄,h₆⟩ := four_marks p hp longest off (quota x) (four singleton.le large)
  by_cases third : ∃ y, G.Adj z y ∧ y∉p.support ∧ y≠x
  · obtain ⟨y,zy,yo,yx⟩ := third
    let q : G.Walk x y := .cons ed (.cons zy .nil)
    have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,xz,yx.symm,zy.ne])
    have dis : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,off,zOff,yo]
    have vsize : 3+p.support.length ≤ Fintype.card V := by
      have sz := card_outside_add_path p hp ({x,z,y} : Finset V) (by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> assumption)
      simpa [xz,yx.symm,zy.ne,Nat.add_comm] using sz
    have onlyY : G.neighborFinset y \ p.support.toFinset ⊆ {z} := by
      intro d hd
      apply mem_singleton.mpr
      by_contra dz
      have yd := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hd).1
      have dOff : d∉p.support := fun h => (mem_sdiff.mp hd).2 (List.mem_toFinset.mpr h)
      have dx : d≠x := by rintro rfl; exact zy.ne.symm (sole y yd.symm yo)
      let r : G.Walk x d := .cons ed (.cons zy (.cons yd .nil))
      have hr : r.IsPath := Walk.IsPath.mk' (by simp [r,xz,yx.symm,zy.ne,yd.ne,Ne.symm dz,dx.symm])
      have dr : List.Disjoint r.support p.support := by simp [r,List.disjoint_left,off,zOff,yo,dOff]
      have low := port_window p hp longest r hr dr h₀
      have up := port_window p hp longest r hr dr h₆
      simp only [r,Walk.support_cons,Walk.support_nil,List.length_cons,List.length_nil] at low up
      omega
    obtain ⟨j,b₀,b₂,_,b₆⟩ := four_marks p hp longest yo (quota y) (four onlyY (high y zy.ne.symm))
    have rd : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
    have lo := port_window p hp longest q hq dis h₀
    have hi := port_window p hp longest q hq dis h₆
    have lo' := port_window p hp longest q.reverse hq.reverse rd b₀
    have hi' := port_window p hp longest q.reverse hq.reverse rd b₆
    simp only [Walk.support_reverse,List.length_reverse,q,Walk.support_cons,Walk.support_nil,List.length_cons,List.length_nil] at lo hi lo' hi'
    obtain ⟨ir,ie⟩ := (mem_contactPositions p x i).mp h₀
    obtain ⟨jr,je⟩ := (mem_contactPositions p y (j+2)).mp b₂
    have crossed := interval_of_detour p hp longest ⟨i,ir⟩ ⟨j+2,jr⟩ (by change i < j+2; omega) q hq dis
      (by simpa [get_at] using ie) (by simpa [get_at] using je.symm)
    change i+1+q.support.length ≤ j+2 at crossed
    simp only [q,Walk.support_cons,Walk.support_nil,List.length_cons,List.length_nil] at crossed
    omega
  · have lowN : G.neighborFinset z \ p.support.toFinset ⊆ {x} := by
      intro w hw
      apply mem_singleton.mpr
      by_contra ne
      exact third ⟨w,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1,
        fun on => (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr on),ne⟩
    have num := card_le_card lowN
    rw [card_singleton] at num
    have count := card_sdiff_add_card_inter (G.neighborFinset z) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree,degree] at count
    have card := contact_card_neighbors p hp z
    obtain ⟨j,jm⟩ := card_pos.mp (show 0 < (contactPositions p z).card by omega)
    have range {u v : V} (uo : u∉p.support) (vo : v∉p.support) (edge : G.Adj u v)
        {l : ℕ} (hl : l∈contactPositions p u) : 2 ≤ l ∧ l+3 ≤ p.support.length := by
      let q : G.Walk u v := .cons edge .nil
      have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,edge.ne])
      have dis : List.Disjoint q.support p.support := by simp [q,List.disjoint_left,uo,vo]
      simpa [q,Nat.add_assoc] using port_window p hp longest q hq dis hl
    have sep {s : ℕ} (hs : s∈contactPositions p x) : s=j ∨ s+3 ≤ j ∨ j+3 ≤ s := by
      obtain ⟨sr,se⟩ := (mem_contactPositions p x s).mp hs
      obtain ⟨jr,je⟩ := (mem_contactPositions p z j).mp jm
      have A : G.Adj p.support[s] x := by rwa [get_at p sr]
      have B : G.Adj p.support[j] z := by rwa [get_at p jr]
      rcases lt_trichotomy s j with lt|same|gt
      · exact Or.inr (Or.inl (adjacent_omitted_contact_spacing p hp longest off zOff ed ⟨s,sr⟩ ⟨j,jr⟩ lt A B))
      · exact Or.inl same
      · exact Or.inr (Or.inr (adjacent_omitted_contact_spacing p hp longest zOff off ed.symm ⟨j,jr⟩ ⟨s,sr⟩ gt B A))
    have a := range off zOff ed h₀
    have b := range off zOff ed h₆
    have c := range zOff off ed.symm jm
    have s₀ := sep h₀
    have s₂ := sep h₂
    have s₄ := sep h₄
    have s₆ := sep h₆
    have path : 14 ≤ p.support.length := by omega
    let E := (p.support.toFinsetᶜ : Finset V)
    have total := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup] at total
    change p.support.length+E.card=Fintype.card V at total
    have pair : E={x,z} := by
      symm
      apply eq_of_subset_of_card_le (by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · simpa [E] using off
        obtain rfl := mem_singleton.mp h
        simpa [E] using zOff)
      rw [card_pair xz]
      omega
    have only (w : V) (wo : w∉p.support) : w=x ∨ w=z := by
      have mem : w∈E := by simpa [E] using wo
      simpa only [pair,mem_insert,mem_singleton] using mem
    have A := charged_midpoint p hp longest off zOff only high quota h₀ h₂
    have B := charged_midpoint p hp longest off zOff only high quota h₂ (show i+2+2∈contactPositions p x from h₄)
    let v := p.getVert (i+1)
    let w := p.getVert (i+2+1)
    have vw : v≠w := by
      intro h
      have pi := (mem_contactPositions p x (i+6)).mp h₆
      have pl := p.length_support
      have bad := hp.getVert_injOn (show i+1 ≤ p.length by omega) (show i+2+1 ≤ p.length by omega) h
      omega
    have xv : x≠v := fun e => off (e ▸ p.getVert_mem_support _)
    have xw' : x≠w := fun e => off (e ▸ p.getVert_mem_support _)
    have sub : ({x,v,w} : Finset V) ⊆ G.neighborFinset z := by
      intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact (G.mem_neighborFinset _ _).mpr ed.symm
      rcases mem_insert.mp h with rfl|h
      · exact (G.mem_neighborFinset _ _).mpr A
      obtain rfl := mem_singleton.mp h
      exact (G.mem_neighborFinset _ _).mpr B
    have impossible := card_le_card sub
    rw [G.card_neighborFinset_eq_degree,degree] at impossible
    simp [xv,xw',vw] at impossible
end Graph189FiveLeafNeighbors
end

section
open SimpleGraph Finset Graph189ExteriorGap Graph189FourExterior
namespace Graph189FiveTwoOrdinary
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_or_deletion
    (cuts : ∀ U : Finset V, U.card<2 → (G.induce {v : V | v∉U}).Connected)
    (z : V) (degree : G.degree z=2) (high : ∀ w, w≠z → 5 ≤ G.degree w)
    (quota : ∀ w, (univ.filter (fun t => G.dist w t=2)).card ≤ 5) (limit : Fintype.card V ≤ 16) :
    (∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian) ∨
      (∃ c d, ∃ q : (G.induce {v : V | v≠z}).Walk c d, q.IsHamiltonian) := by
  classical
  obtain ⟨a,b,p,hp,maximal⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  let E := (p.support.toFinsetᶜ : Finset V)
  have retain (w : V) (wz : w≠z) (off : w∉p.support) :=
    Graph189FiveLeafNeighbors.three p hp maximal z degree high quota limit wz off
  have every (x : V) (xz : x≠z) : x∈p.support := by
    by_contra miss
    obtain ⟨W,xW,conn,out,bd⟩ := exterior_component p miss
    let H := G.induce (W : Set V)
    have deg (w : W) (wz : w.val≠z) : 3 ≤ H.degree w := by
      change 3 ≤ (G.induce (W : Set V)).degree w
      rw [Graph189DenseExteriorOrder.component_internal_degree p W out bd]
      exact retain w wz (out _ w.property)
    have large : 4 ≤ W.card := by
      let x' : W := ⟨x,xW⟩
      have lower := deg x' xz
      have ub := H.degree_lt_card_verts x'
      change H.degree x' < Fintype.card W at ub
      rw [Fintype.card_coe] at ub
      omega
    let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    have pair (u v : W) (ne : u≠v) : 3 ≤ H.degree u ∨ 3 ≤ H.degree v := by
      by_cases uz : u.val=z
      · exact Or.inr (deg v (fun e => ne (Subtype.ext (uz.trans e.symm))))
      · exact Or.inl (deg u uz)
    have sub : W ⊆ E := fun t ht => by simpa [E] using out t ht
    have le := card_le_card sub
    have total := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup] at total
    change p.support.length+E.card=Fintype.card V at total
    have space : 2 ≤ p.support.length := by
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
        rw [G.card_neighborFinset_eq_degree]; have := high x xz; omega)
      have e := (G.mem_neighborFinset _ _).mp hy
      have bound := maximal e.toWalk e.isPath_toWalk
      rw [e.length_toWalk] at bound
      have := p.length_support
      omega
    obtain ⟨i,j,u,v,ij,ne,left,right⟩ := two_ports p hp W out bd (by omega) space cuts
    have base : ∃ q : H.Walk u v, q.IsPath ∧ 2 ≤ q.support.length := by
      obtain ⟨q,hq⟩ := conn.exists_isPath u v
      have nz : q.length≠0 := fun h => ne (Walk.exists_length_eq_zero_iff.mp ⟨q,h⟩)
      exact ⟨q,hq,by have := q.length_support; omega⟩
    have path4 (w : W) := Graph189RootedOneLow.rooted_path (H:=H) w
      (conn.preconnected.exists_adj_of_nontrivial w) pair
    have bound := detour_order p hp maximal W out ij left right 4 2 path4 base
    have sz : E.card=4 := by omega
    have eq : W=E := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨routes,_,_,_⟩ := Graph189FiveLowMarks.data p hp maximal z high retain (by omega) sz
    have spanning : ∀ s t : W, s≠t → ∃ q : (G.induce (W : Set V)).Walk s t, q.IsHamiltonian := by
      rw [eq]
      exact routes
    obtain ⟨q,hq⟩ := spanning u v ne
    have inner : ∃ q : H.Walk u v, q.IsPath ∧ 4 ≤ q.support.length := by
      refine ⟨q,hq.isPath,?_⟩
      rw [hq.length_support]
      change 4 ≤ Fintype.card W
      rwa [Fintype.card_coe]
    have longer := detour_order p hp maximal W out ij left right 4 4 path4 inner
    omega
  by_cases on : z∈p.support
  · exact Or.inl ⟨a,b,p,hp.isHamiltonian_of_mem (fun w => by
      by_cases e : w=z
      · exact e ▸ on
      · exact every w e)⟩
  let S := {w : V | w≠z}
  have sub : ∀ w∈p.support, w∈S := fun w hw e => on (e ▸ hw)
  let q := p.induce S sub
  let f := (Embedding.induce (G:=G) S).toHom
  have mapped : q.map f=p := Walk.map_induce p sub
  have path : q.IsPath := (Walk.isPath_map_iff_of_injective (f:=f) Subtype.val_injective).mp
    (by rw [mapped]; exact hp)
  refine Or.inr ⟨_,_,q,path.isHamiltonian_of_mem ?_⟩
  intro w
  have belongs := every w.val w.property
  have supp : List.map Subtype.val q.support=p.support := by
    calc
      List.map Subtype.val q.support = (q.map f).support := (Walk.support_map f q).symm
      _ = p.support := congrArg (fun r : G.Walk a b => r.support) mapped
  rw [←supp] at belongs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp belongs
  exact (Subtype.ext eq : t=w) ▸ ht
end Graph189FiveTwoOrdinary
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveTripleMatching
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem forced (p : G.Walk u v) (W : Finset V) (three : W.card=3)
    (x : W) (i : Fin p.support.length) (edge : G.Adj p.support[i.val] x.val)
    (rows : ∀ y : W, y≠x → 3≤((univ : Finset (Fin p.support.length)).filter
      (fun j => G.Adj p.support[j.val] y.val)).card) :
    ∃ M : Finset (Fin p.support.length), M.card=3 ∧ i∈M ∧ ∃ f : M ↪ W,
      ∀ j : M, G.Adj p.support[j.val.val] (f j).val := by
  classical
  let N (y : W) : Finset (Fin p.support.length) := if y=x then {i} else
    univ.filter (fun j => G.Adj p.support[j.val] y.val)
  have hall (T : Finset W) : T.card≤(T.biUnion N).card := by
    by_cases h : ∃ y∈T, y≠x
    · obtain ⟨y,hy,ne⟩ := h
      have card := T.card_le_univ
      rw [Fintype.card_coe,three] at card
      have le : N y ⊆ T.biUnion N := fun z mem => mem_biUnion.mpr ⟨y,hy,mem⟩
      have sz := card_le_card le
      rw [show N y=univ.filter (fun j : Fin p.support.length => G.Adj p.support[j.val] y.val) by
        simp [N,ne]] at sz
      exact card.trans ((rows y ne).trans sz)
    · by_cases empty : T=∅
      · simp [empty]
      obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
      have mem : y=x := by_contra (fun ne => h ⟨y,hy,ne⟩)
      have eq : T={x} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨mem ▸ hy,fun z hz => by_contra (fun ne => h ⟨z,hz,ne⟩)⟩
      simp [eq,N]
  obtain ⟨g,inj,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let M := (univ : Finset W).image g
  let emb : W → M := fun y => ⟨g y,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective emb := by
    constructor
    · intro a b h; exact inj (congrArg Subtype.val h)
    · intro j
      obtain ⟨a,_,eq⟩ := mem_image.mp j.property
      exact ⟨a,Subtype.ext eq⟩
  let e := Equiv.ofBijective emb bij
  have gx : g x=i := by simpa [N] using allowed x
  have size : M.card=W.card := by simpa using Fintype.card_congr e.symm
  refine ⟨M,size.trans three,gx ▸ mem_image_of_mem g (mem_univ x),e.symm.toEmbedding,?_⟩
  intro j
  let a := e.symm j
  have val : g a=j.val := congrArg Subtype.val (e.apply_symm_apply j)
  change G.Adj (p.support.get j.val) a.val
  rw [←val]
  by_cases same : a=x
  · simpa only [same,gx,List.get_eq_getElem] using edge
  · exact (mem_filter.mp (by simpa [N,same] using allowed a :
      g a ∈ univ.filter (fun l : Fin p.support.length => G.Adj p.support[l.val] a.val))).2
def marks (t : ℕ) : Finset ℕ :=
  if t=0 then {1,5,9} else if t=4 then {3,5,9} else if t=8 then {3,7,9} else {3,7,11}
theorem layout {a b c t L : ℕ} (size : L≤13) (interior : 0 < a ∧ c+1 < L)
    (spacing : a+2 ≤ b ∧ b+2 ≤ c) (pos : t < L)
    (pre : a ≤ t → 3 ≤ a) (post : t ≤ c → c+4 ≤ L)
    (first : b ≤ t ∨ t ≤ a → a+4 ≤ b) (second : c ≤ t ∨ t ≤ b → b+4 ≤ c) :
    L=13 ∧ (t=0 ∨ t=4 ∨ t=8 ∨ t=12) ∧ ({a,b,c} : Finset ℕ)=marks t := by
  have patterns : (t=0 ∧ a=1 ∧ b=5 ∧ c=9) ∨ (t=4 ∧ a=3 ∧ b=5 ∧ c=9) ∨
      (t=8 ∧ a=3 ∧ b=7 ∧ c=9) ∨ (t=12 ∧ a=3 ∧ b=7 ∧ c=11) := by omega
  rcases patterns with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    exact ⟨by omega,by decide,by decide⟩
end Graph189FiveTripleMatching
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveTriangleLayout
open Graph189FiveTripleMatching
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem matching_layout (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (E : Finset V) (outside : ∀ a∈E, a∉p.support)
    (routes : ∀ a b : E, a≠b → ExteriorRoute p a.val b.val 3)
    (M : Finset (Fin p.support.length)) (count : M.card=3) (f : M ↪ E)
    (contacts : ∀ i : M, G.Adj p.support[i.val.val] (f i).val) (room : p.support.length≤13) :
    p.support.length=13 ∧ (t.val=0 ∨ t.val=4 ∨ t.val=8 ∨ t.val=12) ∧
    M.image Fin.val=marks t.val := by
  classical
  let A := M.orderEmbOfFin count
  let B := M.orderIsoOfFin count
  let T := fun i : Fin 3 => f (B i)
  have touch (i : Fin 3) : G.Adj p.support[(A i).val] (T i).val := contacts (B i)
  have inj : Function.Injective T := f.injective.comp B.injective
  have lt1 : (A 0).val < (A 1).val := A.strictMono (by decide : (0:Fin 3)<1)
  have lt2 : (A 1).val < (A 2).val := A.strictMono (by decide : (1:Fin 3)<2)
  have pre (safe : (A 0).val ≤ t.val) : 3≤(A 0).val := by
    obtain ⟨q,hq,dis,len⟩ := routes (T 1) (T 0) (inj.ne (by decide))
    exact len.trans (protected_prefix_of_detour p hp t mx _ safe q hq dis (touch 0).symm)
  have post (safe : t.val≤(A 2).val) : (A 2).val+4 ≤ p.support.length := by
    obtain ⟨q,hq,dis,len⟩ := routes (T 2) (T 0) (inj.ne (by decide))
    have bound := protected_suffix_of_detour p hp t mx _ safe q hq dis (touch 2)
    omega
  have step (i j : Fin 3) (ij : i < j) (safe : (A j).val ≤ t.val ∨ t.val≤(A i).val) :
      (A i).val+4≤(A j).val := by
    obtain ⟨q,hq,dis,len⟩ := routes (T i) (T j) (inj.ne ij.ne)
    have bd := protected_interval_of_detour p hp t mx _ _ (A.strictMono ij) safe
      q hq dis (touch i) (touch j).symm
    omega
  have first := step 0 1 (by decide)
  have second := step 1 2 (by decide)
  have bound := (A 2).isLt
  obtain ⟨len,pos,pattern⟩ := layout (t:=t.val) room (by constructor <;> omega)
    (by constructor <;> omega) t.isLt pre post first second
  refine ⟨len,pos,?_⟩
  rw [←pattern]
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have ran : i∈Set.range A := by rwa [show Set.range A=(M : Set _) from M.range_orderEmbOfFin count]
    obtain ⟨q,rfl⟩ := ran
    fin_cases q <;> simp
  · intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact mem_image_of_mem _ (M.orderEmbOfFin_mem count _)
theorem data (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (k5 : G.secondSmallestDegree=5) (order : Fintype.card V≤16)
    (size : (p.support.toFinsetᶜ : Finset V).card=3) :
    let E := (p.support.toFinsetᶜ : Finset V)
    p.support.length=13 ∧ (t.val=0 ∨ t.val=4 ∨ t.val=8 ∨ t.val=12) ∧
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
    ∀ x∈E, contactPositions p x=marks t.val := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let F := G.induce (E : Set V)
  change E.card=3 at size
  have out (w : V) (h : w∈E) : w∉p.support := by simpa [E] using h
  have half (x : E) : 2 ≤ F.degree x := by
    have h := protected_exterior_minimum p hp t mx low cap x
    simpa only [k5] using h
  have paths (x y : E) (ne : x≠y) : ∃ q : F.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=F) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro a b _ _
    change Fintype.card E+1 ≤ F.degree a+F.degree b
    rw [Fintype.card_coe,size]
    have := half a
    have := half b
    omega
  have routes (x y : E) (ne : x≠y) : ExteriorRoute p x.val y.val 3 := by
    obtain ⟨q,hq⟩ := paths x y ne
    simpa only [size] using route_of_induced_hamilton p E out hq
  let N (x : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] x)
  have many (w : V) (hw : w∈E) : 3≤(N w).card := by
    have hi := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G)
      w p.support[t.val] (fun eq => out w hw (eq ▸ List.getElem_mem _))).resolve_right (not_le.mpr low)
    have bound := Graph189DenseExteriorOrder.neighbors_on_path p E
      (fun _ _ v _ miss => by simpa [E] using miss) hw
    change G.degree w+1 ≤ E.card+(N w).card at bound
    omega
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have classify (x : E) {j : Fin p.support.length} (h : j∈N x.val) :
      p.support.length=13 ∧ (t.val=0 ∨ t.val=4 ∨ t.val=8 ∨ t.val=12) ∧ j.val∈marks t.val := by
    obtain ⟨M,count,inside,f,edges⟩ := forced p E size x j (mem_filter.mp h).2
      (fun y _ => many _ y.property)
    obtain ⟨len,pos,eq⟩ := matching_layout p hp t mx E out routes M count f edges (by omega)
    exact ⟨len,pos,eq ▸ mem_image_of_mem Fin.val inside⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(N w).card by have := many w hw; omega)
  obtain ⟨len,pos,_⟩ := classify ⟨w,hw⟩ hi
  refine ⟨len,pos,paths,?_⟩
  intro x hx
  have image : (N x).image Fin.val=contactPositions p x := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_contactPositions p x _).mpr ⟨i.isLt,by simpa [get_at] using (mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hj,edge⟩ := (mem_contactPositions p x j).mp h
      exact mem_image.mpr ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,by simpa [get_at] using edge⟩,rfl⟩
  rw [←image]
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (classify ⟨x,hx⟩ hi).2.2
  · rw [card_image_of_injective _ Fin.val_injective]
    have count : (marks t.val).card=3 := by
      rcases pos with h|h|h|h <;> rw [h] <;> decide
    rw [count]
    exact many x hx
end Graph189FiveTriangleLayout
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189FiveTripleMatching
namespace Graph189FiveTriangleExchange
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
def start (t : ℕ) := if t=0 then 10 else 0
def slots (t : ℕ) := Ico (start t) (start t+3) ∪
  ((marks t).image (fun i => i-1) ∪ (marks t).image (fun i => i+1))
theorem exclude (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (k5 : G.secondSmallestDegree=5) (order : Fintype.card V≤16)
    (size : (p.support.toFinsetᶜ : Finset V).card=3) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card=3 at size
  obtain ⟨length,pos,paths,links⟩ := Graph189FiveTriangleLayout.data p hp t mx low cap k5 order size
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  obtain ⟨s,hs⟩ := paths X Y (fun e => ne (congrArg Subtype.val e))
  let f := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := s.map f
  have hq := hs.isPath.map Subtype.val_injective (f:=f)
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro w hw
    rw [show q.support=s.support.map f from Walk.support_map _ _] at hw
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
    have := w.property
    simpa [E,f] using this
  have qlen : q.support.length=3 := by
    change (s.map f).support.length=3
    rw [Walk.support_map,List.length_map,hs.length_support]
    exact (Fintype.card_coe E).trans size
  let M := (univ : Finset (Fin p.support.length)).filter (fun i => i.val∈marks t.val)
  have touch (i : Fin p.support.length) (hi : i∈M) : G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y := by
    have get (w : V) (hw : w∈E) : G.Adj p.support[i.val] w := by
      have mark : i.val∈contactPositions p w := (links w hw).symm ▸ (mem_filter.mp hi).2
      simpa [get_at] using ((mem_contactPositions p w _).mp mark).2
    exact ⟨get x hx,get y hy⟩
  have common {i j} (r : G.Walk i j) (hr : r.IsPath) (on : p.support[t.val]∈r.support)
      (len : r.length=p.length) (w : V) (hw : w∈r.support) (a : V) (ha : a∉r.support)
      (b : V) (hb : b∉r.support) (wa : G.Adj w a) : G.Adj w b := by
    have rl : r.support.length=p.support.length := by rw [r.length_support,len,←p.length_support]
    have total := card_add_card_compl r.support.toFinset
    have original := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup,rl] at total
    rw [List.toFinset_card_of_nodup hp.support_nodup] at original
    change p.support.length+E.card=Fintype.card V at original
    obtain ⟨l,hl,atZ⟩ := List.mem_iff_getElem.mp on
    let T : Fin r.support.length := ⟨l,hl⟩
    have z : r.support[T.val]=p.support[t.val] := atZ
    have mx' : ∀ {a b}, ∀ s : G.Walk a b, s.IsPath → r.support[T.val]∈s.support → s.length ≤ r.length := by
      intro _ _ s hs on
      rw [len]; exact mx s hs (z ▸ on)
    obtain ⟨_,_,_,rows⟩ := Graph189FiveTriangleLayout.data r hr T mx' (z ▸ low) cap k5 order
      (by omega)
    obtain ⟨h,hh,atW⟩ := List.mem_iff_getElem.mp hw
    have mark := (mem_contactPositions r a h).mpr ⟨hh,by simpa [←get_at r hh,atW] using wa⟩
    rw [rows a (by simpa using ha),←rows b (by simpa using hb)] at mark
    simpa [←get_at r hh,atW] using ((mem_contactPositions r b h).mp mark).2
  let lo := start t.val
  have numeric : lo+3≤13 ∧ (t.val < lo ∨ lo+3 ≤ t.val) ∧
      (lo=0 ∨ lo-1∈marks t.val ∧ lo-1+1=lo) ∧
      (lo+3=13 ∨ lo+3∈marks t.val) ∧ (0 < lo ∨ lo+3<13) ∧
      6≤(slots t.val).card ∧ (∀ i∈slots t.val, i<13 ∧ i∉marks t.val) ∧
      (∀ i∈marks t.val, 0 < i ∧ i+1<13) := by
    dsimp only [lo]
    rcases pos with h|h|h|h <;> rw [h] <;> decide
  obtain ⟨fits,safe,lb,ub,one,many,valid,interior⟩ := numeric
  have witness := interval_exchange_witnesses p hp t M (x:=x) (y:=y) q hq dis touch common
    (lo:=lo) (hi:=lo+3) (by omega) (by omega) ((show lo+3-lo=3 by omega).trans qlen.symm) safe (by
      rcases lb with zero|⟨mem,eq⟩
      · exact Or.inl zero
      · exact Or.inr ⟨⟨lo-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,eq⟩)
    (by rcases ub with fin|mem
        · exact Or.inl (by omega)
        · exact Or.inr ⟨⟨lo+3,by have := interior _ mem; omega⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩)
    (by omega)
  have contact {j : ℕ} (inM : j∈marks t.val) : G.Adj x (p.getVert j) :=
    ((mem_contactPositions p x j).mp ((links x hx).symm ▸ inM)).2.symm
  have charged (j : ℕ) (mem : j∈slots t.val) : G.dist x (p.getVert j)=2 := by
    obtain ⟨range,miss⟩ := valid _ mem
    have different : x≠p.getVert j := fun eq => (mem_compl.mp hx) (List.mem_toFinset.mpr (eq ▸ p.getVert_mem_support _))
    have no : ¬G.Adj x (p.getVert j) := fun e => miss ((links x hx) ▸
      (mem_contactPositions p x j).mpr ⟨by omega,e.symm⟩)
    suffices ∃ w, G.Adj x w ∧ G.Adj (p.getVert j) w by
      obtain ⟨w,wx,wj⟩ := this
      exact two_step_metric different no wx wj
    rcases mem_union.mp mem with gap|shifts
    · exact witness j gap
    rcases mem_union.mp shifts with prev|next
    · obtain ⟨i,inside,rfl⟩ := mem_image.mp prev
      have hi := interior i inside
      have lim := p.length_support
      have e := p.adj_getVert_succ (i:=i-1) (by omega)
      rw [show i-1+1=i by omega] at e
      exact ⟨p.getVert i,contact inside,e⟩
    · obtain ⟨i,inside,rfl⟩ := mem_image.mp next
      have hi := interior i inside
      have lim := p.length_support
      exact ⟨p.getVert i,contact inside,(p.adj_getVert_succ (i:=i) (by omega)).symm⟩
  let D := (slots t.val).image p.getVert
  have inj : Set.InjOn p.getVert (slots t.val : Set ℕ) := by
    intro i hi j hj eq
    have ilt := (valid _ hi).1
    have jlt := (valid _ hj).1
    have plen := p.length_support
    exact hp.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) eq
  have no : x∉D := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have H := charged _ hi
    simp [eq] at H
  have sub : insert x D⊆univ.filter (fun w => Even (G.dist x w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [charged _ hi]; decide⟩
  have bd := (card_le_card sub).trans (cap x)
  rw [card_insert_of_notMem no,show D.card=(slots t.val).card from card_image_of_injOn inj,k5] at bd
  omega
end Graph189FiveTriangleExchange
end
