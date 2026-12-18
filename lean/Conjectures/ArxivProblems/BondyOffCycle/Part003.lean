import Conjectures.ArxivProblems.BondyOffCycle.Part002

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/

section
namespace OMA.CycleIncidence
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V] {B : SimpleGraph V} [DecidableRel B.Adj]

structure Arms (B : SimpleGraph V) {m : ℕ} (root : Fin m → V) where
  tip : Fin m → V
  arm : ∀ i, B.Walk (root i) (tip i)
  paths : ∀ i, (arm i).IsPath
  separate : ∀ i j, i ≠ j → ∀ v, v ∈ (arm i).support → v ∉ (arm j).support

variable {m t : ℕ} {q : Fin m → V}

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem Arms.tip_injective (a : Arms B q) : Function.Injective a.tip := by
  intro i j h
  by_contra different
  exact a.separate i j different (a.tip i) (a.arm i).end_mem_support
    (h.symm ▸ (a.arm j).end_mem_support)

def Arms.reps (a : Arms B q) : Finset V := univ.image a.tip

omit [Fintype V] [DecidableRel B.Adj] in
theorem Arms.card_reps (a : Arms B q) : a.reps.card = m := by
  simp [Arms.reps,card_image_of_injective _ a.tip_injective]

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem Arms.all_roots_reserved (a : Arms B q) (i j : Fin m) (ne : i ≠ j) :
    q j ∉ (a.arm i).support :=
  a.separate j i ne.symm (q j) (a.arm j).start_mem_support

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem join_simple {s u v : V} {p : B.Walk s u} {d : B.Walk u v}
    (hp : p.IsPath) (hd : d.IsPath) (sep : p.support.Disjoint d.support.tail) :
    (p.append d).IsPath := by
  rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup, hd.support_nodup.tail, sep⟩

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in

theorem two_arc_offset {s z z' u : V} (prefixPath : B.Walk s z) (arm : B.Walk z' u)
    (arcs : Bool → B.Walk z z') (m j g : ℕ)
    (hp : prefixPath.IsPath) (ha : arm.IsPath) (hc : ∀ b, (arcs b).IsPath)
    (first : ∀ b, prefixPath.support.Disjoint (arcs b).support.tail)
    (last : ∀ b, (prefixPath.append (arcs b)).support.Disjoint arm.support.tail)
    (length₁ : (arcs true).length = j) (length₂ : (arcs false).length = m-j)
    (maximal : ∀ path : B.Walk s u, path.IsPath → path.length ≤ g) :
    j ≤ g ∧ m-j ≤ g := by
  have each (b : Bool) : (arcs b).length ≤ g := by
    have h := maximal _ (join_simple (join_simple hp (hc b) (first b)) ha (last b))
    simp only [SimpleGraph.Walk.length_append] at h
    omega
  exact ⟨length₁ ▸ each true,length₂ ▸ each false⟩

omit [Fintype V] in

theorem interval_loss (R A : Finset V) (size : R.card=m) (g : ℕ)
    (half : m ≤ 2*g) (short : g < m) (offset : V → ℕ)
    (one : Set.InjOn offset (↑R : Set V))
    (compatible : ∀ v ∈ R, v ∈ A → offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) :
    2*(m-g-1) ≤ (R \ A).card := by
  let H := (R ∩ A).image offset
  have sub : H ⊆ insert 0 (Icc (m-g) g) := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨hr,ha⟩ := mem_inter.mp hv
    rcases compatible v hr ha with he|he
    · simp [he]
    · exact mem_insert_of_mem (mem_Icc.mpr he)
  have sz : H.card = (R ∩ A).card :=
    card_image_of_injOn (fun _ hu _ hv eq => one (mem_inter.mp hu).1 (mem_inter.mp hv).1 eq)
  have h1 := card_le_card sub
  have h2 := card_insert_le 0 (Icc (m-g) g)
  rw [Nat.card_Icc] at h2
  have h3 := card_sdiff_add_card_inter R A
  omega

theorem shared_count (a : Arms B q) (A : Fin t → Finset V)
    (charge : V → ℕ) (δ allowed loss : ℕ) (w : Fin t → ℕ)
    (bill : ∑ v ∈ a.reps, B.degree v ≤ allowed)
    (outside : ∑ v ∈ a.reps, charge v ≤ loss)
    (degree : ∀ v ∈ a.reps,
      δ ≤ B.degree v + charge v + ∑ i : Fin t, (if v ∈ A i then 1 else 0))
    (arc : ∀ i : Fin t, w i = 0 ∨ ∃ g offset,
      m ≤ 2*g ∧ g < m ∧ w i ≤ 2*(m-g-1) ∧
      Set.InjOn offset (↑a.reps : Set V) ∧
      ∀ v ∈ a.reps, v ∈ A i → offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) :
    let P := ∑ i : Fin t, (a.reps \ A i).card
    (∑ i : Fin t, w i) ≤ P ∧ P + m*δ ≤ t*m + allowed + loss := by
  dsimp only
  constructor
  · apply sum_le_sum
    intro i _
    rcases arc i with hz | ⟨g,e,hh,hs,hw,hi,hc⟩
    · simp [hz]
    · exact hw.trans (interval_loss a.reps (A i) a.card_reps g hh hs e hi hc)
  · have hd := sum_le_sum degree
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,a.card_reps,Nat.cast_id] at hd
    have both : (∑ i : Fin t, (a.reps \ A i).card) +
        (∑ v ∈ a.reps, ∑ i : Fin t, (if v ∈ A i then 1 else 0 : ℕ)) = t*m := by
      rw [Finset.sum_comm (s := a.reps), ← sum_add_distrib]
      have row (i : Fin t) : (a.reps \ A i).card +
          (∑ v ∈ a.reps, (if v ∈ A i then 1 else 0 : ℕ)) = m := by
        rw [Finset.sum_boole,Finset.filter_mem_eq_inter]
        simp only [Nat.cast_id,card_sdiff_add_card_inter,a.card_reps]
      simp_rw [row]
      simp
    omega

theorem start_not_in_tail {x y : V} {p : B.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support] at h
  exact (List.nodup_cons.mp h).1

theorem first_entry (a : Arms B q) (connected : B.Preconnected) (hm : 0 < m) (w : V) :
    ∃ (i : Fin m) (p : B.Walk w (q i)), p.IsPath ∧
      ∀ j : Fin m, j ≠ i → ∀ z ∈ p.support, z ∉ (a.arm j).support := by
  classical
  let hit (y : V) := ∃ i, y ∈ (a.arm i).support
  let existsPath (n : ℕ) := ∃ (y : V) (p : B.Walk w y), hit y ∧ p.IsPath ∧ p.length=n
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨p₀⟩ := connected w (q i₀)
  obtain ⟨s, hs⟩ := p₀.toPath
  have existsLen : ∃ n, existsPath n :=
    ⟨s.length, q i₀, s, ⟨i₀, (a.arm i₀).start_mem_support⟩, hs, rfl⟩
  obtain ⟨y, p, ⟨i, hy⟩, hp, len⟩ := Nat.find_spec existsLen
  have first (z : V) (hz : z ∈ p.support) (hh : hit z) : z = y := by
    by_contra ne
    have less := p.length_takeUntil_lt_length hz ne
    have previous : existsPath (p.takeUntil z hz).length :=
      ⟨z, p.takeUntil z hz, hh, hp.takeUntil hz, rfl⟩
    exact (Nat.not_lt_of_ge (Nat.find_min' existsLen previous)) (len ▸ less)
  let back := ((a.arm i).takeUntil y hy).reverse
  have backPath : back.IsPath := ((a.paths i).takeUntil hy).reverse
  have backSub {z : V} (hz : z ∈ back.support) : z ∈ (a.arm i).support :=
    (a.arm i).support_takeUntil_subset_support hy (by simpa [back] using hz)
  have join : p.support.Disjoint back.support.tail := by
    intro z hz hz'
    have eq := first z hz ⟨i, backSub (List.mem_of_mem_tail hz')⟩
    exact start_not_in_tail backPath (eq ▸ hz')
  refine ⟨i, p.append back, join_simple hp backPath join, ?_⟩
  intro j ne z hz hzj
  rcases (p.mem_support_append_iff back).mp hz with h | h
  · have e := first z h ⟨j, hzj⟩
    exact a.separate i j ne.symm y hy (e ▸ hzj)
  · exact a.separate i j ne.symm z (backSub h) hzj

theorem route_on_arc (a : Arms B q) {i j : Fin m} (ne : j ≠ i)
    {w : V} (p : B.Walk w (q i)) (hp : p.IsPath)
    (clear : ∀ j : Fin m, j ≠ i → ∀ z ∈ p.support, z ∉ (a.arm j).support)
    (arc : B.Walk (q i) (q j)) (simple : arc.IsPath)
    (roots : ∀ z ∈ arc.support, ∃ l, q l = z) :
    ∃ path : B.Walk w (a.tip j), path.IsPath ∧ arc.length ≤ path.length := by
  have join : p.support.Disjoint arc.support.tail := by
    intro z hz hz'
    obtain ⟨l, rfl⟩ := roots z (List.mem_of_mem_tail hz')
    by_cases e : l = i
    · subst l; exact start_not_in_tail simple hz'
    · exact clear l e _ hz (a.arm l).start_mem_support
  have join' : (p.append arc).support.Disjoint (a.arm j).support.tail := by
    intro z hz hz'
    rcases (p.mem_support_append_iff arc).mp hz with h | h
    · exact clear j ne _ h (List.mem_of_mem_tail hz')
    obtain ⟨l, rfl⟩ := roots z h
    by_cases e : l = j
    · subst l; exact start_not_in_tail (a.paths j) hz'
    · exact a.separate l j e _ (a.arm l).start_mem_support (List.mem_of_mem_tail hz')
  refine ⟨(p.append arc).append (a.arm j), join_simple (join_simple hp simple join) (a.paths j) join', ?_⟩
  simp only [Walk.length_append]
  omega

theorem cyclic_offsets (root : Fin m ↪ V) (a : Arms B root)
    {b : V} (C : B.Walk b b) (hC : C.IsCycle) (hc : C.length = m)
    (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i = v)
    (connected : B.Preconnected) (w : V) (A : Finset V) (g : ℕ)
    (maximal : ∀ v ∈ A, ∀ p : B.Walk w v, p.IsPath → p.length ≤ g) :
    ∃ offset : V → ℕ, Set.InjOn offset (↑a.reps : Set V) ∧
      ∀ v ∈ a.reps, v ∈ A → offset v = 0 ∨ (m-g ≤ offset v ∧ offset v ≤ g) := by
  classical
  have hm : 0 < m := by have := hC.three_le_length; omega
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, p, hp, clear⟩ := first_entry a connected hm w
  have on (j : Fin m) := (covers (root j)).mpr ⟨j,rfl⟩
  let D := C.rotate (root i) (on i)
  have hd : D.IsCycle := hC.rotate (on i)
  have inD (z : V) : z ∈ D.support ↔ ∃ i, root i=z :=
    (C.mem_support_rotate_iff (root i) (on i)).trans (covers z)
  have mem (j : Fin m) := (inD (root j)).mpr ⟨j,rfl⟩
  let index (j : Fin m) := (D.takeUntil (root j) (mem j)).length
  have atIndex (j : Fin m) : D.getVert (index j) = root j := Walk.getVert_length_takeUntil (mem j)
  have recover : ∀ j, Function.invFun a.tip (a.tip j) = j :=
    Function.leftInverse_invFun a.tip_injective
  let offset (z : V) := index (Function.invFun a.tip z)
  have pos (j : Fin m) : offset (a.tip j) = index j := by simp only [offset, recover]
  refine ⟨offset, ?_, ?_⟩
  · intro u hu v hv eq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨l, _, rfl⟩ := mem_image.mp hv
    rw [pos, pos] at eq
    exact congrArg a.tip (root.injective ((atIndex j).symm.trans (eq ▸ atIndex l)))
  · intro z hz hzA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    rw [pos]
    by_cases e : j=i
    · left; subst j; simp [index, Walk.takeUntil_first]
    right
    have ne : root i ≠ root j := fun h => e (root.injective h).symm
    let front := D.takeUntil (root j) (mem j)
    let rest := D.dropUntil (root j) (mem j)
    have eq : front.append rest = D := D.take_spec (mem j)
    have rear : rest.IsPath := Walk.IsCycle.isPath_of_append_right (Walk.not_nil_of_ne ne)
      (eq.symm ▸ hd)
    have extend (arc : B.Walk (root i) (root j)) (sa : arc.IsPath)
        (sub : ∀ z ∈ arc.support, z ∈ D.support) : arc.length ≤ g := by
      obtain ⟨s, hs, len⟩ := route_on_arc a e p hp clear arc sa (fun z h => (inD z).mp (sub z h))
      exact len.trans (maximal _ hzA s hs)
    have f := extend front (hd.isPath_takeUntil (mem j)) (D.support_takeUntil_subset_support (mem j))
    have r := extend rest.reverse rear.reverse (fun z hz => D.support_dropUntil_subset_support
      (mem j) (by simpa using hz))
    have len := congrArg Walk.length eq
    have total : D.length=m := (Walk.length_rotate ..).trans hc
    rw [Walk.length_append, total] at len
    rw [Walk.length_reverse] at r
    change index j ≤ g at f
    change index j + rest.length = m at len
    omega

theorem two_tips (root : Fin m ↪ V) (hm : 2 ≤ m) (conn : B.IsKConnected 2)
    {w x : V} (ne : w ≠ x) :
    ∃ a : Arms B root, w ∈ a.reps ∧ x ∈ a.reps := by
  classical
  let eligible (v : V) (j : Fin m) := 2 ≤ j.val ∨ v = w ∨ v = x
  have cut : OMA.CycleLinkage.CutPaths B (univ.map root) eligible := by
    intro S j size
    have diff : ¬ univ.map root ⊆ S := by
      intro sub
      have le := card_le_card sub
      simp at le
      have := j.isLt
      omega
    obtain ⟨z, hz, hs⟩ := Finset.not_subset.mp diff
    by_cases enough : 2 ≤ j.val
    · exact ⟨z,z,.nil,hz,Or.inl enough,by simpa using hs⟩
    have hS : S.card < 2 := by omega
    have smallconn := conn.2 S hS
    have existsEnd : ∃ y, y ∉ S ∧ (y=w ∨ y=x) := by
      by_cases hw : w ∈ S
      · refine ⟨x, ?_, Or.inr rfl⟩
        intro hx
        have le := card_le_card (show ({w,x}:Finset V) ⊆ S by
          intro v hv
          rcases mem_insert.mp hv with rfl | h
          · exact hw
          · exact (mem_singleton.mp h).symm ▸ hx)
        rw [card_pair ne] at le
        omega
      · exact ⟨w,hw,Or.inl rfl⟩
    obtain ⟨y, hy, he⟩ := existsEnd
    obtain ⟨p⟩ := smallconn.preconnected ⟨z,hs⟩ ⟨y,hy⟩
    refine ⟨_,_,p.map (Embedding.induce (G := B) ((S : Set V)ᶜ)).toHom,hz,Or.inr he,?_⟩
    intro t ht
    have inMap : t ∈ p.support.map (Embedding.induce (G := B) ((S : Set V)ᶜ)).toHom := by
      simpa only [← Walk.support_map] using ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp inMap
    exact u.2
  obtain ⟨σ,tip,p,path,sep,bounds⟩ := OMA.CycleLinkage.simultaneousPaths root eligible cut
  let a : Arms B root := ⟨tip,p,path,sep⟩
  let zero : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  have hit (i : Fin m) (hi : i.val < 2) : tip (σ.symm i) = w ∨ tip (σ.symm i) = x := by
    have h := bounds (σ.symm i)
    change 2 ≤ (σ (σ.symm i)).val ∨ _ at h
    rw [σ.apply_symm_apply] at h
    exact h.resolve_left (by omega)
  have mem (i : Fin m) : tip i ∈ a.reps := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have distinct : tip (σ.symm zero) ≠ tip (σ.symm one) := by
    intro eq
    have same := σ.symm.injective (a.tip_injective eq)
    have impossible := congrArg Fin.val same
    exact Nat.zero_ne_one impossible
  refine ⟨a, ?_⟩
  rcases hit zero (by change 0 < 2; decide) with hz | hz <;> rcases hit one (by change 1 < 2; decide) with ho | ho
  · exact (distinct (hz.trans ho.symm)).elim
  · exact ⟨hz ▸ mem _, ho ▸ mem _⟩
  · exact ⟨ho ▸ mem _, hz ▸ mem _⟩
  · exact (distinct (hz.trans ho.symm)).elim

theorem half_cycle (root : Fin m ↪ V) {b : V} (C : B.Walk b b) (cycle : C.IsCycle)
    (size : C.length=m) (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i=v)
    (conn : B.IsKConnected 2) {w x : V} (ne : w ≠ x) (g : ℕ)
    (bound : ∀ p : B.Walk w x, p.IsPath → p.length ≤ g) : m ≤ 2*g := by
  classical
  obtain ⟨a, hw, hx⟩ := two_tips root (by have := cycle.three_le_length; omega) conn ne
  have pre : B.Preconnected := by
    intro v z
    have c := conn.2 ∅ (by simp)
    obtain ⟨p⟩ := c.preconnected ⟨v,by simp⟩ ⟨z,by simp⟩
    exact ⟨p.map (Embedding.induce _).toHom⟩
  obtain ⟨offset, inj, compat⟩ := cyclic_offsets root a C cycle size covers pre w {w,x} g (by
    intro v hv p hp
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hnil := Walk.isPath_iff_nil.mp hp
      cases hnil
      simp
    · exact bound p hp)
  have left := compat w hw (by simp)
  have right := compat x hx (by simp)
  have different : offset w ≠ offset x := fun h => ne (inj hw hx h)
  omega

theorem missing_for_labels (root : Fin m ↪ V) (a : Arms B root)
    {b : V} (C : B.Walk b b) (hC : C.IsCycle) (size : C.length=m)
    (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i=v)
    (conn : B.IsKConnected 2) (A U : Finset V) (g : ℕ) (short : g < m)
    (distinct : ∃ w ∈ U, ∃ x ∈ A, w ≠ x)
    (bound : ∀ w ∈ U, ∀ x ∈ A, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g) :
    2*(m-g-1) ≤ (a.reps \ A).card := by
  obtain ⟨w,hw,x,hx,ne⟩ := distinct
  have half := half_cycle root C hC size covers conn ne g (bound w hw x hx)
  have pre : B.Preconnected := by
    intro y z
    have c := conn.2 ∅ (by simp)
    obtain ⟨p⟩ := c.preconnected ⟨y,by simp⟩ ⟨z,by simp⟩
    exact ⟨p.map (Embedding.induce _).toHom⟩
  obtain ⟨offset, inj, compat⟩ := cyclic_offsets root a C hC size covers pre w A g (bound w hw)
  exact interval_loss _ _ a.card_reps g half short offset inj compat

theorem shared_incidence_of_endpoint_bound (B : SimpleGraph V) [DecidableRel B.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : B.circumference = m)
    (connected : B.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], B ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ m) → OMA.CycleLinkage.EndpointBound X m) :
    ∃ a : Arms B root, (∑ v ∈ a.reps, B.degree v) + m/2 ≤ m*m ∧
      ∀ {t : ℕ} (A : Fin t → Finset V) (charge : V → ℕ) (δ loss : ℕ) (w : Fin t → ℕ),
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        (∀ i : Fin t, w i = 0 ∨ ∃ g offset,
          m ≤ 2*g ∧ g < m ∧ w i ≤ 2*(m-g-1) ∧
          Set.InjOn offset (↑a.reps : Set V) ∧ ∀ v ∈ a.reps, v ∈ A i →
            offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) →
        let P := ∑ i : Fin t, (a.reps \ A i).card
        (∑ i : Fin t, w i) ≤ P ∧ P + m*δ + m/2 ≤ t*m + m*m + loss := by
  obtain ⟨tip, p, path, separate, total⟩ :=
    OMA.CycleLinkage.arms_of_endpoint_bound B root hm longest connected endpoint
  let a : Arms B root := ⟨tip, p, path, separate⟩
  have bill : (∑ v ∈ a.reps, B.degree v) + m/2 ≤ m*m := by
    rw [Arms.reps, Finset.sum_image (fun _ _ _ _ h => a.tip_injective h)]
    exact total
  refine ⟨a, bill, ?_⟩
  intro t A charge δ loss w outside degree arcs
  obtain ⟨lo, hi⟩ := shared_count a A charge δ (∑ v ∈ a.reps, B.degree v) loss w
    le_rfl outside degree arcs
  exact ⟨lo, by omega⟩

def cycleRoots {c : V} (Q : B.Walk c c) (cycle : Q.IsCycle) : Fin Q.length ↪ V :=
  ⟨fun j => Q.getVert j.val, fun i j h => Fin.ext (cycle.getVert_injOn'
    (by have := i.isLt; simp; omega) (by have := j.isLt; simp; omega) h)⟩

theorem cycleRoots_cover {c : V} (Q : B.Walk c c) (cycle : Q.IsCycle) (z : V) :
    z ∈ Q.support ↔ ∃ j, cycleRoots Q cycle j=z := by
  constructor
  · intro h
    obtain ⟨n, eq, le⟩ := Walk.mem_support_iff_exists_getVert.mp h
    rcases lt_or_eq_of_le le with lt | rfl
    · exact ⟨⟨n, lt⟩, eq⟩
    · refine ⟨⟨0, by have := cycle.three_le_length; omega⟩, ?_⟩
      change Q.getVert 0 = z
      simpa only [Walk.getVert_zero, Walk.getVert_length] using eq
  · rintro ⟨j,rfl⟩
    exact Q.getVert_mem_support _

theorem detour_incidence (B : SimpleGraph V) [DecidableRel B.Adj] {c : V} (Q : B.Walk c c)
    (cycle : Q.IsCycle) (hm : 4 ≤ Q.length) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], B ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ Q.length) →
      OMA.CycleLinkage.EndpointBound X Q.length) :
    ∃ a : Arms B (cycleRoots Q cycle), (∑ v ∈ a.reps, B.degree v) + Q.length/2 ≤ Q.length^2 ∧
      ∀ {t : ℕ} (A U : Fin t → Finset V) (g : Fin t → ℕ) (charge : V → ℕ) (δ loss : ℕ),
        (∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x) →
        (∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i) →
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        let missing := ∑ i, (a.reps \ A i).card
        (∑ i, 2*(Q.length - g i - 1)) ≤ missing ∧
        missing + Q.length*δ + Q.length/2 ≤ t*Q.length + Q.length^2 + loss := by
  let root := cycleRoots Q cycle
  have cover := cycleRoots_cover Q cycle
  obtain ⟨a,bill,compare⟩ :=
    shared_incidence_of_endpoint_bound B root hm longest conn endpoint
  refine ⟨a, by simpa [pow_two] using bill, ?_⟩
  intro t A U g charge δ loss distinct bounds exterior degree
  have low := Finset.sum_le_sum (s := univ) (f := fun i => 2*(Q.length-g i-1))
    (g := fun i => (a.reps \ A i).card) (fun i _ => by
      by_cases short : g i < Q.length
      · exact missing_for_labels root a Q cycle rfl cover conn (A i) (U i) (g i) short
          (distinct i) (bounds i)
      · have : Q.length-g i-1=0 := by omega
        simp [this])
  have upper := (compare A charge δ loss (fun _ => 0) exterior degree (fun _ => .inl rfl)).2
  exact ⟨low, by simpa [pow_two] using upper⟩

end OMA.CycleIncidence

end
