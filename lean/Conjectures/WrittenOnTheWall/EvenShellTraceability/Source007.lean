import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source006

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189TwoExteriorLinks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
structure Arm (p : G.Walk x y) (W : Finset V) where
  mark : Fin p.support.length
  root : V
  inside : root∈W
  port : V
  contact : G.Adj port p.support[mark.val]
  route : G.Walk root port
  simple : route.IsPath
  off : ∀ v∈route.support, v∉p.support
  away : ∀ v∈route.support.tail, v∉W
theorem arm_of_list (p : G.Walk x y) {W : Finset V}
    (apart : ∀ v∈W, v∉p.support) {l : List V}
    (h : OMA.BondyK.ABP G W p.support.toFinset l ∧
      (∀ v∈l.tail, v∉W) ∧ (∀ v∈l.dropLast,v∉p.support.toFinset)) :
    ∃ a : Arm p W, (∀ v∈a.route.support, v∈l) ∧ p.support[a.mark.val]∈l := by
  obtain ⟨⟨nd,ch,⟨r,hr,first⟩,⟨b,hb,last⟩⟩,tail,lastOff⟩ := h
  have ne : l≠[] := by intro e; simp [e] at first
  have split : l=l.dropLast++[b] := by
    rw [List.getLast?_eq_getLast_of_ne_nil ne,Option.some.injEq] at last
    rw [←last,List.dropLast_append_getLast]
  let M := l.dropLast
  have mne : M≠[] := by
    intro eq
    change l.dropLast=[] at eq
    rw [split,eq] at first
    simp only [List.nil_append,List.head?_cons,Option.some.injEq] at first
    exact apart r hr (first ▸ List.mem_toFinset.mp hb)
  have hd : M.head mne=r := by
    have e : l=M++[b] := split
    rw [e,List.head?_append,List.head?_eq_some_head mne] at first
    simpa using first
  have dc := nd
  have cc := ch
  change l=M++[b] at split
  rw [split] at dc cc
  have subch := (List.isChain_append.mp cc).1
  let q := Walk.ofSupport M mne subch
  have supp : q.support=M := Walk.support_ofSupport mne subch
  let j : Fin p.support.length := ⟨p.support.idxOf b,List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hb)⟩
  have mark : p.support[j.val]=b := List.getElem_idxOf j.isLt
  have touch : G.Adj (M.getLast mne) p.support[j.val] := by
    rw [mark]
    exact (List.isChain_append.mp cc).2.2 _ (List.getLast?_eq_getLast_of_ne_nil mne) _ rfl
  let a : Arm p W := {
    mark := j
    root := M.head mne
    inside := hd ▸ hr
    port := M.getLast mne
    contact := touch
    route := q
    simple := Walk.IsPath.mk' (by rw [supp]; exact dc.of_append_left)
    off := by
      intro v hv hit
      rw [supp] at hv
      exact lastOff v hv (List.mem_toFinset.mpr hit)
    away := by
      intro v hv
      rw [supp] at hv
      apply tail
      rw [split,List.tail_append_of_ne_nil mne]
      exact List.mem_append_left _ hv }
  refine ⟨a,?_,?_⟩
  · intro v hv
    change v∈q.support at hv
    rw [supp] at hv
    rw [split]
    exact List.mem_append_left _ hv
  · change p.support[j.val]∈l
    rw [mark]
    exact List.mem_of_getLast? last
omit [DecidableEq V] in
theorem Arm.start {p : G.Walk x y} {W : Finset V} (a : Arm p W)
    (outside : ∀ v∈W, v∉p.support) {b : V} (q : G.Walk a.root b) (hq : q.IsPath)
    (uses : ∀ v∈q.support, v∈W) :
    (a.route.reverse.append q).IsPath ∧
      ∀ v∈(a.route.reverse.append q).support, v∉p.support := by
  constructor
  · apply Walk.IsPath.mk'
    rw [Walk.support_append_eq_support_dropLast_append,Walk.support_reverse,List.dropLast_reverse]
    apply List.Nodup.append (by simpa using a.simple.support_nodup.tail) hq.support_nodup
    intro u hu hv
    exact a.away u (List.mem_reverse.mp hu) (uses u hv)
  · intro v hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with ha|hb
    · exact a.off v (by simpa using ha)
    · exact outside v (uses v hb)
omit [DecidableEq V] in
theorem ordered_positions {p : G.Walk x y} (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {W : Finset V} (outside : ∀ v∈W, v∉p.support)
    (a b : Arm p W) (before : a.mark < b.mark)
    (distinct : ∀ v∈a.route.support, v∉b.route.support) {m t : ℕ}
    (start : ∀ r∈W, ∃ u, ∃ q : G.Walk r u, q.IsPath ∧ m ≤ q.support.length ∧ ∀ v∈q.support,v∈W)
    (join : ∀ r∈W, ∀ s∈W, r≠s → ∃ q : G.Walk r s, q.IsPath ∧ t ≤ q.support.length ∧ ∀ v∈q.support,v∈W) :
    m ≤ a.mark.val ∧ a.mark.val+1+t ≤ b.mark.val ∧ b.mark.val+1+m ≤ p.support.length := by
  obtain ⟨_,q1,h1,len1,W1⟩ := start a.root a.inside
  obtain ⟨h1',off1⟩ := a.start outside q1 h1 W1
  obtain ⟨_,q2,h2,len2,W2⟩ := start b.root b.inside
  obtain ⟨h2',off2⟩ := b.start outside q2 h2 W2
  have localDis {i j} (q : G.Walk i j) (h : ∀ v∈q.support,v∉p.support) :
      List.Disjoint q.support p.support := List.disjoint_left.mpr h
  have l := prefix_of_detour p hp longest a.mark (a.route.reverse.append q1).reverse h1'.reverse
    (by
      apply List.disjoint_left.mpr
      intro v hv
      rw [Walk.support_reverse,List.mem_reverse] at hv
      exact off1 v hv) a.contact
  have r := suffix_of_detour p hp longest b.mark _ h2' (localDis _ off2) b.contact.symm
  have diff : a.root≠b.root := by
    intro eq
    apply distinct _ a.route.start_mem_support
    rw [eq]
    exact b.route.start_mem_support
  obtain ⟨q,hq,len,mem⟩ := join a.root a.inside b.root b.inside diff
  obtain ⟨path,dis⟩ := a.start outside q hq mem
  let T := (a.route.reverse.append q).append b.route
  have pathT : T.IsPath := by
    apply Walk.IsPath.mk'
    rw [show T=(a.route.reverse.append q).append b.route from rfl,Walk.support_append]
    apply List.Nodup.append path.support_nodup b.simple.support_nodup.tail
    intro u hu hv
    rcases (Walk.mem_support_append_iff _ _).mp hu with ha|hh
    · exact distinct u (by simpa using ha) (List.mem_of_mem_tail hv)
    · exact b.away u hv (mem u hh)
  have disT : List.Disjoint T.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact dis v h
    · exact b.off v h
  have inner := interval_of_detour p hp longest a.mark b.mark before T pathT disT a.contact.symm b.contact
  have plen := p.length_support
  simp only [T,Walk.length_support,Walk.length_append,Walk.length_reverse] at l r inner len1 len2 len
  exact ⟨by omega,by omega,by omega⟩
theorem arms [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath) (W : Finset V) (outside : ∀ v∈W,v∉p.support)
    (count : ℕ) (conn : count ≤ G.vertexConnectivity) (wide : count ≤ W.card) (longP : count ≤ p.support.length) :
    ∃ A : Fin count→Arm p W, Function.Injective (fun i => (A i).mark) ∧
      ∀ i j, i≠j → ∀ v∈(A i).route.support,v∉(A j).route.support := by
  classical
  let P := p.support.toFinset
  have szP : count ≤ P.card := by
    rw [show P=p.support.toFinset from rfl,List.toFinset_card_of_nodup hp.support_nodup]
    exact longP
  obtain ⟨L,hL,separate⟩ := OMA.BondyK.menger_trim (G:=G) W P count (by
    intro S separates
    by_contra! small
    have leftover (T : Finset V) (big : count ≤ T.card) : ∃ v∈T,v∉S := by
      by_contra! inc
      have := card_le_card (show T⊆S from inc)
      omega
    obtain ⟨r,hr,rS⟩ := leftover W wide
    obtain ⟨b,hb,bS⟩ := leftover P szP
    obtain ⟨q,hq⟩ := (Graph189CutSides.connected_after_smaller_deletion (G:=G) S (small.trans_le conn)).exists_isPath
      (⟨r,rS⟩ : {v : V | v∉S}) ⟨b,bS⟩
    obtain ⟨v,hv,vs⟩ := separates (q.support.map Subtype.val) ⟨hq.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr q.isChain_adj_support,
      ⟨r,hr,by rw [←q.cons_tail_support,List.map_cons,List.head?_cons]⟩,
      ⟨b,hb,by rw [List.getLast?_map,List.getLast?_eq_getLast_of_ne_nil q.support_ne_nil,q.getLast_support]; rfl⟩⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    exact v.property vs)
  choose A included ends using fun i => arm_of_list p outside (hL i)
  refine ⟨A,?_,fun i j ne v hi hj => separate i j ne v (included i v hi) (included j v hj)⟩
  intro i j eq
  by_contra ne
  apply separate i j ne _ (ends i)
  change (A i).mark=(A j).mark at eq
  simpa only [eq] using ends j
theorem path_of_routes [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (W : Finset V) (outside : ∀ v∈W,v∉p.support)
    (wide : 2 ≤ W.card) (longP : 2 ≤ p.support.length) {m t : ℕ}
    (start : ∀ r∈W, ∃ u, ∃ q : G.Walk r u, q.IsPath ∧ m ≤ q.support.length ∧ ∀ v∈q.support,v∈W)
    (join : ∀ r∈W, ∀ s∈W, r≠s → ∃ q : G.Walk r s, q.IsPath ∧ t ≤ q.support.length ∧ ∀ v∈q.support,v∈W) :
    2*m+t+2 ≤ p.support.length := by
  classical
  obtain ⟨A,inj,separate⟩ := arms p hp W outside 2 conn wide longP
  let a := A 0
  let b := A 1
  have dis := separate 0 1 (by decide)
  have diff : a.mark≠b.mark := fun eq => (show (0:Fin 2)≠1 by decide) (inj eq)
  rcases lt_or_gt_of_ne diff with ab|ba
  · obtain ⟨l,mid,r⟩ := ordered_positions hp longest outside a b ab dis start join
    omega
  · obtain ⟨l,mid,r⟩ := ordered_positions hp longest outside b a ba (fun v hb ha => dis v ha hb) start join
    omega
theorem cycle_routes {r : V} (C : G.Walk r r) (hc : C.IsCycle) :
    let W := C.support.toFinset
    C.length ≤ W.card ∧
    (∀ a∈W, ∃ u, ∃ q : G.Walk a u, q.IsPath ∧ C.length ≤ q.support.length ∧ ∀ v∈q.support,v∈W) ∧
    (∀ a∈W, ∀ b∈W, a≠b → ∃ q : G.Walk a b, q.IsPath ∧ (C.length+1)/2+1 ≤ q.support.length ∧ ∀ v∈q.support,v∈W) := by
  classical
  let W := C.support.toFinset
  have width : C.length ≤ W.card := by
    have sub : C.support.tail.toFinset⊆W := by
      intro v hv
      exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hv))
    have h := card_le_card sub
    rw [List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,C.length_support] at h
    omega
  have contains (a : V) (ha : a∈W) (v : V) (hv : v∈(C.rotate a (List.mem_toFinset.mp ha)).support) :
      v∈W := List.mem_toFinset.mpr ((C.mem_support_rotate_iff a _).mp hv)
  have start (a : V) (ha : a∈W) :
      ∃ u, ∃ q : G.Walk a u, q.IsPath ∧ C.length ≤ q.support.length ∧ ∀ v∈q.support, v∈W := by
    let R := C.rotate a (List.mem_toFinset.mp ha)
    have rc : R.IsCycle := hc.rotate _
    have l : R.length=C.length := C.length_rotate _ _
    have h := R.length_dropLast_add_one rc.not_nil
    refine ⟨_,R.dropLast,rc.isPath_dropLast,by rw [Walk.length_support]; omega,?_⟩
    intro v hv
    apply contains a ha
    rw [Walk.support_dropLast rc.not_nil] at hv
    exact List.dropLast_subset _ hv
  have pair (a : V) (ha : a∈W) (b : V) (hb : b∈W) (diff : a≠b) :
      ∃ q : G.Walk a b, q.IsPath ∧ (C.length+1)/2+1 ≤ q.support.length ∧ ∀ v∈q.support,v∈W := by
    let R := C.rotate a (List.mem_toFinset.mp ha)
    have rc : R.IsCycle := hc.rotate _
    have on : b∈R.support := (C.mem_support_rotate_iff a _).mpr (List.mem_toFinset.mp hb)
    let L := R.takeUntil b on
    let T := R.dropUntil b on
    have split : L.append T=R := R.take_spec on
    have cycle : (L.append T).IsCycle := split ▸ rc
    have lp : L.IsPath := rc.isPath_takeUntil on
    have tp : T.IsPath := cycle.isPath_of_append_right (L.not_nil_of_ne diff)
    have lengths : L.length+T.length=C.length := by
      rw [←Walk.length_append,split]
      exact C.length_rotate _ _
    by_cases large : (C.length+1)/2 ≤ L.length
    · exact ⟨L,lp,by rw [L.length_support]; omega,fun v hv =>
        contains a ha v (R.support_takeUntil_subset_support on hv)⟩
    · exact ⟨T.reverse,tp.reverse,by rw [Walk.length_support,Walk.length_reverse]; omega,fun v hv =>
        contains a ha v (R.support_dropUntil_subset_support on (by simpa using hv))⟩
  exact ⟨width,start,pair⟩
theorem path_of_cycle [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) {r : V} (C : G.Walk r r) (hc : C.IsCycle)
    (outside : ∀ v∈C.support,v∉p.support) :
    2*C.length+(C.length+1)/2+3 ≤ p.support.length := by
  classical
  let W := C.support.toFinset
  obtain ⟨width,start,pair⟩ := cycle_routes C hc
  change C.length ≤ W.card at width
  obtain ⟨_,q,hq,ql,_⟩ := start r (List.mem_toFinset.mpr C.start_mem_support)
  have mx := longest q hq
  have hq' := q.length_support
  have hp' := p.length_support
  have three := hc.three_le_length
  have ord := path_of_routes p hp longest conn W (fun v hv => outside v (List.mem_toFinset.mp hv))
    (by omega) (by omega) start pair
  omega
theorem order_of_cycle [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) {r : V} (C : G.Walk r r) (hc : C.IsCycle)
    (outside : ∀ v∈C.support,v∉p.support) :
    3*C.length+(C.length+1)/2+3 ≤ Fintype.card V := by
  classical
  have n := card_outside_add_path p hp C.support.toFinset (fun v hv => outside v (List.mem_toFinset.mp hv))
  have width := (cycle_routes C hc).1
  have l := path_of_cycle p hp longest conn C hc outside
  omega
end Graph189TwoExteriorLinks
end

section
namespace Graph189ThirdLayer
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩
omit [Fintype V] in
theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩
omit [Fintype V] in
theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega
theorem third_layer_product (G : SimpleGraph V) (z : V) (k : ℕ)
    (cap : ∀ a ∈ layer G z 1, (layer G a 2).card ≤ k) :
    ∃ t ≤ (layer G z 1).card, t ≤ k+1 ∧
      (layer G z 3).card ≤ t * (k+1-t) := by
  classical
  have coverB : ∀ b ∈ layer G z 2, ∃ a ∈ layer G z 1, G.Adj a b := by
    intro b hb
    obtain ⟨a,ha,hab⟩ := predecessor (d := 1) (in_layer.mp hb)
    exact ⟨a,in_layer.mpr ha,hab⟩
  obtain ⟨T,hTA,hTc,hTp⟩ := minimal_cover (layer G z 1) (layer G z 2) G.Adj coverB
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := in_layer.mp (hTA h)
  let W (a : V) := (layer G z 3).filter (fun c => G.dist a c = 2)
  have cov : layer G z 3 ⊆ T.biUnion W := by
    intro c hc
    have hc' := in_layer.mp hc
    obtain ⟨b,hb,hbc⟩ := predecessor (d := 2) hc'
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have hd := hA a ha
    have hne : a ≠ c := by rintro rfl; omega
    have hn : ¬G.Adj a c := by intro he; have := he.diff_dist_adj (u := z); omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hc,dist_two hne hn hab hbc⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := in_layer.mp (mem_filter.mp hx).1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ layer G a 2 := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact in_layer.mpr (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        apply in_layer.mpr
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (cap a (hTA ha))
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  refine ⟨T.card,card_le_card hTA,hsize,?_⟩
  calc (layer G z 3).card ≤ (T.biUnion W).card := card_le_card cov
       _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
       _ = T.card*(k+1-T.card) := by simp
theorem third_layer_quadratic (G : SimpleGraph V) (z : V) (k : ℕ)
    (cap : ∀ a ∈ layer G z 1, (layer G a 2).card ≤ k) :
    (layer G z 3).card ≤ (k+1)^2/4 := by
  obtain ⟨t,_,ht,hc⟩ := third_layer_product G z k cap
  apply hc.trans
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have h := four_mul_le_sq_add t (k+1-t)
  have hs : t+(k+1-t)=k+1 := by omega
  simpa [hs,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
theorem order_quadratic (G : SimpleGraph V) (connected : G.Connected) (z : V) (k : ℕ)
    (diam : ∀ v, G.dist z v ≤ 5)
    (rootCap : (layer G z 2).card+(layer G z 4).card ≤ k)
    (anchorCap : ∀ a ∈ layer G z 1, (layer G a 2).card+(layer G z 5).card ≤ k) :
    Fintype.card V ≤ 1+(layer G z 1).card+k+(k+1)^2/4 := by
  classical
  let A := layer G z 1
  let B := layer G z 2
  let C := layer G z 3
  let D := layer G z 4
  let F := layer G z 5
  have charged : C.card+F.card ≤ (k+1)^2/4 := by
    by_cases hf : F.card=0
    · rw [hf,Nat.add_zero]
      apply third_layer_quadratic
      intro a ha
      have h := anchorCap a ha
      change (layer G a 2).card+F.card ≤ k at h
      omega
    · obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hf)
      obtain ⟨d,hd,_⟩ := predecessor (d := 4) (in_layer.mp hy)
      obtain ⟨c,hc,_⟩ := predecessor (d := 3) hd
      obtain ⟨b,hb,_⟩ := predecessor (d := 2) hc
      obtain ⟨a,ha,_⟩ := predecessor (d := 1) hb
      have hac := anchorCap a (in_layer.mpr ha)
      change (layer G a 2).card+F.card ≤ k at hac
      have hk : F.card ≤ k := by omega
      obtain ⟨t,_,ht,hsize⟩ := third_layer_product G z (k-F.card) (by
        intro a ha
        have hp := anchorCap a ha
        change (layer G a 2).card+F.card ≤ k at hp
        omega)
      change C.card ≤ _ at hsize
      have hC : 0 < C.card := card_pos.mpr ⟨c,in_layer.mpr hc⟩
      have htpos : 0 < t := by
        by_contra! h
        have hz : t=0 := by omega
        rw [hz,Nat.zero_mul] at hsize
        omega
      have hsum : k+1-t=(k-F.card+1-t)+F.card := by omega
      have hmul := Nat.le_mul_of_pos_left F.card htpos
      have cp : C.card+F.card ≤ t*(k+1-t) := by rw [hsum,Nat.mul_add]; omega
      apply cp.trans
      apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
      have h := four_mul_le_sq_add t (k+1-t)
      have hs : t+(k+1-t)=k+1 := by omega
      simpa [hs,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have cov : (univ : Finset V) ⊆ insert z (A ∪ B ∪ C ∪ D ∪ F) := by
    intro v _
    have hd := diam v
    have cases : G.dist z v=0 ∨ G.dist z v=1 ∨ G.dist z v=2 ∨
      G.dist z v=3 ∨ G.dist z v=4 ∨ G.dist z v=5 := by omega
    rcases cases with h|h|h|h|h|h
    · have he := connected.dist_eq_zero_iff.mp h; simp [he]
    all_goals simp [A,B,C,D,F,h]
  have cb := card_le_card cov
  rw [card_univ] at cb
  have h0 := card_insert_le z (A∪B∪C∪D∪F)
  have h1 := card_union_le A B
  have h2 := card_union_le (A∪B) C
  have h3 := card_union_le (A∪B∪C) D
  have h4 := card_union_le (A∪B∪C∪D) F
  change B.card+D.card ≤ k at rootCap
  change Fintype.card V ≤ 1+A.card+k+(k+1)^2/4
  omega
end Graph189ThirdLayer
end

section
open SimpleGraph Finset Graph189ThirdLayer
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189OrderBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem even_budget (x : V) (A B : Finset V) {k : ℕ}
    (cap : G.distEven x ≤ 1 + k) (hA : ∀ v∈A, G.dist x v=2)
    (hB : ∀ v∈B, G.dist x v=4) : A.card+B.card ≤ k := by
  classical
  have hab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro v ha hb
    have h1 := hA v ha
    have h2 := hB v hb
    omega)
  have hx : x ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with ha|hb
    · simpa using hA x ha
    · simpa using hB x hb
  have hsub : insert x (A ∪ B) ⊆ univ.filter (fun v => Even (G.dist x v)) := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|hw
    · simp
    · rcases mem_union.mp hw with ha|hb
      · rw [hA v ha]; decide
      · rw [hB v hb]; decide
  have hs := card_le_card hsub
  rw [card_insert_of_notMem hx,card_union_of_disjoint hab] at hs
  change (univ.filter (fun v => Even (G.dist x v))).card≤1+k at cap
  omega
theorem order_le (hc : G.Connected)
    (hcap : MaxEvenBound G) :
    Fintype.card V ≤ 1+G.minDegree+G.secondSmallestDegree+(G.secondSmallestDegree+1)^2/4 := by
  classical
  let k := G.secondSmallestDegree
  have cap (v : V) : G.distEven v ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa [k,Nat.add_comm] using cap v
  have bd := diameter_le_five hc cap
  have distances (u v : V) : G.dist u v ≤ 5 :=
    (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)).trans bd
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (v : V) (hv : v≠z) : k ≤ G.degree v := by
    rcases degree_pair (G := G) v z hv with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree v)
  have rootCap : (layer G z 2).card+(layer G z 4).card ≤ k :=
    even_budget z _ _ (cap z) (fun _ h => in_layer.mp h) (fun _ h => in_layer.mp h)
  have armCap (a : V) (ha : a∈layer G z 1) :
      (layer G a 2).card+(layer G z 5).card ≤ k := by
    apply even_budget a _ _ (cap a) (fun _ h => in_layer.mp h)
    intro y hy
    have h1 := in_layer.mp ha
    have h5 := in_layer.mp hy
    have ha' := high a (by rintro rfl; simp at h1)
    have hy' := high y (by rintro rfl; simp at h5)
    have ht := hc.dist_triangle (u := z) (v := a) (w := y)
    have hu := distances a y
    have hnot : G.dist a y ≠ 5 := by
      intro he
      rcases five_endpoints hc cap' a y he with h|h <;> change G.secondSmallestDegree ≤ _ at ha' hy' <;> omega
    omega
  have h := order_quadratic G hc z k (distances z) rootCap armCap
  have hset : layer G z 1 = G.neighborFinset z := by
    ext v
    simp [dist_eq_one_iff_adj]
  rw [hset] at h
  change Fintype.card V≤1+G.degree z+k+(k+1)^2/4 at h
  simpa [k,← hz] using h
end Graph189OrderBound
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189ThreeRegularMinimum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem longest_path (z : V) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧
      ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length := by
  classical
  let Good (n : ℕ) := ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n
  have base : Good 0 := ⟨z,z,.nil,by simp,rfl⟩
  obtain ⟨x,y,p,hp,hlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨x,y,p,hp,?_⟩
  intro u v r hr
  rw [hlen]
  have card := hr.support_nodup.length_le_card
  have size := r.length_support
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,rfl⟩)
theorem exterior_neighbors {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (degree : ∀ v : V, 3 ≤ G.degree v)
    (quota : ∀ v : V, (univ.filter (fun z => G.dist v z=2)).card ≤ 3)
    {a : V} (out : a ∉ p.support) :
    2 ≤ (G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let D := G.neighborFinset a \ p.support.toFinset
  have sum := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change D.card + _ = G.degree a at sum
  have ha := degree a
  by_cases nonempty : D.Nonempty
  · obtain ⟨b,hm⟩ := nonempty
    obtain ⟨nb,off⟩ := mem_sdiff.mp hm
    have bOut : b∉p.support := fun h => off (List.mem_toFinset.mpr h)
    have bound := half_degree_outside_longest p hp longest out bOut
      ((G.mem_neighborFinset _ _).mp nb) (quota a) (degree b)
    omega
  · have empty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    rw [empty,Finset.card_empty,Nat.zero_add] at sum
    have size := contact_card_neighbors p hp a
    have touch : (contactPositions p a).Nonempty := card_pos.mp (by omega)
    have shift := single_positions_lt_path_shell p hp longest out touch
    have sub : p.support.toFinset.filter (fun v => G.dist a v=2) ⊆
        univ.filter (fun v => G.dist a v=2) :=
      fun v h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have count := (card_le_card sub).trans (quota a)
    omega
theorem traceable_eleven (hc : G.Connected)
    (uncut : ConnectedAfterDeletion G)
    (degree : ∀ v : V, 3 ≤ G.degree v)
    (quota : ∀ v : V, (univ.filter (fun z => G.dist v z=2)).card ≤ 3)
    (small : Fintype.card V ≤ 11) :
    Traceable G := by
  classical
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨x,y,p,hp,longest⟩ := longest_path (G:=G) z
  refine ⟨x,y,p,hp.isHamiltonian_iff.mpr ?_⟩
  intro a
  by_contra missing
  let E := univ \ p.support.toFinset
  let D (b : V) := G.neighborFinset b \ p.support.toFinset
  have exdeg (b : V) (out : b∉p.support) : 2 ≤ (D b).card :=
    exterior_neighbors p hp longest degree quota out
  have dmem {b c : V} (h : c ∈ D b) : G.Adj b c ∧ c∉p.support :=
    ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1,
      fun hc' => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hc')⟩
  have emem {b : V} : b∈E ↔ b∉p.support := by simp [E]
  have add (b : V) (out : b∉p.support) : insert b (D b) ⊆ E := by
    intro c h
    rcases mem_insert.mp h with rfl | h
    · exact emem.mpr out
    · exact emem.mpr (dmem h).2
  have self (b : V) : b∉D b := fun h => (dmem h).1.ne rfl
  have cardE : 3 ≤ E.card := by
    have h := card_le_card (add a missing)
    rw [card_insert_of_notMem (self a)] at h
    have := exdeg a missing
    omega
  have total := card_outside_add_path p hp E (fun _ h => emem.mp h)
  have nextNeighbor (b c : V) (out : c∉p.support) : ∃ d ∈ D c, d ≠ b := by
    by_contra! all
    have sub : D c ⊆ {b} := fun d hd => mem_singleton.mpr (all d hd)
    have bd := card_le_card sub
    rw [card_singleton] at bd
    have := exdeg c out
    omega
  have tails (i : Fin p.support.length) (b : V) (out : b∉p.support)
      (attach : G.Adj p.support[i.val] b) : 3 ≤ i.val ∧ i.val+4 ≤ p.support.length := by
    have degB := exdeg b out
    obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (D b).card by omega)
    obtain ⟨bc,cout⟩ := dmem hc'
    obtain ⟨d,hd,db⟩ := nextNeighbor b c cout
    obtain ⟨cd,dout⟩ := dmem hd
    let q : G.Walk b d := Walk.cons bc (Walk.cons cd Walk.nil)
    have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,bc.ne,cd.ne,Ne.symm db])
    have hdj : List.Disjoint q.support p.support := by
      simpa [q,List.disjoint_left] using (show
        ∀ v, v=b ∨ v=c ∨ v=d → v∉p.support from by
          rintro _ (rfl|rfl|rfl) <;> assumption)
    have revdisj : List.Disjoint q.reverse.support p.support := by
      simpa only [Walk.support_reverse,List.disjoint_reverse_left] using hdj
    have front := prefix_of_detour p hp longest i q.reverse hq.reverse revdisj attach.symm
    have back := suffix_of_detour p hp longest i q hq hdj attach
    have pathLength := p.length_support
    simp [q] at front back
    omega
  obtain ⟨b,boff,w,won,bw⟩ := Graph189RootedPath.exists_exterior_contact p hc ⟨a,missing⟩
  obtain ⟨i,hi,wi⟩ := List.mem_iff_getElem.mp won
  let I : Fin p.support.length := ⟨i,hi⟩
  have first : G.Adj p.support[I.val] b := by simpa only [I,wi] using bw.symm
  have ti := tails I b boff first
  have xw : x ≠ w := by
    intro eq
    have hix : p.getVert i = p.getVert 0 := by
      rw [← get_at p hi,wi,Walk.getVert_zero,eq]
    have ls := p.length_support
    have iz := hp.getVert_injOn (show i ≤ p.length by omega) (show 0 ≤ p.length by omega) hix
    change 3 ≤ i ∧ _ at ti
    omega
  have aw : a ≠ w := by rintro rfl; exact missing won
  let X := {v : V // v ≠ w}
  let st : X := ⟨x,xw⟩
  let en : X := ⟨a,aw⟩
  obtain ⟨r⟩ := uncut w st en
  obtain ⟨edge,_,inside,outside⟩ := r.exists_boundary_dart
    {v : X | v.val∈p.support} p.start_mem_support missing
  let c := edge.snd.val
  have cout : c∉p.support := outside
  have onpath : edge.fst.val∈p.support := inside
  obtain ⟨j,hj,wj⟩ := List.mem_iff_getElem.mp onpath
  let J : Fin p.support.length := ⟨j,hj⟩
  have second : G.Adj p.support[J.val] c := by
    simpa only [J,wj] using (show G.Adj edge.fst.val c from edge.adj)
  have diff : i ≠ j := by
    intro h
    subst j
    exact edge.fst.property (wj.symm.trans wi)
  have tj := tails J c cout second
  change 3 ≤ i ∧ i+4 ≤ p.support.length at ti
  change 3 ≤ j ∧ j+4 ≤ p.support.length at tj
  have Eeq : E.card=3 := by omega
  have adj : b = c ∨ G.Adj b c := by
    by_cases eq : b = c
    · exact Or.inl eq
    right
    have h := card_le_card (add b boff)
    rw [card_insert_of_notMem (self b)] at h
    have db := exdeg b boff
    have same : insert b (D b) = E :=
      Finset.eq_of_subset_of_card_le (add b boff) (by rw [card_insert_of_notMem (self b)]; omega)
    have hc' : c ∈ insert b (D b) := by rw [same]; exact emem.mpr cout
    exact (dmem ((mem_insert.mp hc').resolve_left (Ne.symm eq))).1
  rcases lt_or_gt_of_ne diff with lt | gt
  · have lt' : I < J := lt
    rcases adj with rfl | bc
    · have := omitted_contact_spacing p hp longest boff I J lt' first second
      change i+2 ≤ j at this
      omega
    · have := adjacent_omitted_contact_spacing p hp longest boff cout bc I J lt' first second
      change i+3 ≤ j at this
      omega
  · have gt' : J < I := gt
    rcases adj with rfl | bc
    · have := omitted_contact_spacing p hp longest boff J I gt' second first
      change j+2 ≤ i at this
      omega
    · have := adjacent_omitted_contact_spacing p hp longest cout boff bc.symm J I gt' second first
      change j+3 ≤ i at this
      omega
theorem exact_two_quota [Nontrivial V]
    (cap : MaxEvenBound G)
    (hk : G.secondSmallestDegree = 3) :
    ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ 3 := by
  classical
  intro v
  let D := univ.filter (fun w => G.dist v w = 2)
  have sub : insert v D ⊆ univ.filter (fun w => Even (G.dist v w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
  have no : v∉D := by simp [D]
  have bound := card_le_card sub
  rw [card_insert_of_notMem no] at bound
  change D.card+1 ≤ G.distEven v at bound
  have localCap := (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ v))).trans cap
  change D.card ≤ 3
  omega
theorem traceable_tied_three [Nontrivial V] (hc : G.Connected)
    (uncut : ConnectedAfterDeletion G)
    (cap : MaxEvenBound G)
    (hmin : G.minDegree = 3) (hk : G.secondSmallestDegree = 3) :
    Traceable G := by
  classical
  have n := Graph189OrderBound.order_le hc cap
  rw [hmin,hk] at n
  apply traceable_eleven hc uncut (fun v => hmin ▸ G.minDegree_le_degree v) _ (by norm_num at n; omega)
  exact exact_two_quota cap hk
end Graph189ThreeRegularMinimum
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189OrdinaryRotationWindow
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem full_ports {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (W D : Finset V) (lower : 4 ≤ W.card) (upper : W.card≤5) (many : 3 ≤ D.card) (sub : D⊆W)
    (outside : ∀ v∈W, v∉p.support)
    (clique : ∀ a∈D, ∀ b∈W, a≠b → G.Adj a b)
    (bound : ∀ a∈D, ∀ b, G.Adj a b → b∉W → b∈p.support)
    (high : ∀ a∈D, W.card+2 ≤ G.degree a) : 5*W.card+3 ≤ Fintype.card V := by
  classical
  let H := G.induce (W : Set V)
  have degree (a : W) : 3 ≤ H.degree a := by
    change 3≤(G.induce (W : Set V)).degree a
    rw [degree_induce_filter]
    by_cases inside : a.val∈D
    · have inc : W.erase a.val⊆(G.neighborFinset a.val).filter (fun v => v∈(W : Set V)) := by
        intro v hv
        obtain ⟨ne,mem⟩ := mem_erase.mp hv
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (clique _ inside _ mem ne.symm),mem⟩
      have h := card_le_card inc
      rw [card_erase_of_mem a.property] at h
      omega
    · have inc : D⊆(G.neighborFinset a.val).filter (fun v => v∈(W : Set V)) := by
        intro v hv
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (clique v hv _ a.property (fun e => inside (e ▸ hv))).symm,sub hv⟩
      exact many.trans (card_le_card inc)
  have hc (a b : W) (ne : a≠b) : ∃ q : H.Walk a b, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed a b ne)
    intro u v _ _
    have h1 := degree u
    have h2 := degree v
    change Fintype.card W+1 ≤ H.degree u+H.degree v
    rw [Fintype.card_coe]
    omega
  have rows (a : V) (ha : a∈D) : 3≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] a)).card := by
    let R := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] a)
    let P := R.image (fun i => p.support[i.val])
    have subset : insert a (G.neighborFinset a)⊆W∪P := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ (sub ha)
      have adj := (G.mem_neighborFinset _ _).mp h
      by_cases vw : v∈W
      · exact mem_union_left _ vw
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (bound a ha v adj vw)
      exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr
        ⟨mem_univ _,by simpa only [e] using adj.symm⟩,e⟩)
    have h := (card_le_card subset).trans (card_union_le W P)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at h
    have pc : P.card ≤ R.card := card_image_le
    have d := high a ha
    change 3 ≤ R.card
    omega
  obtain ⟨M,sz,f,adj⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p D 3 many rows
  let inc : D ↪ W := ⟨fun v => ⟨v.val,sub v.property⟩,fun _ _ h => Subtype.ext (congrArg (fun t : W => (t : V)) h)⟩
  have h := exterior_hamilton_connected_matching p hp mx W (by omega) outside hc M
    (card_pos.mp (by omega)) (f.trans inc) adj
  rw [sz] at h
  exact h
theorem of_cycle_cap {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {k d L : ℕ} (original : G.secondSmallestDegree=k)
    (positive : 0 < d) (rounding : 2*d ≤ k+1) (two : 2 ≤ L)
    (bounded : ∀ {r}, ∀ C : G.Walk r r, C.IsCycle → (∀ v∈C.support,v∉p.support) → C.length ≤ L)
    (minimum : ∀ v, 3 ≤ G.degree v) (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ k)
    {highVertex : V} (omitted : highVertex∉p.support) (large : k ≤ G.degree highVertex) :
    let E := p.support.toFinsetᶜ
    let J := G.induce (E : Set V)
    (∀ a : E, k ≤ G.degree a.val → d ≤ J.degree a) ∧
    ∃ B R : Finset E, d ≤ R.card ∧ R⊆B ∧ B.card ≤ L ∧ ∀ v∈R,J.neighborFinset v⊆B := by
  classical
  let E := p.support.toFinsetᶜ
  let J := G.induce (E : Set V)
  let emb := Embedding.induce (G:=G) (E : Set V)
  have off (a : E) : a.val∉p.support := fun hit => (mem_compl.mp a.property) (List.mem_toFinset.mpr hit)
  have unique (a b : V) (aLow : G.degree a < k) (bLow : G.degree b < k) : a=b := by
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
    omega
  have degree (a : E) (hi : k ≤ G.degree a.val) : d ≤ J.degree a := by
    have lower := (high_exterior_half p hp mx (off a) (quota _) hi minimum unique).2
    have eq : J.degree a=(G.neighborFinset a.val \ p.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext v
      simp [E]
    omega
  have short (a : E) (c : J.Walk a a) (hc : c.IsCycle) : c.length ≤ L := by
    have bound := bounded (c.map emb.toHom) (hc.map emb.injective) (fun v hv => by
      rw [Walk.support_map] at hv
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
      exact off w)
    simpa only [Walk.length_map] using bound
  let h : E := ⟨highVertex,mem_compl.mpr fun mem => omitted (List.mem_toFinset.mp mem)⟩
  obtain ⟨a,b,q,hq,maxQ⟩ := Graph189ThreeRegularMinimum.longest_path (G:=J) h
  have positive : 0 < q.length := by
    have dh := degree h large
    obtain ⟨w,e⟩ := card_pos.mp (show 0<(J.neighborFinset h).card by
      rw [J.card_neighborFinset_eq_degree]
      omega)
    have edge := (J.mem_neighborFinset _ _).mp e
    have length := maxQ edge.toWalk edge.isPath_toWalk
    rw [edge.length_toWalk] at length
    omega
  have ab : a≠b := by
    intro eq
    subst b
    have zero := (Walk.isPath_iff_nil.mp hq).length_eq_zero
    omega
  have endpoints := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a.val b.val
    (fun e => ab (Subtype.ext e))
  have win : ∃ B R : Finset E, d ≤ R.card ∧ R⊆B ∧ B.card ≤ L ∧ ∀ v∈R,J.neighborFinset v⊆B := by
    rcases endpoints with ha|hb
    · exact Graph189RotationExterior.degree_window_at q hq maxQ two (degree a (by omega)) short
    · apply Graph189RotationExterior.degree_window_at q.reverse hq.reverse _ two (degree b (by omega)) short
      intro u v r hr
      simpa using maxQ r hr
  exact ⟨degree,win⟩
theorem of_high {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) {k d L : ℕ} (original : G.secondSmallestDegree=k)
    (positive : 0 < d) (rounding : 2*d ≤ k+1) (two : 2 ≤ L)
    (oversized : ∀ q, L < q → Fintype.card V<3*q+(q+1)/2+3)
    (minimum : ∀ v, 3 ≤ G.degree v) (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ k)
    {highVertex : V} (omitted : highVertex∉p.support) (large : k ≤ G.degree highVertex) :
    let E := p.support.toFinsetᶜ
    let J := G.induce (E : Set V)
    (∀ a : E, k ≤ G.degree a.val → d ≤ J.degree a) ∧
    ∃ B R : Finset E, d ≤ R.card ∧ R⊆B ∧ B.card ≤ L ∧ ∀ v∈R,J.neighborFinset v⊆B := by
  apply of_cycle_cap p hp mx original positive rounding two _ minimum quota omitted large
  intro r c hc out
  have n := Graph189TwoExteriorLinks.order_of_cycle p hp mx conn c hc out
  by_contra! longer
  exact (not_lt_of_ge n) (oversized c.length longer)
end Graph189OrdinaryRotationWindow
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189SevenRotation
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_high {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (order : Fintype.card V≤23)
    (original : G.secondSmallestDegree=7) (minimum : ∀ v, 3 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card≤7)
    {highVertex : V} (omitted : highVertex∉p.support) (large : 7 ≤ G.degree highVertex) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let J := G.induce (E : Set V)
  have off (a : E) : a.val∉p.support := fun hit => (mem_compl.mp a.property) (List.mem_toFinset.mpr hit)
  have unique (a b : V) (aLow : G.degree a<7) (bLow : G.degree b<7) : a=b := by
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
    omega
  obtain ⟨degree,B,R,rank,sub,width,neighbor⟩ := Graph189OrdinaryRotationWindow.of_high p hp mx conn
    (d:=4) (L:=5) original (by decide) (by decide) (by decide) (by omega) minimum quota omitted large
  let D := R.filter (fun v => 7 ≤ G.degree v.val)
  have few : (R \ D).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    apply Subtype.ext
    apply unique
    · by_contra! high
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩)
    · by_contra! high
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩)
  have split := card_sdiff_add_card_eq_card (show D⊆R from filter_subset _ _)
  have many : 3 ≤ D.card := by omega
  have full (a : E) (ha : a∈D) : J.neighborFinset a=B.erase a ∧ B.card=5 := by
    have ar := (mem_filter.mp ha).1
    have degreeA : 4 ≤ J.degree a := degree a (mem_filter.mp ha).2
    have inc : J.neighborFinset a⊆B.erase a := by
      intro v hv
      exact mem_erase.mpr ⟨((J.mem_neighborFinset _ _).mp hv).ne.symm,neighbor a ar hv⟩
    have size := card_le_card inc
    rw [J.card_neighborFinset_eq_degree,card_erase_of_mem (sub ar)] at size
    exact ⟨eq_of_subset_of_card_le inc (by
      rw [J.card_neighborFinset_eq_degree,card_erase_of_mem (sub ar)]
      omega),by omega⟩
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
  let f : E ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have ord := Graph189OrdinaryRotationWindow.full_ports p hp mx (B.map f) (D.map f)
    (by rw [card_map,(full d hd).2]; decide) (by rw [card_map,(full d hd).2])
    (by rwa [card_map]) (map_subset_map.mpr ((filter_subset _ _).trans sub))
    (fun v hv => by obtain ⟨v,_,rfl⟩ := mem_map.mp hv; exact off v)
    (by
      intro a ha b hb diff
      obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hb
      apply (J.mem_neighborFinset u v).mp
      rw [(full u hu).1]
      exact mem_erase.mpr ⟨fun eq => diff (congrArg f eq.symm),hv⟩)
    (by
      intro a ha v step no
      obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
      by_contra offV
      let w : E := ⟨v,mem_compl.mpr fun mem => offV (List.mem_toFinset.mp mem)⟩
      have e : J.Adj u w := step
      exact no (mem_map.mpr ⟨w,neighbor u (mem_filter.mp hu).1 ((J.mem_neighborFinset _ _).mpr e),rfl⟩))
    (by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
      rw [card_map,(full d hd).2]
      exact (mem_filter.mp hu).2)
  rw [card_map,(full d hd).2] at ord
  omega
end Graph189SevenRotation
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SevenProtected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (z : V) (low : G.degree z < G.secondSmallestDegree) (three : 3 ≤ G.degree z)
    (seven : G.secondSmallestDegree=7) (order : Fintype.card V≤23)
    (cap : EvenBoundRight G)
    {u v : {t : V | t≠z}} (r : (G.induce {t : V | t≠z}).Walk u v) (hr : r.IsHamiltonian) :
    Traceable G := by
  classical
  obtain ⟨a,b,p,hp,t,atZ,mx⟩ := exists_longest_through G z
  let E := p.support.toFinsetᶜ
  by_cases empty : E=∅
  · refine ⟨a,b,p,hp.isHamiltonian_iff.mpr ?_⟩
    intro w
    by_contra no
    have mem : w∈E := mem_compl.mpr (fun h => no (List.mem_toFinset.mp h))
    simp [empty] at mem
  have size := protected_size_of_traceable_deletion z (by omega) r hr p hp mx
  change 1+G.degree z+(G.degree z+1)*E.card ≤ _ at size
  have scale := Nat.mul_le_mul_right E.card (by omega : 4 ≤ G.degree z+1)
  have small : E.card≤4 := by omega
  have indexed {x y} (q : G.Walk x y) (hq : q.IsPath) (mem : p.support[t.val]∈q.support) :
      q.length ≤ p.length := mx q hq (atZ ▸ mem)
  obtain ⟨enough,bound,_⟩ := protected_contact_witness p hp t indexed (atZ ▸ low) cap
    (nonempty_iff_ne_empty.mpr empty) (s:=3) (by decide) (by omega) (by change E.card+3 ≤ _; omega)
  change G.secondSmallestDegree+1-E.card ≤ E.card at enough
  change (G.secondSmallestDegree+1-E.card+1)*E.card + (G.secondSmallestDegree+1-E.card) ≤ _ at bound
  have exactSize : E.card=4 := by omega
  rw [exactSize,seven] at bound
  omega
end Graph189SevenProtected
end

section
open SimpleGraph Finset
namespace Graph189ModerateSeven
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem seven_two_connected (hc : G.Connected) (cap : MaxEvenBound G)
    (conn : 2 ≤ G.vertexConnectivity) (seven : G.secondSmallestDegree=7) (small : Fintype.card V≤23) :
    Traceable G := by
  classical
  have large : 7 ≤ G.secondSmallestDegree := seven.ge
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have localCap (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using point v
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have lower := Graph189CutSides.connectivity_le_degree (G:=G) z
  by_cases dz : G.degree z=2
  · exact Graph189DegreeTwoOriginal.traceable hc cap conn z dz large
  have min (v : V) : 3 ≤ G.degree v := by have := G.minDegree_le_degree v; omega
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤7 := by
    let D := univ.filter (fun w => G.dist v w=2)
    have sub : insert v D⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have no : v∉D := by simp [D]
    have bd := card_le_card sub
    rw [card_insert_of_notMem no] at bd
    change D.card+1 ≤ G.distEven v at bd
    have lim := point v
    change D.card≤7
    omega
  obtain ⟨a,b,p,hp,mx⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  let E := p.support.toFinsetᶜ
  have low (v : V) (hv : v∈E) : G.degree v<7 := by
    by_contra! high
    exact Graph189SevenRotation.no_high p hp mx conn small seven min quota (by simpa [E] using hv) high
  have few : E.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    have l1 := low u hu
    have l2 := low v hv
    omega
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  by_contra nontrace
  obtain ⟨w,lw,_,_,r,hr⟩ := Graph189ExteriorDegreeCycle.near_longest_has_hamiltonian_low_deletion
    p hp mx (by omega) nontrace (by omega) localCap min
  exact nontrace (Graph189SevenProtected.traceable w lw (min w) seven small localCap r hr)
theorem original (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (order : Fintype.card V≤3*G.secondSmallestDegree+2) :
    Traceable G := by
  classical
  by_cases eight : 8 ≤ G.secondSmallestDegree
  · exact Graph189ModerateEight.original_moderate hc cap eight order
  have seven : G.secondSmallestDegree=7 := by omega
  have small : Fintype.card V≤23 := by omega
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases short : Fintype.card V≤2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc point short
  by_cases survives : ∀ v : V, (G.induce {u | u ≠ v}).Connected
  · have conn := Graph189ParentConnectivity.two_of_deletions hc (by omega) survives
    exact seven_two_connected hc cap conn seven small
  push Not at survives
  exact Graph189CutH1.cut_vertex_case G hc point (by omega) survives
end Graph189ModerateSeven
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} {G : SimpleGraph V}
def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b
lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)
lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    ∃ x, ∃ Q : G.Walk x x, Q.IsCycle ∧ Q.length = c.length := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega
lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
theorem rotate_low {low : V} {first : V} {T : List V}
    (nd : (low :: first :: T).Nodup) (ch : (low :: first :: T).IsChain G.Adj)
    (maximal : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ (low :: first :: T).length)
    {w : V} (ew : G.Adj low w) (diff : w ≠ first) :
    ∃ L : List V, L.Perm (low :: first :: T) ∧ L.IsChain G.Adj ∧
      L.head? ≠ some low ∧ L.getLast? ≠ some low := by
  classical
  have mem : w ∈ T := by
    by_contra h
    have outside : w ∉ low :: first :: T := by simp [ew.ne.symm,diff,h]
    have ext := maximal (w :: low :: first :: T) (nd.cons outside)
      (List.IsChain.cons_of_ne_nil (by simp) ch ew.symm)
    simp at ext
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  let S := low :: first :: A
  let R := w :: B
  change (S ++ R).Nodup at nd
  change (S ++ R).IsChain _ at ch
  have rev : S.reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (ch.left_of_append.imp fun _ _ e => e.symm)
  have chain : (S.reverse ++ R).IsChain G.Adj := by
    apply rev.append ch.right_of_append
    intro a ha b hb
    have av : low = a := by simpa [S] using ha
    have bv : w = b := by simpa [R] using hb
    exact av ▸ bv ▸ ew
  have outside : low ∉ (first :: A) ++ R := (List.nodup_cons.mp nd).1
  have head : (S.reverse ++ R).head? ≠ some low := by
    intro h
    rw [List.head?_append_of_ne_nil _ (by simp [S]),List.head?_reverse] at h
    have last : (first :: A).getLast? = some low := by simpa [S] using h
    exact outside (List.mem_append_left _ (List.mem_of_getLast? last))
  have last : (S.reverse ++ R).getLast? ≠ some low := by
    intro h
    have lastR : R.getLast? = some low := by simpa [R,List.getLast?_append] using h
    exact outside (List.mem_append_right _ (List.mem_of_getLast? lastR))
  exact ⟨_,(List.reverse_perm S).append_right R,chain,head,last⟩
variable [Fintype V] [DecidableEq V]
theorem longest_high_ends [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ 3 ≤ l.length ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low ∧
      ∀ t : List V, t.Nodup → t.IsChain G.Adj → t.length ≤ l.length := by
  classical
  have count : 1 < (G.neighborFinset low).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp count
  have ea := (G.mem_neighborFinset _ _).mp hu
  have eb := (G.mem_neighborFinset _ _).mp hv
  let Good := fun n => ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have nd3 : [u,low,v].Nodup := by simp [ea.ne.symm,eb.ne,uv]
  have base : Good 3 := ⟨[u,low,v],nd3,by simpa using And.intro ea.symm eb,rfl⟩
  obtain ⟨L,nd,ch,sz⟩ := Nat.findGreatest_spec (by simpa using nd3.length_le_card) base
  have maximal (t : List V) (tn : t.Nodup) (tc : t.IsChain G.Adj) : t.length ≤ L.length := by
    rw [sz]; exact Nat.le_findGreatest tn.length_le_card (show Good t.length from ⟨t,tn,tc,rfl⟩)
  have three := maximal _ nd3 (show [u,low,v].IsChain G.Adj by simpa using And.intro ea.symm eb)
  change 3 ≤ L.length at three
  have orient (A : List V) (perm : A.Perm L) (ac : A.IsChain G.Adj) (head : A.head? = some low) :
      ∃ t : List V, t.Perm L ∧ t.IsChain G.Adj ∧ t.head? ≠ some low ∧ t.getLast? ≠ some low := by
    cases A with
    | nil => simp at head
    | cons a A =>
      have ae : a = low := by simpa using head
      subst a
      cases A with
      | nil => have e := perm.length_eq; simp at e; omega
      | cons b T =>
        have bound (t : List V) (ht : t.Nodup) (hc : t.IsChain G.Adj) := (maximal t ht hc).trans_eq perm.length_eq.symm
        have rotate (w : V) (hw : G.Adj low w) (dw : w ≠ b) :=
          rotate_low (perm.nodup_iff.mpr nd) ac bound hw dw
        obtain ⟨t,tt,tc,t0,t1⟩ := (show ∃ t : List V, t.Perm (low :: b :: T) ∧ t.IsChain G.Adj ∧
            t.head? ≠ some low ∧ t.getLast? ≠ some low from by
          by_cases e : u = b
          · exact rotate v eb (fun h => uv (e.trans h.symm))
          exact rotate u ea e)
        exact ⟨t,tt.trans perm,tc,t0,t1⟩
  obtain ⟨l,perm,chain,h0,h1⟩ : ∃ l : List V, l.Perm L ∧ l.IsChain G.Adj ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low := by
    by_cases h0 : L.head? = some low
    · exact orient L (.refl _) ch h0
    by_cases h1 : L.getLast? = some low
    · exact orient L.reverse (List.reverse_perm _) (List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)) (by simpa using h1)
    exact ⟨L,.refl _,ch,h0,h1⟩
  exact ⟨l,perm.nodup_iff.mpr nd,chain,three.trans_eq perm.length_eq.symm,h0,h1,
    fun t tn tc => (maximal t tn tc).trans_eq perm.length_eq.symm⟩
def leftMarks [DecidableRel G.Adj] (l : List V) (x : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj x (l.getD (j+1) x))
def rightMarks [DecidableRel G.Adj] (l : List V) (x y : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj (l.getD j x) y)
theorem endpoint_marks [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length) :
    G.degree (l.head hl_ne) ≤ (leftMarks (G:=G) l (l.head hl_ne)).card ∧
    G.degree (l.getLast hl_ne) ≤ (rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)).card := by
  classical
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  exact ⟨hS,hT⟩
theorem spanning_of_common_mark [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj) (h3 : 3 ≤ l.length)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length)
    (conn : G.Preconnected) {j : ℕ} (hjS : j ∈ leftMarks (G:=G) l (l.head hl_ne))
    (hjT : j ∈ rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  let n := Fintype.card V
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj q0 (l.getD (j+1) q0)) at hjS
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj (l.getD j q0) z) at hjT
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := conn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    dsimp [m,n]
    omega
  obtain ⟨a,Q,hQ,size⟩ := cycle_of_list c hcnd hcyc (by rw [hperm.length_eq]; exact h3)
  exact ⟨a,Q,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hQ,size.trans (hperm.length_eq.trans hmn')⟩⟩
theorem small_cycle [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low)
    (conn : G.Preconnected) (high : ∀ v, v ≠ low → Fintype.card V ≤ 2 * G.degree v) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  obtain ⟨l,hlnd,hlch,h3,head,last,hmax⟩ := longest_high_ends low atLeastTwo
  let n := Fintype.card V
  have hl_ne : l ≠ [] := by rintro rfl; simp at h3
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  let S := leftMarks (G:=G) l q0
  let T := rightMarks (G:=G) l q0 z
  obtain ⟨hS,hT⟩ := endpoint_marks hl_ne hlnd hlch hmax
  change G.degree q0 ≤ S.card at hS
  change G.degree z ≤ T.card at hT
  have hmn : m ≤ Fintype.card V := hlnd.length_le_card
  have hdq := high q0 (fun eq => head ((List.head?_eq_some_head hl_ne).trans (congrArg some eq)))
  have hdz := high z (fun eq => last ((List.getLast?_eq_some_getLast hl_ne).trans (congrArg some eq)))
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr hcon
    have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    change m ≤ Fintype.card V at hmn
    omega
  exact spanning_of_common_mark hl_ne hlnd hlch h3 hmax conn hjS hjT
theorem internal_degree [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  classical
  let H := G.induce (S : Set V)
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (H.neighborFinset v).map f = G.neighborFinset v.val ∩ S := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu),u.property⟩
    · intro ht
      obtain ⟨adj,inside⟩ := mem_inter.mp ht
      exact mem_map.mpr ⟨⟨t,inside⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj),rfl⟩
  have h := congrArg Finset.card eq
  rwa [card_map,H.card_neighborFinset_eq_degree] at h
theorem induced_small_cycle [DecidableRel G.Adj] (S : Finset V) {z : V} (zS : z ∈ S)
    (three : 3 ≤ S.card) {q : ℕ} (size : S.card ≤ 2*q)
    (noncut : ∀ u ∈ S, (G.induce (S.erase u : Set V)).Preconnected)
    (high : ∀ u ∈ S, u ≠ z → q ≤ (G.neighborFinset u ∩ S).card) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ (∀ v ∈ Q.support, v ∈ S) ∧ Q.length = S.card := by
  classical
  let H := G.induce (S : Set V)
  let Z : S := ⟨z,zS⟩
  have conn : H.Preconnected := by
    intro a b
    have few : ({a.val,b.val} : Finset V).card < S.card :=
      (card_insert_le _ _).trans_lt (by simp; omega)
    obtain ⟨x,xS,sep⟩ := exists_mem_notMem_of_card_lt_card few
    have ae : a.val ∈ S.erase x := mem_erase.mpr ⟨fun e => sep (by simp [e]),a.property⟩
    have be : b.val ∈ S.erase x := mem_erase.mpr ⟨fun e => sep (by simp [e]),b.property⟩
    let f := (G.induceHomOfLE (show (S.erase x : Set V) ⊆ S from fun _ h => (mem_erase.mp h).2)).toHom
    exact ((noncut x xS) ⟨_,ae⟩ ⟨_,be⟩).map f
  have alternate (u : V) (uS : u ∈ S) (uz : u ≠ z) : ∃ a ∈ S, a ≠ u ∧ G.Adj z a := by
    let D := S.erase u
    have width : 1 < Fintype.card D := by rw [Fintype.card_coe,card_erase_of_mem uS]; omega
    let _ : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp width
    let z' : D := ⟨z,mem_erase.mpr ⟨uz.symm,zS⟩⟩
    obtain ⟨v,adj⟩ := (noncut _ uS).exists_adj_of_nontrivial z'
    exact ⟨v.val,(mem_erase.mp v.property).2,(mem_erase.mp v.property).1,adj⟩
  obtain ⟨u,uS,uz⟩ := exists_mem_ne (show 1 < S.card by omega) z
  obtain ⟨a,aS,_,za⟩ := alternate u uS uz
  obtain ⟨b,bS,ba,zb⟩ := alternate a aS za.ne.symm
  have minimum : 2 ≤ H.degree Z := by
    rw [internal_degree S Z]
    exact one_lt_card.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr za,aS⟩,
      b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zb,bS⟩,ba.symm⟩
  have deg (v : S) (vz : v ≠ Z) : Fintype.card S ≤ 2*H.degree v := by
    rw [Fintype.card_coe,internal_degree]
    have := high v.val v.property (fun eq => vz (Subtype.ext eq))
    omega
  obtain ⟨a,Q,hQ⟩ := small_cycle Z minimum conn deg
  let f := (Embedding.induce (G:=G) (S : Set V)).toHom
  refine ⟨f a,Q.map f,hQ.isCycle.map Subtype.val_injective,?_,?_⟩
  · intro u hu
    rw [Walk.support_map f Q] at hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact v.property
  exact (Walk.length_map f Q).trans (hQ.length_eq.trans (Fintype.card_coe S))
end Graph189FanCycle
end

section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem split_two (h : G.Connected) {a c : V} (hd : G.dist a c = 2) :
    ∃ b, G.Adj a b ∧ G.Adj b c := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a c
  rw [hd] at hp
  have h1 := p.adj_getVert_succ (i := 0) (by omega)
  have h2 := p.adj_getVert_succ (i := 1) (by omega)
  rw [Walk.getVert_zero] at h1
  rw [show 1+1 = p.length by omega, Walk.getVert_length] at h2
  exact ⟨p.getVert 1,h1,h2⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem split_three (h : G.Connected) {a c : V} (hd : G.dist a c = 3) :
    ∃ b, G.dist a b = 2 ∧ G.Adj b c := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a c
  rw [hd] at hp
  let b := p.getVert 2
  have hstep := p.adj_getVert_succ (i := 2) (by omega)
  rw [show 2+1 = p.length by omega, Walk.getVert_length] at hstep
  have hle : G.dist a b ≤ 2 := (G.dist_le (p.take 2)).trans (by simp [Walk.take_length])
  have htri := h.dist_triangle (u := a) (v := b) (w := c)
  rw [hd,dist_eq_one_iff_adj.mpr hstep] at htri
  exact ⟨b,by omega,hstep⟩
end Graph189LowDegreeTwo
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeLargeComponents
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem count_three (S : Finset V) (W : Fin 3 → Finset V) (p : V) (pS : p∈S)
    (disj : ∀ i j, i≠j → Disjoint (W i) (W j))
    (apart : ∀ i, Disjoint S (W i))
    (closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S)
    (pick : ∀ i, ∃ x∈W i, G.Adj p x ∧ G.secondSmallestDegree ≤ G.degree x)
    (quota : ∀ x, (univ.filter (fun y => G.dist x y=2)).card ≤ G.secondSmallestDegree) :
    G.secondSmallestDegree+6 ≤ 6*S.card := by
  classical
  let k := G.secondSmallestDegree
  let A (i : Fin 3) := (W i).filter (G.Adj p)
  let D (i : Fin 3) := (W i).filter (fun y => G.dist p y=2)
  have inner (i : Fin 3) : k+1 ≤ S.card+(A i).card+(D i).card := by
    obtain ⟨x,xw,px,high⟩ := pick i
    have sub : insert x (G.neighborFinset x) ⊆ (S∪A i)∪D i := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xw,px⟩))
      have adj := (G.mem_neighborFinset _ _).mp h
      by_cases vw : v∈W i
      · by_cases e : G.Adj p v
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vw,e⟩))
        have eq : p≠v := fun h => (Finset.disjoint_left.mp (apart i)) (h ▸ pS) vw
        exact mem_union_right _ (mem_filter.mpr ⟨vw,Graph189LowDegreeTwo.two_edges px adj eq e⟩)
      · exact mem_union_left _ (mem_union_left _ (closed i x xw v adj vw))
    have bound := (card_le_card sub).trans (card_union_le (S∪A i) (D i))
    have first := card_union_le S (A i)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at bound
    change G.secondSmallestDegree+1 ≤ _
    omega
  have across (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l) :
      (A j).card+(A l).card ≤ k := by
    obtain ⟨x,xw,px,_⟩ := pick i
    have two (t : Fin 3) (it : i≠t) (y : V) (hy : y∈A t) : G.dist x y=2 := by
      obtain ⟨yw,py⟩ := mem_filter.mp hy
      have other : y∉W i := fun h => (Finset.disjoint_left.mp (disj i t it)) h yw
      have neq : x≠y := fun eq => other (eq ▸ xw)
      have no : ¬G.Adj x y := fun e => (Finset.disjoint_left.mp (apart t)) (closed i x xw y e other) yw
      exact Graph189LowDegreeTwo.two_edges px.symm py neq no
    have sub : A j∪A l ⊆ univ.filter (fun y => G.dist x y=2) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hy).elim (two j ij y) (two l il y)⟩
    have cmp := (card_le_card sub).trans (quota x)
    have dj : Disjoint (A j) (A l) := (disj j l jl).mono (filter_subset _ _) (filter_subset _ _)
    rwa [card_union_of_disjoint dj] at cmp
  have dd (i j : Fin 3) (ij : i≠j) : Disjoint (D i) (D j) :=
    (disj i j ij).mono (filter_subset _ _) (filter_subset _ _)
  have sub : (D 0∪D 1)∪D 2 ⊆ univ.filter (fun y => G.dist p y=2) := by
    intro y hy
    have yes (i : Fin 3) (h : y∈D i) := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hy).elim
      (fun h => (mem_union.mp h).elim (yes 0) (yes 1)) (yes 2)⟩
  have combined := (card_le_card sub).trans (quota p)
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dd 0 2 (by decide),dd 1 2 (by decide)⟩),
    card_union_of_disjoint (dd 0 1 (by decide))] at combined
  have h₀ := inner 0
  have h₁ := inner 1
  have h₂ := inner 2
  have a₀ := across 0 1 2 (by decide) (by decide) (by decide)
  have a₁ := across 1 0 2 (by decide) (by decide) (by decide)
  have a₂ := across 2 0 1 (by decide) (by decide) (by decide)
  change (D 0).card+(D 1).card+(D 2).card ≤ k at combined
  change k+6 ≤ 6*S.card
  omega
theorem three_sides (S : Finset V) (W : Fin 3 → Finset V) (two : 2 ≤ S.card)
    (sc : S.card ≤ G.vertexConnectivity) (size : ∀ i, S.card ≤ (W i).card)
    (disj : ∀ i j, i≠j → Disjoint (W i) (W j))
    (apart : ∀ i, Disjoint S (W i))
    (closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) :
    G.secondSmallestDegree+6 ≤ 6*S.card := by
  classical
  have match_side (i : Fin 3) : ∃ f : S ↪ W i, ∀ t : S, G.Adj t.val (f t).val := by
    obtain ⟨T,sub,big,f,edges⟩ := Graph189ExteriorGap.matching_at_component_boundary S (W i)
      (apart i) (fun x hx y hy e => closed i x hx y e hy) le_rfl (size i)
      (fun C small => Graph189CutSides.connected_after_smaller_deletion C (small.trans_le sc))
    have eq : T=S := eq_of_subset_of_card_le sub big
    subst T
    exact ⟨f,edges⟩
  choose f edge using match_side
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let a : S := ⟨p,hp⟩
  let b : S := ⟨q,hq⟩
  have neq (i j : Fin 3) : (f i a).val ≠ (f j b).val := by
    intro eq
    by_cases same : i=j
    · subst j
      exact ne (congrArg (fun s : S => s.val) ((f i).injective (Subtype.ext eq)))
    · exact (Finset.disjoint_left.mp (disj i j same)) (f i a).property (eq.symm ▸ (f j b).property)
  have high : (∀ i, G.secondSmallestDegree ≤ G.degree (f i a).val) ∨
      (∀ j, G.secondSmallestDegree ≤ G.degree (f j b).val) := by
    by_cases good : ∀ i, G.secondSmallestDegree ≤ G.degree (f i a).val
    · exact Or.inl good
    push_neg at good
    obtain ⟨i,low⟩ := good
    right
    intro j
    rcases degree_pair (G:=G) (f i a).val (f j b).val (neq i j) with h|h
    · omega
    · exact h
  have quota (x : V) : (univ.filter (fun y => G.dist x y=2)).card ≤ G.secondSmallestDegree := by
    let B := univ.filter (fun y => G.dist x y=2)
    have inc : insert x B ⊆ univ.filter (fun y => Even (G.dist x y)) := by
      intro y hy
      rcases mem_insert.mp hy with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have no : x∉B := by simp [B]
    have count := card_le_card inc
    rw [card_insert_of_notMem no] at count
    change B.card+1 ≤ G.distEven x at count
    exact Nat.le_of_succ_le_succ (count.trans (cap x))
  rcases high with h|h
  · exact count_three S W p hp disj apart closed
      (fun i => ⟨_,(f i a).property,edge i a,h i⟩) quota
  · exact count_three S W q hq disj apart closed
      (fun i => ⟨_,(f i b).property,edge i b,h i⟩) quota
end Graph189ThreeLargeComponents
end

section
open SimpleGraph Finset
namespace Graph189PortPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem of_degree [DecidableRel G.Adj] [Nontrivial V] {d : ℕ}
    (min : ∀ v, d ≤ G.degree v) (order : Fintype.card V≤2*d+1) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  apply Graph189SmallRoot.trace_of_clique_extension (fun _ => True) d order (fun v _ => min v)
  intro K _ clique
  have eq : K=⊤ := top_unique (fun a b e => clique a b trivial trivial ((top_adj _ _).mp e))
  subst K
  obtain ⟨a,b,ne⟩ := exists_pair_ne V
  obtain ⟨q,hq⟩ := Graph189TerminalLeafClosure.complete_prescribed a b ne
  exact ⟨a,b,q,hq⟩
end Graph189PortPath
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem joined {a b c d : V} (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath) (edge : G.Adj b c)
    (apart : List.Disjoint p.support q.support) :
    ∃ r : G.Walk a d, r.IsPath ∧ r.support=p.support++q.support := by
  let r := p.append (.cons edge q)
  have eq : r.support=p.support++q.support := by simp [r,Walk.support_append]
  exact ⟨r,Walk.IsPath.mk' (eq ▸ hp.support_nodup.append hq.support_nodup apart),eq⟩
end Graph189TwoCutSingleton
end

section
open SimpleGraph Finset
namespace Graph189MarkedCycleEntry
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem enter (hc : G.Connected) (z : V) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (close : G.Adj b a) : ∃y, ∃q : G.Walk z y, q.IsPath ∧ p.support.length ≤ q.support.length := by
  classical
  let W := p.support.toFinset
  obtain ⟨v,vW,nearest⟩ := W.exists_min_image (G.dist z) ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨t,len⟩ := (hc z v).exists_walk_length_eq_dist
  have tp := t.isPath_of_length_eq_dist len
  have only {w : V} (wt : w∈t.support) (ww : w∈W) : w=v := by
    by_contra ne
    have positive : 0<(t.dropUntil w wt).length := Nat.pos_of_ne_zero (fun h =>
      ne (Walk.length_eq_zero_iff.mp h).eq)
    have lower := G.dist_le (t.takeUntil w wt)
    have cmp := nearest w ww
    have split := congrArg Walk.length (Walk.take_spec t wt)
    rw [Walk.length_append] at split
    omega
  let C := p.cons close
  have vC : v∈C.support := List.mem_cons_of_mem _ (List.mem_toFinset.mp vW)
  let R := C.rotate v vC
  have live : ¬R.Nil := by
    intro bad
    have zero := bad.length_eq_zero
    rw [show R=C.rotate v vC from rfl,C.length_rotate] at zero
    simp [C] at zero
  let r := R.tail.reverse
  have perm : r.support.Perm p.support := by
    rw [show r=R.tail.reverse from rfl,Walk.support_reverse]
    apply (List.reverse_perm _).trans
    rw [R.support_tail_of_not_nil live]
    exact (C.support_rotate v vC).perm
  have rp := Walk.IsPath.mk' (p:=r) (perm.nodup_iff.mpr hp.support_nodup)
  have noStart : v∉r.support.tail := by
    have h := rp.support_nodup
    rw [←r.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  let q := t.append r
  refine ⟨_,q,Walk.IsPath.mk' ?_,?_⟩
  · rw [show q=t.append r from rfl,Walk.support_append]
    apply List.nodup_append.mpr
    refine ⟨tp.support_nodup,rp.support_nodup.tail,?_⟩
    intro x xt y yr hxy
    subst y
    have xW : x∈W := List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_of_mem_tail yr))
    exact noStart ((only xt xW) ▸ yr)
  · rw [show q=t.append r from rfl,Walk.support_append,List.length_append,List.length_tail,perm.length_eq]
    have := t.length_support
    omega
end Graph189MarkedCycleEntry
end

section
open SimpleGraph Finset
namespace Graph189MarkedRotation
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma rot {c : List V} (hc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
theorem jump {a b : V} (p : G.Walk a b) (hp : p.IsPath) {i j : ℕ}
    (order : i ≤ j) (valid : j+1 ≤ p.length) (pivot : G.Adj a (p.getVert (j+1))) :
    ∃ q : G.Walk (p.getVert i) b, q.IsPath ∧ q.support.length+(j-i)=p.support.length := by
  let l := (p.take i).reverse
  let r := p.drop (j+1)
  have disj : List.Disjoint l.support r.support := by
    have nd := hp.support_nodup
    have nd' : (p.support.take (i+1)++p.support.drop (i+1)).Nodup := by simpa using nd
    apply List.disjoint_left.mpr
    intro v vl vr
    have hl : v∈p.support.take (i+1) := by simpa [l,Walk.support_take] using vl
    have hr : v∈p.support.drop (j+1) := by
      simpa [r,Walk.drop_support_eq_support_drop_min,Nat.min_eq_left valid] using vr
    exact List.disjoint_left.mp nd'.disjoint hl ((List.drop_sublist_drop_left _ (by omega : i+1 ≤ j+1)).subset hr)
  obtain ⟨q,hq,qs⟩ := Graph189TwoCutSingleton.joined l (hp.take i).reverse r (hp.drop _) pivot disj
  refine ⟨q,hq,?_⟩
  rw [qs,List.length_append,Walk.length_support,Walk.length_support,Walk.length_support]
  have hl : l.length=i := by simp [l,Walk.take_length,Nat.min_eq_left (show i ≤ p.length by omega)]
  have hr : r.length=p.length-(j+1) := Walk.drop_length _ _
  omega
def pivots {a b : V} (p : G.Walk a b) : Finset V := by
  classical
  exact ((range p.length).filter (fun j => G.Adj a (p.getVert (j+1)))).image p.getVert
theorem enough {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ q : G.Walk x y,q.IsPath → q.length ≤ p.length) :
    G.degree a≤(pivots p).card := by
  classical
  let N := G.neighborFinset a
  let idx (v : V) := p.support.idxOf v
  let pred (v : V) := p.getVert (idx v-1)
  have loc (v : V) (hv : v∈N) : 0 < idx v ∧ idx v ≤ p.length ∧ p.getVert (idx v)=v := by
    have e := (G.mem_neighborFinset _ _).mp hv
    have valid : idx v < p.support.length := List.idxOf_lt_length_iff.mpr (by
      by_contra outside
      have bound := longest (p.cons e.symm) (Walk.IsPath.mk' (by simp [outside,hp.support_nodup]))
      simp at bound)
    have eq := (Graph189ExteriorGap.get_at p valid).symm.trans (List.getElem_idxOf valid)
    refine ⟨?_,by have h := p.length_support; omega,eq⟩
    by_contra! no
    rw [show idx v=0 by omega,Walk.getVert_zero] at eq
    exact e.ne eq
  have inj : Set.InjOn pred (N:Set V) := by
    intro x hx y hy eq
    obtain ⟨i,lo,a⟩ := loc x hx
    obtain ⟨j,hi,b⟩ := loc y hy
    have l := hp.getVert_injOn (show idx x-1 ≤ p.length by omega) (show idx y-1 ≤ p.length by omega) eq
    exact a.symm.trans ((congrArg p.getVert (show idx x=idx y by omega)).trans b)
  have inc : N.image pred⊆pivots p := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨i,lo,eq⟩ := loc v hv
    apply mem_image.mpr
    refine ⟨idx v-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,rfl⟩
    rw [show idx v-1+1=idx v by omega,eq]
    exact (G.mem_neighborFinset _ _).mp hv
  have count := card_le_card inc
  rw [card_image_of_injOn inj] at count
  exact count
theorem open_mark {a b : V} (p : G.Walk a b) (hp : p.IsPath) (close : G.Adj b a)
    (P : Finset V) (meet : ∃x∈P,x∈p.support) :
    ∃x∈P, ∃y, ∃q : G.Walk x y,q.IsPath ∧ q.support.length=p.support.length := by
  obtain ⟨x,xP,seen⟩ := meet
  obtain ⟨l,perm,chain,head⟩ := rot (G:=G) ⟨p.isChain_adj_support,by
    intro u hu v hv
    change p.support.getLast?=some u at hu
    change p.support.head?=some v at hv
    rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support] at hu
    rw [List.head?_eq_some_head p.support_ne_nil,p.head_support] at hv
    have ub := (Option.some.inj hu).symm
    have va := (Option.some.inj hv).symm
    simpa only [ub,va] using close⟩ seen
  have ne : l≠[] := by rintro rfl; simp at head
  let q := Walk.ofSupport l ne chain
  have supp : q.support=l := Walk.support_ofSupport ne chain
  have hx : l.head ne=x := by simpa [List.head?_eq_some_head ne] using head
  refine ⟨_,hx.symm ▸ xP,_,q,Walk.IsPath.mk' (by rw [supp]; exact perm.nodup_iff.mpr hp.support_nodup),?_⟩
  rw [supp,perm.length_eq]
theorem from_longest_with {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length)
    (P : Finset V) {loss : ℕ} (near : Fintype.card V ≤ p.support.length+loss)
    (room : Fintype.card V < G.degree a+G.degree b+P.card)
    (openCycle : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → G.Adj v u →
      Fintype.card V ≤ q.support.length+(loss+1) →
      ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(loss+1)) :
    ∃x∈P, ∃y, ∃q : G.Walk x y,q.IsPath ∧ Fintype.card V ≤ q.support.length+(loss+1) := by
  classical
  by_contra no
  have misses {x y : V} (s : G.Walk x y) (hs : s.IsPath)
      (len : p.support.length=s.support.length) : Disjoint (pivots s) P := by
    apply Finset.disjoint_left.mpr
    intro v hv vP
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨jr,e⟩ := mem_filter.mp hj
    have valid := mem_range.mp jr
    obtain ⟨r,hr,eq⟩ := jump s hs (le_rfl : j ≤ j) (by omega) e
    exact no ⟨_,vP,_,r,hr,by omega⟩
  have rev : p.support.length=p.reverse.support.length := by simp
  have c₁ := enough p hp longest
  have c₂ := enough p.reverse hp.reverse (fun q hq => by simpa using longest q hq)
  have meet : ¬ Disjoint (pivots p) (pivots p.reverse) := by
    intro dis
    have inc : pivots p∪pivots p.reverse⊆univ\P := by
      intro x hx
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with h|h
      · exact Finset.disjoint_left.mp (misses p hp rfl) h
      · exact Finset.disjoint_left.mp (misses p.reverse hp.reverse rev) h
    have count := card_le_card inc
    rw [card_union_of_disjoint dis,card_sdiff_of_subset (subset_univ P),card_univ] at count
    have cap := card_le_univ P
    omega
  obtain ⟨v,left,right⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨j,jh,jv⟩ := mem_image.mp left
  obtain ⟨i,ih,iv⟩ := mem_image.mp right
  obtain ⟨jr,first⟩ := mem_filter.mp jh
  obtain ⟨ir,last⟩ := mem_filter.mp ih
  rw [Walk.length_reverse] at ir
  have jl := mem_range.mp jr
  have il := mem_range.mp ir
  rw [Walk.getVert_reverse] at iv last
  have same : p.length-i=j := hp.getVert_injOn (by change p.length-i ≤ p.length; omega)
    (by change j ≤ p.length; omega) (iv.trans jv.symm)
  have step : 0 < j := by omega
  rw [show p.length-(i+1)=j-1 by omega] at last
  obtain ⟨q,hq,cost⟩ := jump p hp (show j-1 ≤ j by omega) (by omega) first
  have long : Fintype.card V ≤ q.support.length+(loss+1) := by omega
  exact no (openCycle q hq last long)
theorem from_longest {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length)
    (P : Finset V) {loss : ℕ} (near : Fintype.card V ≤ p.support.length+loss)
    (marks : loss+2 ≤ P.card) (room : Fintype.card V < G.degree a+G.degree b+P.card) :
    ∃x∈P, ∃y, ∃q : G.Walk x y,q.IsPath ∧ Fintype.card V ≤ q.support.length+(loss+1) := by
  classical
  apply from_longest_with p hp longest P near room
  intro u v q hq last long
  have contact : ∃x∈P,x∈q.support := by
    by_contra! absent
    have dis : Disjoint P q.support.toFinset := Finset.disjoint_left.mpr
      (fun x hx hy => absent x hx (List.mem_toFinset.mp hy))
    have count := card_le_univ (P∪q.support.toFinset)
    rw [card_union_of_disjoint dis,List.toFinset_card_of_nodup hq.support_nodup] at count
    omega
  obtain ⟨x,xP,y,r,hr,sz⟩ := open_mark q hq last P contact
  exact ⟨x,xP,y,r,hr,by omega⟩
theorem from_two_marks (P : Finset V) (marks : 2 ≤ P.card) {d : ℕ}
    (minimum : ∀ v,d ≤ G.degree v) (order : Fintype.card V≤2*d+1) :
    ∃x∈P, ∃y, ∃q : G.Walk x y,q.IsPath ∧ Fintype.card V ≤ q.support.length+1 := by
  classical
  obtain ⟨a,b,p,hp⟩ := Graph189PortPath.of_degree minimum order
  have len := hp.length_support
  apply from_longest p hp.isPath (loss:=0) _ P (by omega) marks
  · have := minimum a
    have := minimum b
    omega
  · intro _ _ q hq
    have s := hq.support_nodup.length_le_card
    have x := p.length_support
    have y := q.length_support
    omega
end Graph189MarkedRotation
end

section
open SimpleGraph Finset
namespace Graph189SidePathDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]
theorem longest_order (con : G.Connected) {d : ℕ} (positive : 1 ≤ d) (min : ∀ u, d ≤ G.degree u) :
    ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧ (∀ {a b}, ∀ q : G.Walk a b, q.IsPath → q.length ≤ p.length) ∧
      (p.support.length=Fintype.card V ∨ 2*d+1 ≤ p.support.length) := by
  classical
  letI : Nonempty V := con.nonempty
  obtain ⟨L,ne,nd,chain,maximal⟩ := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.exists_longest (G:=G)
  let p := Walk.ofSupport L ne chain
  have ps : p.support=L := Walk.support_ofSupport ne chain
  refine ⟨_,_,p,Walk.IsPath.mk' (by rwa [ps]),?_,?_⟩
  · intro a b q hq
    have bound := maximal q.support hq.support_nodup q.isChain_adj_support
    have m := p.length_support
    have k := q.length_support
    rw [ps] at m
    omega
  rw [ps]
  by_cases full : L.length=Fintype.card V
  · exact Or.inl full
  right
  have less := nd.length_le_card
  let x := L.head ne
  obtain ⟨v,edge⟩ := (G.degree_pos_iff_exists_adj x).mp (by have h:=min x; omega)
  have two := maximal [x,v] (by simpa using edge.ne) (by simpa using edge)
  have count := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.lemma4 con
    L ne nd chain maximal (by omega) (by simpa using two)).2.2.1
  have a := min (L.head ne)
  have b := min (L.getLast ne)
  omega
end Graph189SidePathDegree
end

section
open SimpleGraph Finset
namespace Graph189MarkedHighEnds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem marked_with_bonus (hc : G.Connected) (z : V) {d : ℕ} (low : 2 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (marks : P.Nonempty)
    (bonus : ℕ) (one : bonus≤1) (strong : ∀v,v≠z → v∉P → d+bonus ≤ G.degree v)
    (room : ∀a b : V,a≠z → b≠z → a∉P → b∉P → Fintype.card V < G.degree a+G.degree b+P.card) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(min (Fintype.card V-2*d) (max 1 (Fintype.card V-(2*d+bonus)))) := by
  classical
  obtain ⟨u,um⟩ := marks
  by_cases small : Fintype.card V≤2*d
  · obtain ⟨a,C,hC⟩ := Graph189FanCycle.small_cycle z low hc.preconnected (fun v ne => by have := high v ne; omega)
    let Q := C.rotate u (hC.mem_support u)
    have hQ : Q.IsHamiltonianCycle := hC.rotate (hC.mem_support u)
    have len := Q.length_dropLast_add_one hQ.isCycle.not_nil
    have eq := hQ.length_eq
    exact ⟨u,um,_,Q.dropLast,hQ.isCycle.isPath_dropLast,by rw [Walk.length_support]; omega⟩
  obtain ⟨L,nd,chain,three,first,last,maximal⟩ := Graph189FanCycle.longest_high_ends z low
  have ne : L≠[] := by rintro rfl; simp at three
  let p := Walk.ofSupport L ne chain
  have ps : p.support=L := Walk.support_ofSupport ne chain
  have hp : p.IsPath := Walk.IsPath.mk' (by rwa [ps])
  have start := high (L.head ne) (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq)))
  have finish := high (L.getLast ne) (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq)))
  have longest {a b : V} (r : G.Walk a b) (hr : r.IsPath) : r.length ≤ p.length := by
    have cmp := maximal r.support hr.support_nodup r.isChain_adj_support
    have left := p.length_support
    rw [ps] at left
    have right := r.length_support
    omega
  let allowable := min (Fintype.card V-2*d) (max 1 (Fintype.card V-(2*d+bonus)))
  change ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+allowable
  have span (short : L.length < Fintype.card V) := (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.lemma4 hc L ne nd chain maximal short (by omega)).2.2.1
  let loss := Fintype.card V-(2*d+1)
  have near : Fintype.card V ≤ p.support.length+loss := by
    rw [ps]
    dsimp [loss]
    by_cases all : L.length < Fintype.card V
    · have sum := span all
      omega
    omega
  have best : loss ≤ allowable := by dsimp [loss,allowable]; omega
  by_cases headMark : L.head ne∈P
  · exact ⟨_,headMark,_,p,hp,by omega⟩
  by_cases tailMark : L.getLast ne∈P
  · exact ⟨_,tailMark,_,p.reverse,hp.reverse,by simpa using (show Fintype.card V ≤ p.support.length+allowable by omega)⟩
  have near' : Fintype.card V ≤ p.support.length+(allowable-1) := by
    rw [ps]
    by_cases full : L.length < Fintype.card V
    · have sa := strong _ (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq))) headMark
      have sb := strong _ (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq))) tailMark
      have deg := span full
      dsimp [allowable]; omega
    omega
  have bound := Graph189MarkedRotation.from_longest_with p hp longest P near'  (room _ _
    (fun eq => first ((List.head?_eq_some_head ne).trans (congrArg some eq)))
    (fun eq => last ((List.getLast?_eq_some_getLast ne).trans (congrArg some eq))) headMark tailMark) (fun r hr close enough => by
      obtain ⟨v,t,ht,len⟩ := Graph189MarkedCycleEntry.enter hc u r hr close
      exact ⟨u,um,v,t,ht,by omega⟩)
  have cost : allowable-1+1=allowable := by dsimp [allowable]; omega
  rwa [cost] at bound
theorem marked_using_unmarked (hc : G.Connected) (z : V) {d : ℕ} (low : 2 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (marks : P.Nonempty)
    (room : ∀a b : V,a≠z → b≠z → a∉P → b∉P → Fintype.card V < G.degree a+G.degree b+P.card) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(Fintype.card V-2*d) := by
  simpa only [Nat.add_zero,Nat.min_eq_left (le_max_right 1 _)] using
    marked_with_bonus hc z low high P marks 0 (by decide)
      (fun v ne _ => by simpa using high v ne) room
theorem marked (hc : G.Connected) (z : V) {d : ℕ} (low : 2 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (marks : P.Nonempty)
    (room : Fintype.card V<2*d+P.card) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+(Fintype.card V-2*d) := by
  apply marked_using_unmarked hc z low high P marks
  intro a b ha hb _ _
  have := high a ha
  have := high b hb
  omega
end Graph189MarkedHighEnds
end

section
open SimpleGraph Finset
namespace Graph189DenseSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Route (G : SimpleGraph V) (W : Finset V) (u : V) (loss : ℕ) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ G.Adj u a ∧ (∀ v∈p.support, v∈W) ∧
    W.card ≤ p.support.length+loss
theorem retained (W T : Finset V) (closed : ∀ x∈W, ∀ y, G.Adj x y → y∉W → y∈T)
    (x : W) : G.degree x.val≤(G.induce (W:Set V)).degree x+T.card := by
  classical
  let N := (G.neighborFinset x.val).filter (fun y => y∈(W:Set V))
  have inc : G.neighborFinset x.val⊆N∪T := by
    intro y hy
    by_cases h : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_right _ (closed x.val x.property y ((G.mem_neighborFinset _ _).mp hy) h)
  have cnt := (card_le_card inc).trans (card_union_le N T)
  rw [G.card_neighborFinset_eq_degree] at cnt
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact cnt
end Graph189DenseSideRoute
end

section
open SimpleGraph Finset
namespace Graph189MarkedHighEnds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem leaf_with_bonus (hc : G.Connected) (z : V) {d u : ℕ} (bonus : ℕ) (bon : bonus≤1) (inc : d+bonus ≤ u) (three : 3 ≤ d) (positive : 1 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (marks : 2 ≤ P.card)
    (strong : ∀v,v≠z → v∉P → u ≤ G.degree v) (room : Fintype.card V<2*u+P.card) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length+min (max 1 (Fintype.card V-2*d)) (max 2 (Fintype.card V-(2*d+bonus))) := by
  classical
  by_cases low : 2 ≤ G.degree z
  · obtain ⟨x,xP,y,r,hr,sz⟩ := marked_with_bonus hc z low high P (card_pos.mp (by omega)) bonus bon (fun v vz no => inc.trans (strong v vz no))
      (fun a b ha hb am bm => by have := strong a ha am; have := strong b hb bm; omega)
    exact ⟨x,xP,y,r,hr,by omega⟩
  have one : G.degree z=1 := by omega
  obtain ⟨g,zg,only⟩ := degree_eq_one_iff_existsUnique_adj.mp one
  let W := (univ : Finset V).erase z
  let H := G.induce (W:Set V)
  let g' : W := ⟨g,mem_erase.mpr ⟨zg.ne.symm,mem_univ _⟩⟩
  have sz : W.card+1=Fintype.card V := by simpa [W] using card_erase_add_one (mem_univ z)
  have con : H.Connected := by
    let _ : Nonempty W := ⟨g'⟩
    apply SimpleGraph.Connected.mk
    apply hc.preconnected.induce_of_degree_eq_one
    intro x outside
    have eq : x=z := by simpa [W] using outside
    subst x
    intro a ha b hb
    exact (only a ha).trans (only b hb).symm
  have nz (v : W) : v.val≠z := (mem_erase.mp v.property).1
  have same (v : W) (ne : v≠g') : G.degree v.val=H.degree v := by
    rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
    have sub : (G.neighborFinset v.val).filter (fun w => w∈(W:Set V))=G.neighborFinset v.val := filter_eq_self.mpr (by
      intro w hw
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      rintro rfl
      exact ne (Subtype.ext (only _ ((G.mem_neighborFinset _ _).mp hw).symm)))
    rw [sub,G.card_neighborFinset_eq_degree]
  have gtwo : 2 ≤ H.degree g' := by
    have h := Graph189DenseSideRoute.retained (G:=G) W {z} (fun _ _ v _ vm => by simpa [W] using vm) g'
    rw [card_singleton] at h
    have hd := high g zg.ne.symm
    change G.degree g ≤ H.degree g'+1 at h
    omega
  have deg := H.degree_lt_card_verts g'
  change H.degree g' < Fintype.card W at deg
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let M := (P.erase z).subtype (fun v => v∈W)
  have mc : M.card=(P.erase z).card := by
    change ((P.erase z).subtype (fun v => v∈W)).card=_
    rw [card_subtype,filter_eq_self.mpr (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩)]
  have cnt : P.card ≤ M.card+1 := by
    by_cases here : z∈P
    · have e := card_erase_add_one here
      omega
    · rw [mc,erase_eq_of_notMem here]; omega
  have notMarked (v : W) (no : v∉M) : v.val∉P := fun h => no (mem_subtype.mpr (mem_erase.mpr ⟨nz v,h⟩))
  obtain ⟨a,am,b,Q,hQ,len⟩ := marked_with_bonus (G:=H) con g' gtwo
    (fun v ne => (high v.val (nz v)).trans_eq (same v ne)) M (card_pos.mp (by omega)) bonus bon
    (fun v ne no => (inc.trans (strong v.val (nz v) (notMarked v no))).trans_eq (same v ne))
    (fun a b ha hb am bm => by
      have left := (strong a.val (nz a) (notMarked a am)).trans_eq (same a ha)
      have right := (strong b.val (nz b) (notMarked b bm)).trans_eq (same b hb)
      change Fintype.card W < _
      rw [Fintype.card_coe]; omega)
  let f := (Embedding.induce (G:=G) (W:Set V)).toHom
  refine ⟨f a,show f a∈P from (mem_erase.mp (mem_subtype.mp am)).2,f b,Q.map f,hQ.map Subtype.val_injective,?_⟩
  change Fintype.card W ≤ Q.support.length+min (Fintype.card W-2*d) (max 1 (Fintype.card W-(2*d+bonus))) at len
  rw [Fintype.card_coe] at len
  rw [Walk.support_map,List.length_map]
  omega
end Graph189MarkedHighEnds
end

section
open SimpleGraph Finset
namespace Graph189DenseRootedRoute
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma rot {c : List V} (hc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
theorem from_vertex [Nontrivial V] [DecidableRel G.Adj] (start : V) {d : ℕ}
    (minimum : ∀ v, d ≤ G.degree v) (order : Fintype.card V≤2*d) :
    ∃ y, ∃ q : G.Walk start y, q.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp⟩ := Graph189PortPath.of_degree minimum (by omega)
  let l := p.support
  have hne : l≠[] := p.support_ne_nil
  have hlnd : l.Nodup := hp.isPath.support_nodup
  have hlch : l.IsChain G.Adj := p.isChain_adj_support
  let q0 := l.head hne
  let z := l.getLast hne
  have ext_head (y : V) (_ : G.Adj q0 y) : y∈l := hp.mem_support y
  have ext_last (y : V) (_ : G.Adj z y) : y∈l := hp.mem_support y
  have size : l.length=Fintype.card V := hp.length_support
  have h2 : 2 ≤ l.length := size.trans_ge (Fintype.one_lt_card (α:=V))
  have hl_ne := hne
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  have htwo : 2 ≤ m := h2
  have hneEnds : q0 ≠ z := by
    intro he
    have ieq : l[0]'(by omega) = l[m-1]'(by omega) := by
      rw [← List.getD_eq_getElem (d := q0), ← List.getD_eq_getElem (d := q0), hq0, hz]
      exact he
    have hh := hlnd.getElem_inj_iff.mp ieq
    omega
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  obtain ⟨j,hjS,hjT⟩ : ∃ j, j∈S ∧ j∈T := by
    by_contra! dis
    have sep := Finset.disjoint_left.mpr dis
    have sub : S∪T⊆range (m-1) := union_subset (filter_subset _ _) (filter_subset _ _)
    have count := card_le_card sub
    rw [card_union_of_disjoint sep,card_range] at count
    have left := minimum q0
    have right := minimum z
    omega
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  obtain ⟨v,perm,chain,head⟩ := rot hcyc (hperm.mem_iff.mpr (hp.mem_support start))
  have ne : v≠[] := by rintro rfl; simp at head
  let q := Walk.ofSupport v ne chain
  have supp : q.support=v := Walk.support_ofSupport ne chain
  have path : q.IsPath := Walk.IsPath.mk' (by rw [supp]; exact perm.nodup_iff.mpr hcnd)
  have ham : q.IsHamiltonian := path.isHamiltonian_of_mem (fun w => by
    rw [supp]
    exact (perm.trans hperm).mem_iff.mpr (hp.mem_support w))
  have ident : v.head ne=start := by simpa [List.head?_eq_some_head ne] using head
  subst start
  exact ⟨_,q,ham⟩
end Graph189DenseRootedRoute
end

section
open SimpleGraph Finset
namespace Graph189MarkedHighEnds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem short_marked (hc : G.Connected) (z : V) {d : ℕ} (three : 3 ≤ d) (pos : 1 ≤ G.degree z)
    (high : ∀v,v≠z → d ≤ G.degree v) (P : Finset V) (non : P.Nonempty)
    (leaf : G.degree z=1 → z∈P) (sz : Fintype.card V+1≤2*d) :
    ∃x∈P, ∃y, ∃r : G.Walk x y,r.IsPath ∧ Fintype.card V ≤ r.support.length := by
  classical
  by_cases two : 2 ≤ G.degree z
  · obtain ⟨x,xP,y,r,hr,len⟩ := marked hc z two high P non (by omega)
    exact ⟨x,xP,y,r,hr,by omega⟩
  obtain ⟨g,edge⟩ := (G.degree_pos_iff_exists_adj z).mp pos
  let W := (univ:Finset V).erase z
  let H := G.induce (W:Set V)
  let start : W := ⟨g,mem_erase.mpr ⟨edge.ne.symm,mem_univ _⟩⟩
  have count : W.card+1=Fintype.card V := by simpa [W] using card_erase_add_one (mem_univ z)
  have reg (v : W) : d-1 ≤ H.degree v := by
    have h := high v.val (mem_erase.mp v.property).1
    have drop := Graph189DenseSideRoute.retained (G:=G) W {z} (fun _ _ x _ miss => by simpa [W] using miss) v
    rw [card_singleton] at drop
    change G.degree v.val ≤ H.degree v+1 at drop
    omega
  have fit := H.degree_lt_card_verts start
  change H.degree start < Fintype.card W at fit
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by have := reg start; omega)
  obtain ⟨y,q,hq⟩ := Graph189DenseRootedRoute.from_vertex (G:=H) start reg (by change Fintype.card W≤2*(d-1); rw [Fintype.card_coe]; omega)
  let f := (Embedding.induce (G:=G) (W:Set V)).toHom
  let r := q.map f
  have fresh : z∉r.support := by
    rw [show r.support=q.support.map f from Walk.support_map _ _]
    rintro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    exact (mem_erase.mp v.property).1 eq
  have e : G.Adj z (f start) := edge
  refine ⟨z,leaf (by omega),f y,r.cons e,(Walk.cons_isPath_iff e r).mpr ⟨hq.isPath.map Subtype.val_injective,fresh⟩,?_⟩
  have len := hq.length_support
  change q.support.length=Fintype.card W at len
  rw [Fintype.card_coe] at len
  change Fintype.card V ≤ r.support.length+1
  rw [show r.support=q.support.map f from Walk.support_map _ _,List.length_map]
  omega
end Graph189MarkedHighEnds
end

section
namespace Graph189SupportClassification
def OneDifference {ι α : Type*} (H : ι → α → Prop) : Prop :=
  ∀ i j a b, H i a → ¬ H j a → H i b → ¬ H j b → a = b
theorem classify {ι α : Type*} {H : ι → α → Prop} (h : OneDifference H) :
    (∀ i a b, H i a → (∃ j, ¬ H j a) → H i b → (∃ j, ¬ H j b) → a = b) ∨
    (∀ i a b, (∃ j, H j a) → ¬ H i a → (∃ j, H j b) → ¬ H i b → a = b) := by
  classical
  by_cases singles : ∀ i a b, H i a → (∃ j, ¬ H j a) → H i b → (∃ j, ¬ H j b) → a = b
  · exact Or.inl singles
  right
  push Not at singles
  obtain ⟨p,x,y,hpx,⟨q,hqx⟩,hpy,⟨r,hry⟩,hxy⟩ := singles
  have keepQ {z} (hz : H p z) (hne : x ≠ z) : H q z := by
    by_contra hz'
    exact hne (h p q x z hpx hqx hz hz')
  have keepR {z} (hz : H p z) (hne : y ≠ z) : H r z := by
    by_contra hz'
    exact hne (h p r y z hpy hry hz hz')
  have hqy := keepQ hpy hxy
  have hrx := keepR hpx hxy.symm
  have outside {z} (hz : ∃ t, H t z) (hpz : ¬ H p z) : H q z ∧ H r z := by
    obtain ⟨t,htz⟩ := hz
    have hxz : x ≠ z := fun he => hpz (he ▸ hpx)
    have hyz : y ≠ z := fun he => hpz (he ▸ hpy)
    have transfer : H q z ↔ H r z := by
      constructor
      · intro hqz
        by_contra hrz
        exact hyz (h q r y z hqy hry hqz hrz)
      · intro hrz
        by_contra hqz
        exact hxz (h r q x z hrx hqx hrz hqz)
    by_contra denied
    have hqz : ¬ H q z := fun hqz => denied ⟨hqz,transfer.mp hqz⟩
    have hrz : ¬ H r z := fun hrz => hqz (transfer.mpr hrz)
    have htx : ¬ H t x := fun htx => hxz (h t q x z htx hqx htz hqz)
    have hty : ¬ H t y := fun hty => hyz (h t r y z hty hry htz hrz)
    exact hxy (h p t x y hpx htx hpy hty)
  have contain {i z} (hz : ∃ t, H t z) (hpz : ¬ H p z) (hiz : ¬ H i z) :
      ∀ v, H p v → H i v := by
    obtain ⟨hqz,hrz⟩ := outside hz hpz
    intro v hpv
    have hvz : v ≠ z := fun he => hpz (he ▸ hpv)
    by_contra hiv
    by_cases hxv : x = v
    · subst v
      exact hvz (h r i x z hrx hiv hrz hiz)
    · exact hvz (h q i v z (keepQ hpv hxv) hiv hqz hiz)
  intro i a b ha hia hb hib
  by_cases hpa : H p a
  · by_cases hpb : H p b
    · exact h p i a b hpa hia hpb hib
    · exact (hia (contain hb hpb hib a hpa)).elim
  · by_cases hpb : H p b
    · exact (hib (contain ha hpa hia b hpb)).elim
    · exact h q p a b (outside ha hpa).1 hpa (outside hb hpb).1 hpb
end Graph189SupportClassification
end

section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
theorem classify (A S : Finset V)
    (close : ∀ i ∈ A, ∀ j ∈ A, (support G S i \ support G S j).card ≤ 1) :
    (∀ i ∈ A, ((support G S i).filter (fun z => ∃ j ∈ A, ¬ G.Adj j z)).card ≤ 1) ∨
    (∀ i ∈ A, (S.filter (fun z => ¬ G.Adj i z ∧ ∃ j ∈ A, G.Adj j z)).card ≤ 1) := by
  classical
  let H (i : ↥A) (a : ↥S) := G.Adj i.val a.val
  have near : Graph189SupportClassification.OneDifference H := by
    intro i j a b hia hja hib hjb
    apply Subtype.ext
    apply (card_le_one_iff.mp (close i.val i.property j.val j.property))
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨a.property,hia⟩,fun ha => hja (mem_filter.mp ha).2⟩
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨b.property,hib⟩,fun hb => hjb (mem_filter.mp hb).2⟩
  rcases Graph189SupportClassification.classify near with small | large
  · left
    intro i hi
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,ja,hja,hnja⟩ := mem_filter.mp ha
    obtain ⟨hb,jb,hjb,hnjb⟩ := mem_filter.mp hb
    obtain ⟨has,hia⟩ := mem_filter.mp ha
    obtain ⟨hbs,hib⟩ := mem_filter.mp hb
    exact congrArg Subtype.val (small ⟨i,hi⟩ ⟨a,has⟩ ⟨b,hbs⟩ hia
      ⟨⟨ja,hja⟩,hnja⟩ hib ⟨⟨jb,hjb⟩,hnjb⟩)
  · right
    intro i hi
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨has,hnia,ja,hja,hja'⟩ := mem_filter.mp ha
    obtain ⟨hbs,hnib,jb,hjb,hjb'⟩ := mem_filter.mp hb
    exact congrArg Subtype.val (large ⟨i,hi⟩ ⟨a,has⟩ ⟨b,hbs⟩
      ⟨⟨ja,hja⟩,hja'⟩ hnia ⟨⟨jb,hjb⟩,hjb'⟩ hnib)
end Graph189PortLabels
end
