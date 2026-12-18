import Conjectures.ArxivProblems.BondyOffCycle.Part005

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/


section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

theorem crossing_length {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {i j : ℕ} (ij : i ≤ j) (hj : j < p.length)
    (blue : G.Adj (p.support.getD i x) y)
    (red : G.Adj x (p.support.getD (j+1) x)) :
    p.support.length - j + i ≤ m := by
  let l := p.support
  have len : l.length = p.length + 1 := p.length_support
  have hi : i < l.length := by omega
  have hj' : j+1 < l.length := by omega
  let a := l.take (i+1)
  let b := l.drop (j+1)
  have ha : a.getLast? = some (l.getD i x) := getLast?_take_getD hi
  have hb : b.getLast? = some y := by
    rw [List.getLast?_drop, if_neg (by omega : ¬l.length ≤ j+1)]
    exact List.getLast?_eq_some_getLast (p.support_ne_nil) |>.trans (by rw [Walk.getLast_support])
  have headA : a.head? = some x := by
    simp only [a, List.head?_take, Nat.add_one_ne_zero, if_false]
    change p.support.head? = some x
    rw [← p.cons_tail_support]; rfl
  have headB : b.head? = some (l.getD (j+1) x) := by
    simp only [b, List.head?_drop]
    exact getElem?_getD hj'
  have lengthEq : (a ++ b.reverse).length = p.support.length - j + i := by
    simp only [a,b,List.length_append,List.length_reverse,List.length_take,List.length_drop]
    change min (i+1) l.length + (l.length - (j+1)) = l.length - j + i
    omega
  by_cases large : 3 ≤ (a ++ b.reverse).length
  · have nd := hp.support_nodup
    have dis := List.disjoint_take_drop nd (show i+1 ≤ j+1 by omega)
    have simple : (a ++ b.reverse).Nodup := by
      rw [List.nodup_append]
      exact ⟨nd.sublist (List.take_sublist ..), List.nodup_reverse.mpr (nd.sublist (List.drop_sublist ..)),
        fun u hu v hv eq => dis hu (eq ▸ List.mem_reverse.mp hv)⟩
    have chain := p.isChain_adj_support
    have circ : CL G (a ++ b.reverse) := by
      refine ⟨chain_join (chain.take _) (chain.drop _) ha hb blue, ?_⟩
      intro u hu v hv
      rw [List.getLast?_append, List.getLast?_reverse, headB] at hu
      rw [List.head?_append, headA] at hv
      change some (l.getD (j+1) x) = some u at hu
      change some x = some v at hv
      rw [← Option.some.inj hu, ← Option.some.inj hv]
      exact red.symm
    obtain ⟨z,c,cycle,eq⟩ := cycle_of_CL _ simple circ large
    simpa only [eq,lengthEq] using limit z c cycle
  · omega

theorem endpoint_of_crossing [DecidableRel G.Adj] (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (large : m < p.support.length)
    (crossing : ∃ i j, i ≤ j ∧ j < p.length ∧ G.Adj (p.support.getD i x) y ∧
      G.Adj x (p.support.getD (j+1) x)) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  classical
  let l := p.support
  let R := (range p.length).filter (fun j => G.Adj x (l.getD (j+1) x))
  let B := (range p.length).filter (fun i => G.Adj (l.getD i x) y)
  have len : l.length = p.length + 1 := p.length_support
  have hR {j} : j ∈ R ↔ j < p.length ∧ G.Adj x (l.getD (j+1) x) := by simp [R]
  have hB {i} : i ∈ B ↔ i < p.length ∧ G.Adj (l.getD i x) y := by simp [B]
  have xcount : (G.neighborFinset x ∩ l.toFinset).card ≤ R.card := by
    apply le_trans (card_le_card (t := R.image (fun j => l.getD (j+1) x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨j,hj,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have h0 : l.getD 0 x = x := by change p.support.getD 0 x = x; rw [← p.cons_tail_support]; rfl
    have nz : j ≠ 0 := by rintro rfl; exact (G.mem_neighborFinset .. |>.mp adj).ne (h0.symm.trans hv)
    have e : j-1+1=j := by omega
    exact mem_image.mpr ⟨j-1,hR.mpr ⟨by omega,by rw [e,hv]; exact (G.mem_neighborFinset ..).mp adj⟩,by rwa [e]⟩
  have ycount : (G.neighborFinset y ∩ l.toFinset).card ≤ B.card := by
    apply le_trans (card_le_card (t := B.image (fun i => l.getD i x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨i,hi,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have last : l.getD p.length x = y := by
      rw [List.getD_eq_getElem _ _ (by omega), ← p.getVert_eq_support_getElem (le_refl _)]
      exact p.getVert_length
    have ne : i ≠ p.length := by
      rintro rfl
      exact (G.mem_neighborFinset .. |>.mp adj).ne (last.symm.trans hv)
    exact mem_image.mpr ⟨i,hB.mpr ⟨by omega, by rw [hv]; exact ((G.mem_neighborFinset ..).mp adj).symm⟩,hv⟩
  have dis : Disjoint R B := disjoint_left.mpr (by
    intro j hr hb
    have le := crossing_length p hp hm limit (le_refl j) (hR.mp hr).1 (hB.mp hb).2 (hR.mp hr).2
    have lt : j < p.support.length := by have := (hR.mp hr).1; rw [Walk.length_support]; omega
    omega)
  obtain ⟨i,j,hij,hj,hblue,hred⟩ := crossing
  have hiB : i ∈ B := hB.mpr ⟨by omega,hblue⟩
  have hjR : j ∈ R := hR.mpr ⟨hj,hred⟩
  let rights := R.filter (i ≤ ·)
  have jr : j ∈ rights := mem_filter.mpr ⟨hjR,hij⟩
  let r := rights.min' ⟨_,jr⟩
  have rmem : r ∈ rights := min'_mem .. 
  obtain ⟨rR,hir⟩ := mem_filter.mp rmem
  let lefts := B.filter (· ≤ r)
  have il : i ∈ lefts := mem_filter.mpr ⟨hiB,hir⟩
  let b := lefts.max' ⟨_,il⟩
  have bmem : b ∈ lefts := max'_mem ..
  obtain ⟨bB,hbr⟩ := mem_filter.mp bmem
  have hib : i ≤ b := le_max' _ _ il
  have sub : R ∪ B ⊆ range (b+1) ∪ Ico r p.length := by
    intro k hk
    by_cases low : k ≤ b
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    rcases mem_union.mp hk with h | h
    · exact mem_Ico.mpr ⟨min'_le _ _ (mem_filter.mpr ⟨h,by omega⟩ : k ∈ rights), (hR.mp h).1⟩
    · have high : r < k := by
        by_contra! e
        exact low (le_max' _ _ (mem_filter.mpr ⟨h,e⟩ : k ∈ lefts))
      exact mem_Ico.mpr ⟨high.le,(hB.mp h).1⟩
  have cells := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis, card_range, Nat.card_Ico] at cells
  have bound := crossing_length p hp hm limit hbr (hR.mp rR).1 (hB.mp bB).2 (hR.mp rR).2
  have hr := (hR.mp rR).1
  change (G.neighborFinset x ∩ l.toFinset).card + (G.neighborFinset y ∩ l.toFinset).card ≤ m
  rw [Walk.length_support] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem project_walk {W : Type*} (f : V → W) {u v : V} (p : G.Walk u v) :
    ∃ q : (G.map f).Walk (f u) (f v), ∀ z ∈ q.support, ∃ w ∈ p.support, f w = z := by
  classical
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y v e p ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases eq : f x = f y
    · refine ⟨q.copy eq.symm rfl, ?_⟩
      intro z hz
      rw [Walk.support_copy] at hz
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩
    · refine ⟨q.cons (map_adj_apply' e eq), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, rfl⟩
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩

theorem meets_separator {T U S : Finset V} (sep : Sep G T U S)
    {x y : V} (hx : x ∈ T) (hy : y ∈ U) (p : G.Walk x y) :
    ∃ w ∈ p.support, w ∈ S := by
  apply sep_chain sep p.isChain_adj_support
  · refine ⟨x,hx,?_⟩
    rw [← p.cons_tail_support]; rfl
  · exact ⟨y,hy,(List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])⟩

theorem anchored_connectors (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    let f := fun v => if v ∈ L then x else if v ∈ R then y else v
    ∃ P : Fin 2 → List V, (∀ i, ABP (G.map f) {x,a} {y,b} (P i) ∧
      (∀ z ∈ (P i).tail, z ∉ ({x,a}:Finset V)) ∧
      (∀ z ∈ (P i).dropLast, z ∉ ({y,b}:Finset V))) ∧
      ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  classical
  intro f
  apply menger_trim
  intro S sep
  by_contra! small
  have fy : f y = y := by simp [f,(show y ∉ L from fun h => disjoint_left.mp apart h hy),hy]
  have fx : f x = x := by simp [f,hx]
  have fixed (z : V) (hz : z ∈ mid.support) : f z = z := by
    obtain ⟨hl,hr⟩ := outside z hz
    simp [f,hl,hr]
  by_cases port : x ∈ S ∨ y ∈ S
  · obtain ⟨q,hq⟩ := project_walk f mid
    have ha := fixed a mid.start_mem_support
    have hb := fixed b mid.end_mem_support
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by simp [ha] : f a ∈ ({x,a}:Finset V))
      (by simp [hb] : f b ∈ ({y,b}:Finset V)) q
    obtain ⟨w,hw,rfl⟩ := hq z hz
    rw [fixed w hw] at hs
    obtain ⟨hl,hr⟩ := outside w hw
    have same {v} (hv : v ∈ S) : w=v := by
      by_contra ne
      have n := card_le_card (show ({w,v}:Finset V) ⊆ S by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      rw [card_pair ne] at n
      omega
    rcases port with h | h
    · exact hl (same h ▸ hx)
    · exact hr (same h ▸ hy)
  · push Not at port
    obtain ⟨p⟩ := (conn.2 S small).preconnected ⟨x,port.1⟩ ⟨y,port.2⟩
    let w := p.map (Embedding.induce (G := G) ((S:Set V)ᶜ)).toHom
    obtain ⟨q,hq⟩ := project_walk f w
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by change f x ∈ ({x,a}:Finset V); simp [fx])
      (by change f y ∈ ({y,b}:Finset V); simp [fy]) q
    obtain ⟨v,hv,rfl⟩ := hq z hz
    have clear : v ∉ S := by
      change v ∈ (p.map _).support at hv
      rw [Walk.support_map] at hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact z.2
    by_cases hl : v ∈ L
    · exact port.1 (by simpa [f,hl] using hs)
    by_cases hr : v ∈ R
    · exact port.2 (by simpa [f,hl,hr] using hs)
    exact clear (by simpa [f,hl,hr] using hs)

theorem lift_chain {W : Type*} (f : V → W) :
    ∀ l : List W, l.IsChain (G.map f).Adj →
      (∀ z ∈ l, ∃ w, f w = z) →
      (∀ z ∈ l.tail.dropLast, ∀ u v, f u = z → f v = z → u = v) →
      ∃ q : List V, q.IsChain G.Adj ∧ q.map f = l
  | [],_,_,_ => ⟨[], List.isChain_nil,rfl⟩
  | [z],_,image,_ => by
    obtain ⟨w,hw⟩ := image z (by simp)
    exact ⟨[w],List.isChain_singleton _,by simp [hw]⟩
  | [x,y],chain,_,_ => by
    have adj := (List.isChain_cons_cons.mp chain).1
    obtain ⟨_,u,v,e,rfl,rfl⟩ := (map_adj' f G x y).mp adj
    exact ⟨[u,v],by simpa using e,rfl⟩
  | x :: y :: z :: t,chain,image,one => by
    obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨q,hq,mapq⟩ := lift_chain f (y::z::t) rest
      (fun v hv => image v (List.mem_cons_of_mem _ hv))
      (fun v hv => one v (List.mem_cons_of_mem y hv))
    obtain ⟨_,u,v,e,hu,hv⟩ := (map_adj' f G x y).mp adj
    cases q with
    | nil => simp at mapq
    | cons w q =>
      have e1 := (List.cons.inj mapq).1
      have vy := one y (by simp) v w hv e1
      exact ⟨u::w::q,List.isChain_cons_cons.mpr ⟨vy ▸ e,hq⟩,by rw [List.map_cons,mapq,hu]⟩

theorem anchored_paths (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    ∃ P : Fin 2 → List V,
      (∀ i, ABP G (insert a L) (insert b R) (P i) ∧
        (∀ z ∈ (P i).tail, z ∉ insert a L) ∧ (∀ z ∈ (P i).dropLast, z ∉ insert b R)) ∧
      (∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) ∧
      (∃ i, (P i).head? = some a) ∧ (∃ i, (P i).getLast? = some b) := by
  classical
  let f := fun v => if v ∈ L then x else if v ∈ R then y else v
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  have noY : y ∉ L := fun h => disjoint_left.mp apart h hy
  have xy : x ≠ y := fun eq => noY (eq ▸ hx)
  have one {z w : V} (hz : z ≠ x) (hz' : z ≠ y) (eq : f w=z) : w=z := by
    dsimp [f] at eq
    split_ifs at eq with h h
    · exact (hz eq.symm).elim
    · exact (hz' eq.symm).elim
    · exact eq
  have left {v} : f v ∈ ({x,a}:Finset V) ↔ v ∈ insert a L := by
    by_cases hl : v ∈ L
    · simp [f,hl]
    by_cases hr : v ∈ R
    · have va : v ≠ a := fun eq => ha.2 (eq ▸ hr)
      have ya : y ≠ a := fun eq => ha.2 (eq ▸ hy)
      simp [f,hl,hr,xy.symm,va,ya]
    · have vx : v ≠ x := fun eq => hl (eq ▸ hx)
      simp [f,hl,hr,vx]
  have right {v} : f v ∈ ({y,b}:Finset V) ↔ v ∈ insert b R := by
    by_cases hl : v ∈ L
    · have vr : v ∉ R := fun h => disjoint_left.mp apart hl h
      have vb : v ≠ b := fun eq => hb.1 (eq ▸ hl)
      have xb : x ≠ b := fun eq => hb.1 (eq ▸ hx)
      simp [f,hl,vr,xy,vb,xb]
    by_cases hr : v ∈ R
    · simp [f,hl,hr]
    · have vy : v ≠ y := fun eq => hr (eq ▸ hy)
      simp [f,hl,hr,vy]
  obtain ⟨Q,props,dis⟩ := anchored_connectors conn L R apart hx hy mid outside
  have hq (i : Fin 2) : ABP (G.map f) {x,a} {y,b} (Q i) := (props i).1
  have lift (i : Fin 2) : ∃ p : List V, p.IsChain G.Adj ∧ p.map f = Q i := by
    apply lift_chain f _ (hq i).2.1
    · intro z hz
      by_cases far : z=x ∨ z=y
      · rcases far with eq | eq
        · exact ⟨x,by simp [f,hx,eq]⟩
        · exact ⟨y,by simp [f,noY,hy,eq]⟩
      by_cases interior : z ∈ (Q i).tail
      · obtain ⟨u,hu⟩ := (hq i).2.2.1
        obtain ⟨hu,head⟩ := hu
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        have ch := (hq i).2.1
        rw [eq] at ch interior
        have step : ∀ t : List V, ∀ u, (u::t).IsChain (G.map f).Adj →
            ∀ z ∈ t, ∃ w, f w = z := by
          intro t
          induction t with
          | nil => simp
          | cons v t ih =>
            intro u chain z hz
            obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
            rcases List.mem_cons.mp hz with rfl | hz
            · obtain ⟨_,u',v',_,_,e⟩ := (map_adj' f G u z).mp adj
              exact ⟨v',e⟩
            · exact ih v rest z hz
        exact step t u ch z interior
      · obtain ⟨u,hu,head⟩ := (hq i).2.2.1
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        rw [eq] at hz interior
        have same := (List.mem_cons.mp hz).resolve_right interior
        subst z
        rcases mem_insert.mp hu with eu | hu
        · exact ⟨x,by simp [f,hx,eu]⟩
        · have e := mem_singleton.mp hu
          exact ⟨a,by simp [f,ha,e]⟩
    · intro z hz u v hu hv
      have lt := (props i).2.1 z (List.mem_of_mem_dropLast hz)
      have rt := (props i).2.2 z (by
        have h : (Q i).tail.dropLast = (Q i).dropLast.tail := by
          cases Q i with
          | nil => rfl
          | cons z t => cases t <;> rfl
        exact List.mem_of_mem_tail (h ▸ hz))
      have nx : z ≠ x := fun e => lt (e ▸ mem_insert_self ..)
      have ny : z ≠ y := fun e => rt (e ▸ mem_insert_self ..)
      exact (one nx ny hu).trans (one nx ny hv).symm
  choose P ch mapP using lift
  have toQ {i z} (h : z ∈ P i) : f z ∈ Q i := mapP i ▸ List.mem_map_of_mem h
  have path (i) : ABP G (insert a L) (insert b R) (P i) := by
    obtain ⟨nd,_,⟨u,hu,head⟩,⟨v,hv,last⟩⟩ := hq i
    rw [← mapP i,List.head?_map] at head
    rw [← mapP i,List.getLast?_map] at last
    obtain ⟨u',head',eq⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨v',last',eq'⟩ := Option.map_eq_some_iff.mp last
    exact ⟨List.Nodup.of_map f (mapP i ▸ nd),ch i,⟨u',left.mp (eq ▸ hu),head'⟩,
      ⟨v',right.mp (eq' ▸ hv),last'⟩⟩
  have disP (i j) (ne : i ≠ j) (z) (hi : z ∈ P i) (hj : z ∈ P j) : False :=
    dis i j ne _ (toQ hi) (toQ hj)
  refine ⟨P,fun i => ⟨path i,?_,?_⟩,disP,?_,?_⟩
  · intro z hz h
    apply (props i).2.1 (f z) _ (left.mpr h)
    rw [← mapP i, ← List.map_tail]
    exact List.mem_map_of_mem hz
  · intro z hz h
    apply (props i).2.2 (f z) _ (right.mpr h)
    rw [← mapP i, ← List.map_dropLast]
    exact List.mem_map_of_mem hz
  · by_contra! neg
    have all (i : Fin 2) : x ∈ Q i := by
      obtain ⟨v,h,head⟩ := (path i).2.2.1
      have vl := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ head))
      have := toQ (List.mem_of_head? head)
      simpa [f,vl] using this
    exact dis 0 1 (by decide) x (all 0) (all 1)
  · by_contra! neg
    have all (i : Fin 2) : y ∈ Q i := by
      obtain ⟨v,h,last⟩ := (path i).2.2.2
      have vr := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ last))
      have nl : v ∉ L := fun hl => disjoint_left.mp apart hl vr
      have := toQ (List.mem_of_getLast? last)
      simpa [f,nl,vr] using this
    exact dis 0 1 (by decide) y (all 0) (all 1)

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem walk_with_support {l : List V} (chain : l.IsChain G.Adj)
    {x y : V} (head : l.head? = some x) (last : l.getLast? = some y) :
    ∃ w : G.Walk x y, w.support = l := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨v,w,hw,hv⟩ := walk_of_chain t x chain
  rw [last] at hv
  cases Option.some.inj hv
  exact ⟨w,hw⟩

theorem interval_spokes {l : List V} {x a u : V} (simple : l.Nodup)
    (chain : l.IsChain G.Adj) (head : l.head? = some x) (last : l.getLast? = some a)
    (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧ x ∈ w.support ∧
      ∀ z ∈ l, G.Adj x z → z ∈ w.support := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hu
  have eq : s ++ u::t = (s ++ [u]) ++ t := by simp
  have ht : t ≠ [] := by
    intro e
    rw [e] at last
    simp at last
    exact ne last
  have endT : t.getLast? = some a := by
    rw [eq,List.getLast?_append_of_ne_nil _ ht] at last
    exact last
  obtain ⟨d,v,e,split,adj,skip⟩ := exists_first (G.Adj x) t
    ⟨a,List.mem_of_getLast? endT,spoke⟩
  let left := s ++ [u]
  let right := v :: e
  have parts : s ++ u::t = left ++ (d ++ right) := by simp [left,right,split]
  rw [parts] at simple chain head last
  obtain ⟨ndL,_,dis⟩ := List.nodup_append.mp simple
  have ndR := (List.nodup_append.mp (List.nodup_append.mp simple).2.1).2.1
  have nr : right ≠ [] := List.cons_ne_nil v e
  have nl : left ≠ [] := by simp [left]
  have hl : left.head? = some x := by
    rwa [List.head?_append_of_ne_nil _ nl] at head
  have hr : right.getLast? = some a := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp [right]),List.getLast?_append_of_ne_nil _ nr] at last
  let route := left.reverse ++ right
  have rchain : route.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨chain_rev chain.left_of_append,
      chain.right_of_append.right_of_append,?_⟩
    intro z hz w hw
    rw [List.getLast?_reverse,hl] at hz
    change some v = some w at hw
    rwa [← Option.some.inj hz, ← Option.some.inj hw]
  have rnd : route.Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr ndL,ndR,fun z hz w hw eq => dis z (List.mem_reverse.mp hz)
      w (List.mem_append_right d hw) eq⟩
  have rh : route.head? = some u := by simp [route,left,List.head?_append,List.head?_reverse]
  have rt : route.getLast? = some a := by simpa [route,List.getLast?_append_of_ne_nil _ nr] using hr
  obtain ⟨w,hw⟩ := walk_with_support rchain rh rt
  refine ⟨w,Walk.IsPath.mk' (hw ▸ rnd),?_,?_,?_⟩
  · intro z hz
    rw [hw] at hz
    rw [parts]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mp h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  · rw [hw]; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_head? hl))
  · intro z hz hadj
    rw [parts] at hz
    rw [hw]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mpr h)
    rcases List.mem_append.mp h with h | h
    · exact (skip z h hadj).elim
    · exact List.mem_append_right _ h

theorem interval_priced [DecidableRel G.Adj] {S : Finset V} {l : List V} {x a u : V}
    (simple : l.Nodup) (chain : l.IsChain G.Adj) (head : l.head? = some x)
    (last : l.getLast? = some a) (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a)
    (covers : ∀ z ∈ S, G.Adj x z → z ∈ l) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧
      (G.neighborFinset x ∩ S).card ≤ w.length := by
  obtain ⟨w,hw,hsub,hx,neighbors⟩ := interval_spokes simple chain head last spoke hu ne
  refine ⟨w,hw,hsub,?_⟩
  have sub : insert x (G.neighborFinset x ∩ S) ⊆ w.support.toFinset := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact List.mem_toFinset.mpr hx
    obtain ⟨adj,mem⟩ := mem_inter.mp hz
    have hadj := (G.mem_neighborFinset ..).mp adj
    exact List.mem_toFinset.mpr (neighbors z (covers z mem hadj) hadj)
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp),List.toFinset_card_of_nodup hw.support_nodup,
    Walk.length_support] at c
  omega

theorem start_clear {u v : V} {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have nd := hp.support_nodup
  rw [← p.cons_tail_support] at nd
  exact (List.nodup_cons.mp nd).1

theorem connector_cycle_bound {s a b t : V} (left : G.Walk s a) (inner : G.Walk a b)
    (right : G.Walk b t) (outer : G.Walk s t) (hl : left.IsPath) (hi : inner.IsPath)
    (hr : right.IsPath) (ho : outer.IsPath) (A B : Finset V)
    (inA : ∀ z ∈ left.support, z ∈ A) (inB : ∀ z ∈ right.support, z ∈ B)
    (ia : ∀ z ∈ inner.support, z ∈ A → z=a) (ib : ∀ z ∈ inner.support, z ∈ B → z=b)
    (oa : ∀ z ∈ outer.support, z ∈ A → z=s) (ob : ∀ z ∈ outer.support, z ∈ B → z=t)
    (apart : outer.support.Disjoint inner.support) (overlap : ∀ z ∈ A, z ∈ B → z=b)
    {m : ℕ} (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) :
    left.length + right.length ≤ m := by
  by_contra! bad
  have li := OMA.CycleIncidence.join_simple hl hi (by
    intro z hz hz'
    exact start_clear hi (ia z (List.mem_of_mem_tail hz') (inA z hz) ▸ hz'))
  have lir := OMA.CycleIncidence.join_simple li hr (by
    intro z hz hz'
    have hB := inB z (List.mem_of_mem_tail hz')
    rcases (left.mem_support_append_iff inner).mp hz with h | h
    · exact start_clear hr (overlap z (inA z h) hB ▸ hz')
    · exact start_clear hr (ib z h hB ▸ hz'))
  let long := (left.append inner).append right
  have dis : long.support.tail.Disjoint outer.reverse.support.tail := by
    intro z hz hz'
    have hOuter : z ∈ outer.support := by simpa using List.mem_of_mem_tail hz'
    have h := List.mem_of_mem_tail hz
    rcases ((left.append inner).mem_support_append_iff right).mp h with h | h
    · rcases (left.mem_support_append_iff inner).mp h with h | h
      · have eq := oa z hOuter (inA z h)
        subst z
        exact start_clear (p := long) lir hz
      · exact apart hOuter h
    · exact start_clear ho.reverse (ob z hOuter (inB z h) ▸ hz')
  have big : 1 < long.length := by dsimp [long]; simp only [Walk.length_append]; omega
  have cycle := lir.isCycle_append ho.reverse dis (Or.inl big)
  have bound := limit _ _ cycle
  simp only [Walk.length_append,Walk.length_reverse] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

theorem separated_bound (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R)
    {dx dy : ℕ}
    (left : ∀ u ∈ L, ∃ p : G.Walk u a, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert a L) ∧ dx ≤ p.length)
    (right : ∀ v ∈ R, ∃ p : G.Walk v b, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert b R) ∧ dy ≤ p.length) :
    dx + dy ≤ m := by
  obtain ⟨P,props,dis,⟨i,hi⟩,⟨j,hj⟩⟩ := anchored_paths conn L R apart hx hy mid outside
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  let o : Fin 2 := if i=0 then 1 else 0
  have ne : o ≠ i := by fin_cases i <;> decide
  have ij : j=i ∨ j=o := by fin_cases i <;> fin_cases j <;> decide
  have realize (k : Fin 2) :
      ∃ s t, ∃ w : G.Walk s t, w.support = P k ∧ w.IsPath ∧ s ∈ insert a L ∧ t ∈ insert b R ∧
        (P k).head? = some s ∧ (P k).getLast? = some t ∧
        (∀ z ∈ w.support, z ∈ insert a L → z=s) ∧
        (∀ z ∈ w.support, z ∈ insert b R → z=t) := by
    obtain ⟨⟨nd,chain,⟨s,hs,head⟩,⟨t,ht,last⟩⟩,ta,db⟩ := props k
    obtain ⟨w,hw⟩ := walk_with_support chain head last
    refine ⟨s,t,w,hw,Walk.IsPath.mk' (hw ▸ nd),hs,ht,head,last,?_,?_⟩
    · intro z hz hzA
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp head
      rw [eq] at hz ta
      exact (List.mem_cons.mp hz).resolve_right (fun h => ta z h hzA)
    · intro z hz hzB
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq,List.dropLast_concat] at db
      rw [eq,List.mem_append,List.mem_singleton] at hz
      exact hz.resolve_left (fun h => db z h hzB)
  obtain ⟨s₁,t₁,p₁,ep₁,hp₁,hs₁,ht₁,head₁,last₁,ia,ib⟩ := realize i
  obtain ⟨s₀,t₀,p₀,ep₀,hp₀,hs₀,ht₀,head₀,last₀,oa,ob⟩ := realize o
  have sa := Option.some.inj (head₁.symm.trans hi)
  subst s₁
  have apartP : p₀.support.Disjoint p₁.support := by rw [ep₀,ep₁]; exact dis o i ne
  have ns : s₀ ≠ a := fun e => apartP p₀.start_mem_support (e ▸ p₁.start_mem_support)
  have nt : t₀ ≠ t₁ := fun e => apartP p₀.end_mem_support (e ▸ p₁.end_mem_support)
  obtain ⟨lp,hl,lA,dl⟩ := left s₀ ((mem_insert.mp hs₀).resolve_left ns)
  have endB : t₁=b ∨ t₀=b := by
    rcases ij with rfl | rfl
    · exact Or.inl (Option.some.inj (last₁.symm.trans hj))
    · exact Or.inr (Option.some.inj (last₀.symm.trans hj))
  obtain ⟨rp,hr,rB,dr⟩ : ∃ rp : G.Walk t₁ t₀, rp.IsPath ∧
      (∀ z ∈ rp.support, z ∈ insert b R) ∧ dy ≤ rp.length := by
    rcases endB with e | e
    · subst t₁
      obtain ⟨r,hr,hB,hL⟩ := right t₀ ((mem_insert.mp ht₀).resolve_left nt)
      exact ⟨r.reverse,hr.reverse,by simpa using hB,by simpa using hL⟩
    · subst t₀
      exact right t₁ ((mem_insert.mp ht₁).resolve_left nt.symm)
  have overlap (z) (hA : z ∈ insert a L) (hB : z ∈ insert b R) : z=t₁ := by
    rcases mem_insert.mp hA with e | h
    · subst z
      exact ib a p₁.start_mem_support hB
    rcases mem_insert.mp hB with e | h'
    · exact (hb.1 (e ▸ h)).elim
    · exact (disjoint_left.mp apart h h').elim
  exact (Nat.add_le_add dl dr).trans (connector_cycle_bound lp p₁ rp p₀ hl hp₁ hr hp₀
    (insert a L) (insert b R) lA rB ia ib oa ob apartP overlap hm limit)

theorem endpoint_of_split [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y a b : V} (p : G.Walk x y) (hp : p.IsPath) (L M R : List V)
    (eq : p.support = L ++ M ++ R) (leftHead : L.head? = some x)
    (rightLast : R.getLast? = some y) (first : M.head? = some a) (last : M.getLast? = some b)
    (xa : G.Adj x a) (yb : G.Adj y b)
    (xNeighbors : ∀ z ∈ p.support, G.Adj x z → z ∈ L ++ [a])
    (yNeighbors : ∀ z ∈ p.support, G.Adj y z → z ∈ R.reverse ++ [b]) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  have simple := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [eq] at simple chain
  have midSimple := (List.nodup_append.mp (List.nodup_append.mp simple).1).2.1
  have midChain := chain.left_of_append.right_of_append
  obtain ⟨mid,em⟩ := walk_with_support midChain first last
  have outside (z) (hz : z ∈ mid.support) : z ∉ L.toFinset ∧ z ∉ R.toFinset := by
    rw [em] at hz
    exact ⟨fun hl => (List.nodup_append.mp (List.nodup_append.mp simple).1).2.2
      z (List.mem_toFinset.mp hl) z hz rfl,
      fun hr => (List.nodup_append.mp simple).2.2 z (List.mem_append_right _ hz)
        z (List.mem_toFinset.mp hr) rfl⟩
  have apart : Disjoint L.toFinset R.toFinset := disjoint_left.mpr fun z hl hr =>
    (List.nodup_append.mp simple).2.2 z (List.mem_append_left _ (List.mem_toFinset.mp hl))
      z (List.mem_toFinset.mp hr) rfl
  apply separated_bound conn hm limit L.toFinset R.toFinset apart
    (List.mem_toFinset.mpr (List.mem_of_head? leftHead))
    (List.mem_toFinset.mpr (List.mem_of_getLast? rightLast)) mid outside
  · intro u hu
    obtain ⟨t,hM⟩ := List.head?_eq_some_iff.mp first
    have pre : L ++ [a] <+: L ++ M ++ R := ⟨t ++ R,by simp [hM]⟩
    have hd : (L ++ [a]).head? = some x := by simp [List.head?_append,leftHead]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (simple.sublist pre.sublist)
      (chain_pre chain pre) hd (by simp) xa (List.mem_append_left [a] (List.mem_toFinset.mp hu))
      (fun e => (outside a mid.start_mem_support).1 (e ▸ hu))
      (fun z hz hadj => xNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩
  · intro v hv
    obtain ⟨t,hM⟩ := List.getLast?_eq_some_iff.mp last
    have suf : b :: R <:+ L ++ M ++ R := ⟨L ++ t,by simp [hM,List.append_assoc]⟩
    have nd := List.nodup_reverse.mpr (simple.sublist suf.sublist)
    have ch := chain_rev (chain_sub chain suf.isInfix)
    have hd : (R.reverse ++ [b]).head? = some y := by
      simp [List.head?_append,List.head?_reverse,rightLast]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (by simpa using nd) (by simpa using ch)
      hd (by simp) yb (List.mem_append_left [b] (List.mem_reverse.mpr (List.mem_toFinset.mp hv)))
      (fun e => (outside b mid.end_mem_support).2 (e ▸ hv))
      (fun z hz hadj => yNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

theorem endpoint_bound [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) : EndpointBound G m := by
  classical
  intro x y p hp large
  let l := p.support
  let f := fun i => l.getD i x
  have len : l.length = p.length+1 := p.length_support
  have plen : 2 ≤ p.length := by rw [Walk.length_support] at large; omega
  have atIndex (i : ℕ) (h : i ≤ p.length) : f i = p.getVert i := by
    change p.support.getD i x = _
    rw [List.getD_eq_getElem _ _ (by rw [Walk.length_support]; omega), ← p.getVert_eq_support_getElem h]
  have head : l.head? = some x := by change p.support.head? = some x; rw [← p.cons_tail_support]; rfl
  have last : l.getLast? = some y :=
    (List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])
  have f0 : f 0 = x := (atIndex 0 (by omega)).trans p.getVert_zero
  have fn : f p.length = y := (atIndex _ le_rfl).trans p.getVert_length
  let X := (range l.length).filter (fun i => G.Adj x (f i))
  let Y := (range l.length).filter (fun i => G.Adj y (f i))
  have inX {i} : i ∈ X ↔ i < l.length ∧ G.Adj x (f i) := by simp [X]
  have inY {i} : i ∈ Y ↔ i < l.length ∧ G.Adj y (f i) := by simp [Y]
  have firstStep : 1 ∈ X := inX.mpr ⟨by omega,by
    rw [← f0,atIndex _ (by omega),atIndex _ (by omega)]
    exact p.adj_getVert_succ (by omega)⟩
  have lastStep : p.length-1 ∈ Y := inY.mpr ⟨by omega,by
    rw [atIndex _ (by omega)]
    have e := p.adj_getVert_succ (show p.length-1 < p.length by omega)
    rw [show p.length-1+1=p.length by omega] at e
    simpa only [p.getVert_length] using e.symm⟩
  let a := X.max' ⟨_,firstStep⟩
  let b := Y.min' ⟨_,lastStep⟩
  have ax : a ∈ X := max'_mem ..
  have by' : b ∈ Y := min'_mem ..
  obtain ⟨an,xa⟩ := inX.mp ax
  obtain ⟨bn,yb⟩ := inY.mp by'
  have a0 : 0 < a := le_max' _ _ firstStep
  have bl : b < p.length := (min'_le _ _ lastStep).trans_lt (by omega)
  by_cases cross : b < a
  · apply endpoint_of_crossing hm limit p hp large
    refine ⟨b,a-1,by omega,by omega,yb.symm,?_⟩
    rwa [show a-1+1=a by omega]
  have ab : a ≤ b := by omega
  let L := l.take a
  let M := (l.drop a).take (b-a+1)
  let R := l.drop (b+1)
  have eq : p.support = L ++ M ++ R := by
    change l = l.take a ++ (l.drop a).take (b-a+1) ++ l.drop (b+1)
    rw [List.append_assoc,show b+1=a+(b-a+1) by omega,← List.drop_drop,
      List.take_append_drop,List.take_append_drop]
  have hL : L.head? = some x := by simp [L,List.head?_take,Nat.ne_of_gt a0,head]
  have hR : R.getLast? = some y := by
    rw [List.getLast?_drop,if_neg (by omega : ¬l.length ≤ b+1)]
    exact last
  have hM : M.head? = some (f a) := by
    simp only [M,List.head?_take,Nat.add_one_ne_zero,if_false,List.head?_drop]
    exact getElem?_getD an
  have eM : M.getLast? = some (f b) := by
    rw [List.getLast?_eq_getElem?]
    simp only [M,List.length_take,List.length_drop,List.getElem?_take,List.getElem?_drop]
    rw [show min (b-a+1) (l.length-a)=b-a+1 by omega,if_pos (by omega),
      show a + (b-a+1-1) = b by omega]
    exact getElem?_getD bn
  apply endpoint_of_split conn hm limit p hp L M R eq hL hR hM eM xa yb
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have ix : i ∈ X := inX.mpr ⟨hi,by rwa [ei]⟩
    have le : i ≤ a := le_max' _ _ ix
    change z ∈ l.take a ++ [l.getD a x]
    rw [← take_succ_getD an]
    have bound : i < (l.take (a+1)).length := by simp; omega
    have mem := List.getElem_mem (l := l.take (a+1)) bound
    rw [List.getElem_take,← List.getD_eq_getElem (d := x)] at mem
    exact ei ▸ mem
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have iy : i ∈ Y := inY.mpr ⟨hi,by rwa [ei]⟩
    have le : b ≤ i := min'_le _ _ iy
    have bound : i-b < (l.drop b).length := by simp; omega
    have mem := List.getElem_mem (l := l.drop b) bound
    rw [List.getElem_drop,← List.getD_eq_getElem (d := x),show b+(i-b)=i by omega] at mem
    have mem : z ∈ l.drop b := ei ▸ mem
    rw [drop_getD (d := x) bn] at mem
    simpa [R,f,List.mem_append,or_comm] using mem

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.CycleIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem block_incidence (B : SimpleGraph V) [DecidableRel B.Adj] {v : V} (Q : B.Walk v v)
    (cycle : Q.IsCycle) (hm : 4 ≤ Q.length) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2) :
    ∃ a : Arms B (cycleRoots Q cycle), (∑ v ∈ a.reps, B.degree v) ≤ Q.length^2 ∧
      ∀ {t : ℕ} (A U : Fin t → Finset V) (g : Fin t → ℕ) (charge : V → ℕ) (δ loss : ℕ),
        (∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x) →
        (∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i) →
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        let missing := ∑ i, (a.reps \ A i).card
        (∑ i, 2*(Q.length - g i - 1)) ≤ missing ∧
        missing + Q.length*δ ≤ t*Q.length + Q.length^2 + loss := by
  obtain ⟨a,bill,rows⟩ := detour_incidence B Q cycle hm longest conn
    (fun X _ _ connected cap => OMA.CycleLinkage.endpoint_bound connected (by omega) cap)
  refine ⟨a,by omega,?_⟩
  intro t A U g charge δ loss dist bounds cost degrees
  obtain ⟨lo,hi⟩ := rows A U g charge δ loss dist bounds cost degrees
  exact ⟨lo,by omega⟩

theorem long_block_order (B : SimpleGraph V) [DecidableRel B.Adj] {v : V} (Q : B.Walk v v)
    (cycle : Q.IsCycle) (longest : B.circumference = Q.length) (conn : B.IsKConnected 2)
    {k t δ c n r s : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (kt : k ≤ t)
    (long : δ+1 ≤ Q.length+k) (A U : Fin t → Finset V) (g : Fin t → ℕ)
    (distinct : ∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x)
    (bounds : ∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i)
    (charges : ∀ T : Finset V, ∃ charge : V → ℕ, (∑ z ∈ T, charge z) ≤ r+s ∧
      ∀ z ∈ T, δ ≤ B.degree z + charge z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i + 2)) + 2*s ≤ c) (order : c + Fintype.card V + r ≤ n)
    (fan : ∀ i, Fintype.card V*(δ+2) ≤ Fintype.card V*(g i+2+t)+r+s) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let m := Q.length
  let b := Fintype.card V
  let L := fun i => g i+2
  let short := univ.filter (fun i => L i < k)
  have mcard : m ≤ b := by
    have le := cycle.support_nodup.length_le_card
    rw [List.length_tail,Walk.length_support] at le
    simpa [m,b] using le
  have sk {i} : i ∈ short ↔ L i < k := by simp [short]
  change δ+1 ≤ m+k at long
  change k ≤ m at km
  change (∑ i, L i) + 2*s ≤ c at arcs
  change c+b+r ≤ n at order
  change ∀ i, b*(δ+2) ≤ b*(L i+t)+r+s at fan
  by_cases few : short.card ≤ k
  · obtain ⟨K,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ short) few
      (by simpa using kt : k ≤ (univ : Finset (Fin t)).card)
    have hpart := sum_le_sum (s := K) (fun i _ => fan i)
    have hrest := sum_le_sum (s := univ \ K) (f := fun _ => k) (g := L) (fun i hi => by
      have h : i ∉ short := fun h => (mem_sdiff.mp hi).2 (sub h)
      exact le_of_not_gt (fun h' => h (sk.mpr h')))
    simp only [sum_const,size,nsmul_eq_mul,Nat.cast_id,Nat.mul_add,sum_add_distrib,
      ← Finset.mul_sum] at hpart
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset (subset_univ K),
      card_univ,Fintype.card_fin,size] at hrest
    have split := sum_sdiff (f := L) (subset_univ K)
    have hkb : k ≤ b := km.trans mcard
    have hkr := Nat.mul_le_mul_right r hkb
    have hks := Nat.mul_le_mul_right s hkb
    have pos : b*(δ+1) ≤ b*(b+k) := Nat.mul_le_mul_left _ (by omega)
    have hr := Nat.mul_le_mul_left b hrest
    have up := Nat.mul_le_mul_left b (show (∑ i, L i)+2*s+b+r ≤ n by omega)
    have tk : t-k+k=t := by omega
    have kk : k-1+1=k := by omega
    by_contra! fail
    have fail' := Nat.mul_le_mul_left b fail
    have bpos : 0 < b := by omega
    nlinarith only [hpart, hr, up, fail', hkr, hks, pos, bpos,
      congrArg (b*·) split, congrArg (fun z => b*k*z) tk,
      congrArg (fun z => b*k*z) kk]
  · obtain ⟨a,_,compare⟩ := block_incidence B Q cycle (by omega : 4 ≤ m) longest conn
    obtain ⟨charge,hcost,hdeg⟩ := charges a.reps
    obtain ⟨low,upper⟩ := compare A U g charge δ (r+s) distinct bounds hcost hdeg
    let P := ∑ i, (a.reps \ A i).card
    let D := ∑ i, (k-L i)
    change (∑ i, 2*(m-g i-1)) ≤ P at low
    change P+m*δ ≤ t*m+m^2+(r+s) at upper
    have per (i) : (if i ∈ short then 2*(m-k+1) else 0) + 2*(k-L i) ≤ 2*(m-g i-1) := by
      by_cases h : i ∈ short
      · have := sk.mp h
        dsimp [L] at *
        rw [if_pos h]; omega
      · have : k ≤ L i := le_of_not_gt (fun e => h (sk.mpr e))
        simp [h,Nat.sub_eq_zero_of_le this]
    have count := (sum_le_sum (s := univ) (fun i _ => per i)).trans low
    simp only [sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      sum_const,nsmul_eq_mul,Nat.cast_id] at count
    have row : short.card*(2*(m-k+1)) + 2*D ≤ P := by dsimp [D]; nlinarith only [count]
    have cap := sum_le_sum (s := univ) (f := fun _ => k) (g := fun i => L i+(k-L i))
      (fun i _ => by omega)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at cap
    change t*k ≤ (∑ i,L i) + D at cap
    have Jt : short.card ≤ t := by simpa using card_le_card (subset_univ short)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < short.card by omega)
    obtain ⟨w,hw,x,hx,ne⟩ := distinct i
    have half := half_cycle (cycleRoots Q cycle) Q cycle rfl (cycleRoots_cover Q cycle) conn ne (g i)
      (bounds i w hw x hx)
    have le2 : m ≤ 2*k := by have si := sk.mp hi; change g i + 2 < k at si; change m ≤ 2*g i at half; omega
    have len : t*k+2*s+b+r ≤ n+D := by omega
    have h1 := Int.mul_nonneg (show (0:ℤ) ≤ 2*k-m by omega)
      (show (0:ℤ) ≤ (t:ℤ)-δ+m-2 by omega)
    have h2 := Int.mul_nonneg (show (0:ℤ) ≤ (m:ℤ)-k+1 by omega)
      (show (0:ℤ) ≤ (short.card:ℤ)-k-1 by omega)
    have km' : k ≤ m := km
    have kk : 1 ≤ k := by omega
    zify [km',kk] at row upper len ⊢
    nlinarith only [h1,h2,row,upper,len,show (m:ℤ) ≤ b by exact_mod_cast mcard,
      show (δ:ℤ)+1 ≤ m+k by exact_mod_cast long,
      show (0:ℤ) ≤ r by positivity,show (0:ℤ) ≤ s by positivity]

end OMA.CycleIncidence
end

section
open SimpleGraph Finset OMA.BondyK
namespace OMA.CycleLinkage
variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ} {G : SimpleGraph V}

theorem core_sum_order (m M a : ℕ) (hsize : M + a = m + 1)
    (ha : 2 ≤ a) (hgap : 2*a+1 ≤ m) :
    (∑ i ∈ range m, ceiling m M a i) + m ≤ m*m+3 := by
  let d := a - 1
  let b := M - d
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hb : 3 ≤ b := by dsimp [b, d]; omega
  have hM : M = d + b := by dsimp [b, d]; omega
  have hm : m = (d + b) + d := by dsimp [b, d]; omega
  have ha' : a = d + 1 := by dsimp [d]; omega
  have small (i : ℕ) (hi : i ∈ range d) : ceiling m M a i = a+i := by
    rw [ceiling, if_pos (by have := mem_range.mp hi; omega)]
  have middle (i : ℕ) (hi : i ∈ range b) : ceiling m M a (d+i) = m := by
    have hi' := mem_range.mp hi
    rw [ceiling, if_neg (by omega)]
    omega
  have large (i : ℕ) (_ : i ∈ range d) : ceiling m M a ((d+b)+i) = a+(d+b)+i := by
    rw [ceiling, if_neg (by omega)]
    omega
  have splitSum : (∑ i ∈ range m, ceiling m M a i) =
      ((∑ i ∈ range d, (a+i)) + (∑ _i ∈ range b, m)) +
      (∑ i ∈ range d, (a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hm]
    rw [sum_range_add, sum_range_add]
    rw [sum_congr rfl small, sum_congr rfl middle, sum_congr rfl large]
  rw [splitSum]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]
  have gauss := Finset.sum_range_id_mul_two d
  have sub : d-1+1=d := by omega
  have saving : 0 ≤ ((d:ℤ)-1)*((b:ℤ)-3) := mul_nonneg (by omega) (by omega)
  rw [ha',hm]
  zify at gauss ⊢
  rw [show ((d-1:ℕ):ℤ) = d-1 by omega] at gauss
  nlinarith only [gauss,saving]

theorem clamp_last {f : Fin m → ℕ} (σ : Equiv.Perm (Fin m)) (price : ℕ → ℕ)
    (hm : 0 < m) {b : ℕ} (h : ∀ i, f i ≤ price (σ i).val) (bound : ∀ i, f i < b) :
    (∑ i, f i) + price (m-1) + 1 ≤ (∑ j ∈ range m, price j) + b := by
  let j : Fin m := ⟨m-1,by omega⟩
  let i := σ.symm j
  have eq : σ i = j := σ.apply_symm_apply j
  have le := sum_le_sum (s := univ.erase i) (fun k _ => h k)
  have lf := sum_erase_add (s := univ) (a := i) f (mem_univ i)
  have rt := sum_erase_add (s := univ) (a := i) (fun k => price (σ k).val) (mem_univ i)
  rw [Equiv.sum_comp σ (fun k : Fin m => price k.val),Fin.sum_univ_eq_sum_range,eq] at rt
  have bi := bound i
  change _ + price (m-1) = _ at rt
  omega

theorem priced_by_order (hm : 4 ≤ m) (extra : m < Fintype.card V) [DecidableRel G.Adj] (root : Fin m ↪ V)
    (structureBound :
      (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
      ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
        (∀ W : Finset V, ¬ W ⊆ A →
          ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + 3*m ≤ m*m + 2*Fintype.card V := by
  rcases structureBound with empty | ⟨A, a, size, ha, gap, peel, ext⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := degeneracy_linkage root (m/2) empty
    refine ⟨tip,arm,paths,sep,?_⟩
    have limit := clamp_last σ (fun j => m/2+j) (by omega) bounds (fun i => G.degree_lt_card_verts (tip i))
    have total := empty_sum m
    omega
  · obtain ⟨σ,tip,arm,paths,sep,bounds⟩ := core_linkage root A a peel ext
    refine ⟨tip,arm,paths,sep,?_⟩
    have lim := clamp_last σ (ceiling m A.card a) (by omega) bounds (fun i => G.degree_lt_card_verts (tip i))
    have total := core_sum_order m A.card a size ha gap
    have last : ceiling m A.card a (m-1) = a+(m-1) := by
      rw [ceiling,if_neg (by omega)]
      omega
    rw [last] at lim
    omega

theorem circumference_ge_four (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.IsKConnected 2)
    {x y : V} (p : G.Walk x y) (path : p.IsPath) (four : 4 ≤ p.support.length)
    (cap : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ 3) : False := by
  classical
  let possible (n : ℕ) := ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.support.length=n
  let n := Nat.findGreatest possible (Fintype.card V)
  have witness : possible p.support.length := ⟨x,y,p,path,rfl⟩
  obtain ⟨u,v,w,hw,len⟩ := Nat.findGreatest_spec (P := possible) path.support_nodup.length_le_card witness
  have big : 4≤n := four.trans (Nat.le_findGreatest path.support_nodup.length_le_card witness)
  have on {a b} (q : G.Walk a b) (hq : q.IsPath) (long : q.support.length=n) :
      G.neighborFinset a ⊆ q.support.toFinset := by
    intro z hz
    by_contra! missing
    have away : z ∉ q.support := by simpa using missing
    let r := q.cons ((G.mem_neighborFinset a z).mp hz).symm
    have hr : r.IsPath := by
      change (q.cons _).IsPath
      rw [Walk.cons_isPath_iff]; exact ⟨hq,away⟩
    have bound : r.support.length ≤ n := Nat.le_findGreatest hr.support_nodup.length_le_card
      (show possible _ from ⟨_,_,r,hr,rfl⟩)
    change (_::q.support).length ≤ n at bound
    simp [long] at bound
  have left := on w hw len
  have right := on w.reverse hw.reverse (by simpa using len)
  simp only [Walk.support_reverse,List.toFinset_reverse] at right
  have sum := endpoint_bound conn (by decide : 2≤3) cap u v w hw (by omega)
  change ((G.neighborFinset u) ∩ w.support.toFinset).card +
    ((G.neighborFinset v) ∩ w.support.toFinset).card ≤ 3 at sum
  rw [inter_eq_left.mpr left,inter_eq_left.mpr right,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at sum
  have := degree_floor G conn u
  have := degree_floor G conn v
  omega

theorem deletion_orders (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 4 ≤ m) (extra : m < Fintype.card V) (conn : G.IsKConnected 2)
    (limit : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ m) :
    (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
    ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
      (∀ W : Finset V, ¬ W ⊆ A → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
      ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a := by
  classical
  obtain ⟨X, sub, cap, saturated⟩ := saturate G limit
  have cx := conn_mono sub conn
  have covers := peeling_dichotomy X hm extra (degree_floor X cx) saturated (endpoint_bound cx (by omega) cap)
  have mono (x : V) (W : Finset V) : inside G x W ≤ inside X x W := by
    apply card_le_card
    intro y hy
    obtain ⟨hy, hw⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(X.mem_neighborFinset x y).mpr (sub ((G.mem_neighborFinset x y).mp hy)), hw⟩
  rcases covers with empty | ⟨A,a,size,ha,gap,peel,ext⟩
  · left
    intro W hw
    obtain ⟨x,hx,h⟩ := empty W hw
    exact ⟨x,hx,(mono ..).trans h⟩
  · right
    refine ⟨A,a,size,ha,gap,?_,fun y hy => (mono ..).trans (ext y hy)⟩
    intro W hw
    obtain ⟨x,hx,h⟩ := peel W hw
    exact ⟨x,hx,(mono ..).trans h⟩

theorem arms_by_order (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : G.circumference = m)
    (conn : G.IsKConnected 2)
    :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + 3*m ≤ m*m + 2*Fintype.card V := by
  classical
  by_cases extra : m < Fintype.card V
  swap
  · refine ⟨root, fun _ => .nil, fun _ => Walk.IsPath.nil, ?_, ?_⟩
    · intro i j h z hz hz'
      simp only [Walk.support_nil, List.mem_singleton] at hz hz'
      exact h (root.injective (hz.symm.trans hz'))
    · have deg (i : Fin m) : G.degree (root i) ≤ m-1 := by
        have := G.degree_lt_card_verts (root i)
        omega
      have sum := Finset.sum_le_sum (s := univ) (fun i _ => deg i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at sum
      have hm' : m-1+1=m := by omega
      have equal := congrArg (fun i : ℕ => m*i) hm'
      simp only [Nat.mul_add, Nat.mul_one] at equal
      have card := Fintype.card_le_of_embedding root
      rw [Fintype.card_fin] at card
      omega
  exact priced_by_order hm extra root (deletion_orders G hm extra conn (limit_of_longest G m longest))

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.CycleIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem intermediate_block_order (B : SimpleGraph V) [DecidableRel B.Adj] {v : V}
    (Q : B.Walk v v) (cycle : Q.IsCycle) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2) {k t δ c n r s : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length)
    (kt : k ≤ t) (cap : Q.length ≤ 2*k+2) (long : δ+1 ≤ Q.length+k)
    (A U : Fin t → Finset V) (g : Fin t → ℕ)
    (distinct : ∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x)
    (bounds : ∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i)
    (charges : ∀ T : Finset V, ∃ charge : V → ℕ, (∑ z ∈ T, charge z) ≤ r+s ∧
      ∀ z ∈ T, δ ≤ B.degree z + charge z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i+2)) + 2*s ≤ c) (order : c+Fintype.card V+r ≤ n) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let m := Q.length
  let b := Fintype.card V
  let root := cycleRoots Q cycle
  obtain ⟨tip,p,path,sep,bill⟩ := OMA.CycleLinkage.arms_by_order B root (by omega) longest conn
  let a : Arms B root := ⟨tip,p,path,sep⟩
  let cost := ∑ z ∈ a.reps, B.degree z
  have price : cost + 3*m ≤ m*m+2*b := by
    dsimp only [cost,Arms.reps]
    rw [sum_image (fun _ _ _ _ eq => a.tip_injective eq)]
    exact bill
  obtain ⟨charge,loss,degrees⟩ := charges a.reps
  have upper := (shared_count a A charge δ cost (r+s) (fun _ => 0) le_rfl loss degrees
    (fun _ => .inl rfl)).2
  let P := ∑ i, (a.reps \ A i).card
  change P+m*δ ≤ t*m+cost+(r+s) at upper
  have per (i) : 2*(m+1) ≤ 2*(g i+2)+(a.reps \ A i).card := by
    by_cases h : g i < m
    · have miss := missing_for_labels root a Q cycle rfl (cycleRoots_cover Q cycle)
        conn (A i) (U i) (g i) h (distinct i) (bounds i)
      change 2*(m-g i-1) ≤ _ at miss
      omega
    · omega
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,
    ← mul_sum] at sum
  let S := ∑ i, (g i+2)
  have sum' : t*(2*(m+1)) ≤ 2*S+P := by
    simpa only [S,P,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using sum
  change S+2*s ≤ c at arcs
  change c+b+r ≤ n at order
  have monotone := Nat.mul_le_mul_right (m+2) kt
  have excess := Int.mul_nonneg (show (0:ℤ) ≤ 2*k+2-m by omega)
    (show (0:ℤ) ≤ (m:ℤ)+k-1-δ by omega)
  have kk : 1 ≤ k := by omega
  zify [kk] at upper price sum' arcs order monotone ⊢
  nlinarith only [upper,price,sum',arcs,order,monotone,excess,
    show (0:ℤ) ≤ r by positivity,show (0:ℤ) ≤ s by positivity]

end OMA.CycleIncidence
end

section
open SimpleGraph Finset
namespace OMA.CycleIncidence

def nextContact {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val+1) % N,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem next_closed {N : ℕ} (P : Fin N → Prop) (step : ∀ i, P i → P (nextContact i))
    {i : Fin N} (hi : P i) : ∀ j, P j := by
  have hn := Nat.zero_lt_of_lt i.isLt
  let atStep (d : ℕ) : Fin N := ⟨(i.val+d) % N,Nat.mod_lt _ hn⟩
  have reach : ∀ d, P (atStep d) := by
    intro d
    induction d with
    | zero => simpa [atStep,Nat.mod_eq_of_lt i.isLt] using hi
    | succ d ih =>
      have eq : nextContact (atStep d) = atStep (d+1) := by
        apply Fin.ext
        simp [nextContact,atStep,Nat.mod_add_mod,Nat.add_assoc]
      exact eq ▸ step _ ih
  intro j
  have eq : atStep (N-i.val+j.val) = j := by
    apply Fin.ext
    change (i.val+(N-i.val+j.val)) % N=j.val
    rw [show i.val+(N-i.val+j.val)=j.val+N by have := i.isLt; omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  exact eq ▸ reach _

def transition {V : Type*} [DecidableEq V] {N : ℕ} (A : Fin N → Finset V) (i : Fin N) :=
    ∃ w ∈ A (nextContact i), ∃ x ∈ A i, w ≠ x

theorem repeated_label {V : Type*} [DecidableEq V] {N : ℕ} {A : Fin N → Finset V}
    (nonempty : ∀ i, (A i).Nonempty) {i} (bad : ¬transition A i) {x} (hx : x ∈ A i) :
    A i = {x} ∧ A (nextContact i) = {x} := by
  obtain ⟨w,hw⟩ := nonempty (nextContact i)
  have same {z v} (hz : z ∈ A (nextContact i)) (hv : v ∈ A i) : z=v := by
    by_contra ne
    exact bad ⟨z,hz,v,hv,ne⟩
  have wx := same hw hx
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨hx,fun v hv => (same hw hv).symm.trans wx⟩,
    eq_singleton_iff_unique_mem.mpr ⟨wx ▸ hw,fun z hz => same hz hx⟩⟩

theorem retained_matching {V : Type*} [DecidableEq V] {N k : ℕ} (A : Fin N → Finset V)
    (nonempty : ∀ i, (A i).Nonempty) (hk : 2 ≤ k) (root : Fin k ↪ V)
    (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i)) :
    ∃ f : Fin k ↪ Fin N, ∀ i, transition A (f i) := by
  classical
  have chooseOne (i : Fin k) : ∃ j, transition A j ∧ root i ∈ A j ∧
      (A j = {root i} ∨ j=mark i) := by
    by_cases use : transition A (mark i)
    · exact ⟨_,use,hit i,Or.inr rfl⟩
    have eq := (repeated_label nonempty use (hit i)).1
    by_contra! none
    have keep (z : Fin N) (hz : A z = {root i}) : A (nextContact z) = {root i} := by
      have hmem : root i ∈ A z := hz ▸ mem_singleton_self _
      by_cases good : transition A z
      · exact (none z good hmem |>.1 hz).elim
      · exact (repeated_label nonempty good hmem).2
    have all := next_closed (fun z => A z = {root i}) keep eq
    let other : Fin k := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have diff : other ≠ i := by
      intro e
      have val := congrArg Fin.val e
      dsimp [other] at val
      split at val <;> simp_all
    have h := hit other
    rw [all] at h
    exact diff (root.injective (mem_singleton.mp h))
  choose f hgood mem which using chooseOne
  refine ⟨⟨f,?_⟩,hgood⟩
  intro i j same
  rcases which i with h | h
  · have hh := mem j
    rw [← same,h,mem_singleton] at hh
    exact (root.injective hh).symm
  rcases which j with h' | h'
  · have hh := mem i
    rw [same,h',mem_singleton] at hh
    exact root.injective hh
  · exact mark.injective (h.symm.trans (same.trans h'))

theorem contact_order {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] {v : V} (Q : B.Walk v v) (cycle : Q.IsCycle)
    (longest : B.circumference = Q.length) (conn : B.IsKConnected 2)
    {k N δ c n r : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (A : Fin N → Finset V) (nonempty : ∀ i, (A i).Nonempty)
    (root : Fin k ↪ V) (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i))
    (g : Fin N → ℕ)
    (bounds : ∀ i, ∀ w ∈ A (nextContact i), ∀ x ∈ A i, ∀ p : B.Walk w x,
      p.IsPath → p.length ≤ g i)
    (exterior : V → ℕ) (total : (∑ z,exterior z) ≤ r)
    (degree : ∀ z, δ ≤ B.degree z + exterior z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i+2)) ≤ c) (order : c+Fintype.card V+r ≤ n) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let K := univ.filter (transition A)
  have hK {i} : i ∈ K ↔ transition A i := by simp [K]
  obtain ⟨f,hf⟩ := retained_matching A nonempty (by omega) root mark hit
  have sub : univ.map f ⊆ K := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact hK.mpr (hf i)
  have kt : k ≤ K.card := by simpa using card_le_card sub
  let s := (univ \ K).card
  let e := K.equivFin.symm
  have reindex (F : Fin N → ℕ) : (∑ i : Fin K.card, F (e i).val) = ∑ j ∈ K, F j := by
    rw [Equiv.sum_comp e (fun j : K => F j.val),← Finset.sum_attach K]
    rfl
  apply intermediate_block_order B Q cycle longest conn hk km kt cap long
    (fun i => A (e i).val) (fun i => A (nextContact (e i).val)) (fun i => g (e i).val)
    (fun i => hK.mp (e i).property) (fun i => bounds (e i).val) (s := s) (c := c) (r := r)
  · intro T
    let lost (z : V) := ∑ j ∈ univ \ K, (if z ∈ A j then 1 else 0 : ℕ)
    refine ⟨fun z => exterior z+lost z,?_,?_⟩
    · have extT := (sum_le_univ_sum_of_nonneg (s := T) (f := exterior) (fun _ => Nat.zero_le _)).trans total
      have loss : (∑ z ∈ T,lost z) ≤ s := by
        simp only [lost]
        rw [sum_comm]
        apply le_trans (sum_le_sum (g := fun _ => 1) ?_)
        · simp [s]
        · intro j hj
          have bad : ¬transition A j := fun h => (mem_sdiff.mp hj).2 (hK.mpr h)
          obtain ⟨x,hx⟩ := nonempty j
          rw [(repeated_label nonempty bad hx).1]
          simp only [mem_singleton]
          by_cases h : x ∈ T <;> simp [h]
      rw [sum_add_distrib]
      omega
    · intro z _
      rw [reindex (fun j => if z ∈ A j then 1 else 0)]
      have both := sum_sdiff (f := fun j => if z ∈ A j then 1 else (0 : ℕ)) (subset_univ K)
      dsimp [lost]
      have := degree z
      omega
  · rw [reindex (fun j => g j+2)]
    have both := sum_sdiff (f := fun j => g j+2) (subset_univ K)
    have rest := sum_le_sum (s := univ \ K) (f := fun _ => 2) (g := fun j => g j+2)
      (fun i _ => by omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at rest
    dsimp [s]
    omega
  · exact order

end OMA.CycleIncidence
end

section
open SimpleGraph Finset

namespace OMA.BondyBlock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Within (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ W

def Robust (G : SimpleGraph V) (W : Finset V) : Prop :=
  3 ≤ W.card ∧ ∀ d, ∀ u ∈ W.erase d, ∀ v ∈ W.erase d, Within G (W.erase d) u v

theorem Within.refl {W : Finset V} {u : V} (h : u ∈ W) : Within G W u u :=
  ⟨.nil, by simpa using h⟩

theorem Within.symm {W : Finset V} {u v : V} (h : Within G W u v) : Within G W v u := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa using hp⟩

theorem Within.trans {W : Finset V} {u v z : V} (h : Within G W u v) (h' : Within G W v z) :
    Within G W u z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q,fun x hx => ((p.mem_support_append_iff q).mp hx).elim (hp x) (hq x)⟩

theorem Within.edge {W : Finset V} {u v : V} (hu : u ∈ W) (hv : v ∈ W) (adj : G.Adj u v) :
    Within G W u v := ⟨(.cons adj .nil), by simpa using And.intro hu hv⟩

theorem Within.mono {W T : Finset V} {u v : V} (sub : W ⊆ T) (h : Within G W u v) :
    Within G T u v := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun z hz => sub (hp z hz)⟩

theorem Within.path {W : Finset V} {u v : V} (h : Within G W u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∈ W := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w.bypass,w.bypass_isPath,fun z hz => hw z (w.support_bypass_subset_support hz)⟩

theorem reachable_map_partial {W : Type*} {Y : SimpleGraph W} {T : Finset V}
    (g : ∀ x ∈ T, W) (edges : ∀ x (hx : x ∈ T) y (hy : y ∈ T), G.Adj x y → Y.Adj (g x hx) (g y hy))
    {u v : V} (p : G.Walk u v) (mem : ∀ z ∈ p.support, z ∈ T) :
    Y.Reachable (g u (mem u p.start_mem_support)) (g v (mem v p.end_mem_support)) := by
  induction p with
  | nil => exact Reachable.refl _
  | cons adj p ih =>
    have tail := fun z (hz : z ∈ p.support) => mem z (List.mem_cons_of_mem _ hz)
    exact (Adj.reachable (edges _ _ _ (tail _ p.start_mem_support) adj)).trans (ih tail)

theorem Robust.induced {W : Finset V} (h : Robust G W) :
    (G.induce (W:Set V)).IsKConnected 2 := by
  classical
  refine ⟨by simpa using (show 2 < W.card by have := h.1; omega),?_⟩
  intro S size
  let E : W ↪ V := Function.Embedding.subtype _
  let U := S.map E
  have cardU : U.card < 2 := by simpa [U] using size
  have inter {u : W} : u.val ∈ U ↔ u ∈ S := by
    change E u ∈ S.map E ↔ _
    exact mem_map' E
  have existsD : ∃ d : V, U ⊆ {d} ∧ (U.Nonempty → d ∈ U) := by
    by_cases non : U.Nonempty
    · obtain ⟨d,hd⟩ := non
      refine ⟨d,?_,fun _ => hd⟩
      intro x hx; apply mem_singleton.mpr
      by_contra e
      have bound := card_le_card (show ({x,d}:Finset V) ⊆ U by
        intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      rw [card_pair e] at bound
      omega
    · obtain ⟨d,_⟩ := card_pos.mp (show 0 < W.card by have := h.1; omega)
      exact ⟨d,fun x hx => (non ⟨x,hx⟩).elim,fun hn => (non hn).elim⟩
  have nonempty : Nonempty ((↑S : Set W)ᶜ : Set W) := by
    have big : S.card < (univ : Finset W).card := by simp only [card_univ,Fintype.card_coe]; have := h.1; omega
    obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card big
    exact ⟨⟨w,hw⟩⟩
  refine {preconnected := ?_,nonempty := nonempty}
  intro u v
  by_cases same : u=v
  · subst v; exact Reachable.refl _
  obtain ⟨d,clear⟩ : ∃ d, U ⊆ {d} ∧ u.val.val ≠ d ∧ v.val.val ≠ d := by
    by_cases non : U.Nonempty
    · obtain ⟨d,sub,hd⟩ := existsD
      exact ⟨d,sub,fun e => u.2 (inter.mp (e ▸ hd non)),fun e => v.2 (inter.mp (e ▸ hd non))⟩
    · have lt : ({u.val.val,v.val.val}:Finset V).card < W.card := by
        have := card_insert_le u.val.val ({v.val.val}:Finset V)
        simp at this
        have := h.1
        omega
      obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card lt
      simp only [mem_insert,mem_singleton,not_or] at ne
      exact ⟨w,fun x hx => (non ⟨x,hx⟩).elim,(fun e => ne.1 e.symm),(fun e => ne.2 e.symm)⟩
  obtain ⟨p,hp⟩ := h.2 d u.val.val (mem_erase.mpr ⟨clear.2.1,u.val.2⟩) v.val.val
    (mem_erase.mpr ⟨clear.2.2,v.val.2⟩)
  let lift (w) (hw : w ∈ W.erase d) : ((↑S : Set W)ᶜ : Set W) :=
    ⟨⟨w,(mem_erase.mp hw).2⟩,fun hs => (mem_erase.mp hw).1 (mem_singleton.mp (clear.1 (inter.mpr hs)))⟩
  exact reachable_map_partial (Y := (G.induce (W:Set V)).induce ((↑S : Set W)ᶜ))
    lift (fun _ _ _ _ e => e) p hp

theorem within_chain {W : Finset V} {l : List V} (chain : l.IsChain G.Adj)
    (inW : ∀ z ∈ l, z ∈ W) {u v : V} (hu : u ∈ l) (hv : v ∈ l) : Within G W u v := by
  cases l with
  | nil => simp at hu
  | cons x t =>
    obtain ⟨y,p,hp,_⟩ := OMA.BondyK.walk_of_chain t x chain
    have toVertex (z) (hz : z ∈ x::t) : Within G W x z := by
      have mem : z ∈ p.support := hp ▸ hz
      exact ⟨p.takeUntil z mem,fun w hw => inW w (hp ▸ p.support_takeUntil_subset_support mem hw)⟩
    exact (toVertex u hu).symm.trans (toVertex v hv)

theorem cycle_robust {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    Robust G p.support.toFinset := by
  have large := hp.three_le_length
  have card := card_le_card (show p.support.tail.toFinset ⊆ p.support.toFinset from
    fun _ h => List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp h)))
  rw [List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,Walk.length_support] at card
  refine ⟨by omega,?_⟩
  intro d u hu v hv
  by_cases onPath : d ∈ p.support
  · let q := p.rotate d onPath
    have hq : q.IsCycle := hp.rotate onPath
    have tailLen : 0 < q.support.tail.length := by
      rw [List.length_tail,Walk.length_support]; have := hq.three_le_length; omega
    have tailNe := List.ne_nil_of_length_pos tailLen
    have last : q.support.getLast? = some d :=
      (List.getLast?_eq_some_getLast q.support_ne_nil).trans (by rw [Walk.getLast_support])
    have endTail : q.support.tail.getLast? = some d := by
      have eq := q.cons_tail_support
      have same := congrArg List.getLast? eq
      rw [List.getLast?_cons_of_ne_nil tailNe,last] at same
      exact same
    obtain ⟨M,tail⟩ := List.getLast?_eq_some_iff.mp endTail
    have eq := q.cons_tail_support.symm
    rw [tail] at eq
    have nd := hq.support_nodup
    rw [tail,List.nodup_append] at nd
    have ch := q.isChain_adj_support
    rw [eq] at ch
    have covers (z) : z ∈ p.support.toFinset.erase d ↔ z ∈ M := by
      rw [mem_erase,List.mem_toFinset,← p.mem_support_rotate_iff d onPath]
      change z ≠ d ∧ z ∈ q.support ↔ z ∈ M
      rw [eq]
      simp only [List.mem_cons,List.mem_append,List.mem_singleton]
      have forbid (h : z ∈ M) : z ≠ d := nd.2.2 z h d (by simp)
      tauto
    exact within_chain (List.isChain_cons.mp ch).2.left_of_append
      (fun z hz => (covers z).mpr hz) ((covers u).mp hu) ((covers v).mp hv)
  · exact within_chain (W := p.support.toFinset.erase d) p.isChain_adj_support (fun z hz => mem_erase.mpr
      ⟨fun e => onPath (e ▸ hz),List.mem_toFinset.mpr hz⟩)
      (List.mem_toFinset.mp (mem_of_mem_erase hu)) (List.mem_toFinset.mp (mem_of_mem_erase hv))

theorem Robust.adjoin {W : Finset V} (h : Robust G W) {z a b : V} (az : G.Adj z a)
    (bz : G.Adj z b) (ha : a ∈ W) (hb : b ∈ W) (ne : a ≠ b) : Robust G (insert z W) := by
  refine ⟨h.1.trans (card_le_card (subset_insert ..)),?_⟩
  intro d u hu v hv
  let T := (insert z W).erase d
  have sub : W.erase d ⊆ T := by intro w hw; exact mem_erase.mpr ⟨(mem_erase.mp hw).1,mem_insert_of_mem (mem_erase.mp hw).2⟩
  obtain ⟨w,hw,zw⟩ : ∃ w ∈ W.erase d, G.Adj z w := by
    by_cases e : a=d
    · exact ⟨b,mem_erase.mpr ⟨by intro h; exact ne (e.trans h.symm),hb⟩,bz⟩
    · exact ⟨a,mem_erase.mpr ⟨e,ha⟩,az⟩
  have route (q) (hq : q ∈ T) : Within G T q w := by
    obtain ⟨nd,mem⟩ := mem_erase.mp hq
    rcases mem_insert.mp mem with rfl | mem
    · exact Within.edge hq (sub hw) zw
    · exact (h.2 d q (mem_erase.mpr ⟨nd,mem⟩) w hw).mono sub
  exact (route u hu).trans (route v hv).symm

theorem maximal_bill [DecidableRel G.Adj] {C H : Finset V} (base : Robust G C) (sub : C ⊆ H) :
    ∃ D : Finset V, C ⊆ D ∧ D ⊆ H ∧ Robust G D ∧
      (∑ z ∈ D, ((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card := by
  classical
  let family := H.powerset.filter (fun D => C ⊆ D ∧ Robust G D)
  have start : C ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,subset_rfl,base⟩
  obtain ⟨D,hD,maxD⟩ := family.exists_max_image Finset.card ⟨C,start⟩
  obtain ⟨dH,hCD,rob⟩ := mem_filter.mp hD
  have inH := mem_powerset.mp dH
  refine ⟨D,hCD,inH,rob,?_⟩
  have one (y) (hy : y ∈ H \ D) : (D.filter (G.Adj y)).card ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
    obtain ⟨ha,az⟩ := mem_filter.mp ha
    obtain ⟨hb,bz⟩ := mem_filter.mp hb
    have hin : insert y D ∈ family := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_sdiff.mp hy).1 inH),hCD.trans (subset_insert ..),rob.adjoin az bz ha hb ne⟩
    have lim := maxD _ hin
    rw [card_insert_of_notMem (mem_sdiff.mp hy).2] at lim
    omega
  simp only [card_filter]
  rw [sum_comm]
  have point (y) (hy : y ∈ H \ D) : (∑ z ∈ D, if G.Adj z y then 1 else 0) ≤ 1 := by
    simpa only [card_filter,G.adj_comm] using one y hy
  simpa using sum_le_sum point

end OMA.BondyBlock
end

section
open SimpleGraph Finset OMA.BondyK OMA.CycleIncidence

namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H D : Finset V} {c : ℕ} {f : ℕ → V}

theorem internal_degree {z : D} :
    (G.induce (D:Set V)).degree z = (D.filter (G.Adj z.val)).card := by
  let nb := (G.induce (D:Set V)).neighborFinset z
  have mapEq : nb.map (Function.Embedding.subtype (fun x => x ∈ D)) = D.filter (G.Adj z.val) := by
    ext x
    simp only [mem_map, mem_filter, nb, mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx, adj⟩
      exact ⟨⟨x,hx⟩,adj,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card mapEq)

theorem ordered_block_contra (hD : Cy G c f) (hC : Comp G f H) (sub : D ⊆ H)
    {v : D} (Q : (G.induce (D:Set V)).Walk v v) (cycle : Q.IsCycle)
    (longest : (G.induce (D:Set V)).circumference = Q.length)
    (conn : (G.induce (D:Set V)).IsKConnected 2)
    {k δ N : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ)
    (exterior : (∑ z ∈ D,((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card)
    (pos : Fin N → ℕ) (mono : StrictMono pos) (before : ∀ i, pos i < c)
    (att : ∀ i, Att G f H (pos i)) (A : Fin N → Finset D) (non : ∀ i, (A i).Nonempty)
    (root : Fin k ↪ D) (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i))
    (direct : ∀ (z : D) t, G.Adj z.val (f t) → ∃ i, f (pos i) = f t ∧ z ∈ A i)
    (route : ∀ i, ∀ w ∈ A (nextContact i), ∀ x ∈ A i, w ≠ x →
      ∀ p : (G.induce (D:Set V)).Walk w x, p.IsPath →
        PH G f (f (pos i)) (f (pos (nextContact i))) (p.length+1)) : False := by
  have kN : k ≤ N := by simpa using Fintype.card_le_of_embedding mark
  have npos : 0 < N := by omega
  let first : Fin N := ⟨0,npos⟩
  let s (j : ℕ) := if h : j<N then pos ⟨j,h⟩ else pos first+c
  have sEq (i : Fin N) : s i.val = pos i := by simp [s,i.isLt]
  have endEq : s N = pos first+c := by simp [s]
  have step (i : Fin N) : s i.val < s (i.val+1) ∧ s (i.val+1) ≤ s i.val+c ∧
      f (s (i.val+1)) = f (pos (nextContact i)) := by
    rw [sEq]
    by_cases h : i.val+1 < N
    · let j : Fin N := ⟨i.val+1,h⟩
      have next : nextContact i = j := Fin.ext (Nat.mod_eq_of_lt h)
      have sj : s (i.val+1) = pos j := by simp [s,h,j]
      rw [next,sj]
      exact ⟨mono (show i<j from Nat.lt_succ_self _),by have := before j; omega,rfl⟩
    · have hi := i.isLt
      have e : i.val+1=N := by omega
      have next : nextContact i=first := by apply Fin.ext; simp [nextContact,first,e]
      rw [e,endEq,next]
      have base : pos first ≤ pos i := mono.monotone (show first ≤ i from Nat.zero_le _)
      exact ⟨by have := before i; omega,by omega,hD.per _⟩
  let gap (i : Fin N) := s (i.val+1)-s i.val
  have width (i : Fin N) : 2 ≤ gap i := by
    obtain ⟨lt,_,eq⟩ := step i
    by_contra! bad
    have one : s (i.val+1) = pos i+1 := by dsimp [gap] at bad; rw [sEq] at bad lt; omega
    obtain ⟨z,hz,adj⟩ := att (nextContact i)
    exact G1 hD hC (att i) z hz (by rw [← eq,one] at adj; exact adj)
  let g (i : Fin N) := gap i-2
  have sums : (∑ i, (g i+2)) ≤ c := by
    have per (i : Fin N) : g i+2+s i.val=s (i.val+1) := by
      have h := width i; have lt := (step i).1; dsimp [g,gap] at *; omega
    have sum := sum_congr (s₁ := univ) rfl (fun i _ => per i)
    simp only [sum_add_distrib] at sum
    have left := Fin.sum_univ_eq_sum_range s N
    have right := Fin.sum_univ_eq_sum_range (fun j => s (j+1)) N
    have a := sum_range_succ s N
    have b := sum_range_succ' s N
    have firstEq : s 0 = pos first := sEq first
    rw [sum_add_distrib]
    omega
  let ext (z : D) := ((H \ D).filter (G.Adj z.val)).card
  have total : (∑ z, ext z) ≤ (H \ D).card := by
    change (∑ z ∈ D.attach, ((H \ D).filter (G.Adj z.val)).card) ≤ _
    rw [sum_attach D (fun w => ((H \ D).filter (G.Adj w)).card)]
    exact exterior
  have deg (z : D) : δ ≤ (G.induce (D:Set V)).degree z + ext z +
      ∑ i, (if z ∈ A i then 1 else 0) := by
    have cover : ((G.neighborFinset z.val).filter (· ∈ (range c).image f)) ⊆
        (univ.filter (fun i => z ∈ A i)).image (fun i => f (pos i)) := by
      intro y hy
      obtain ⟨adj,mem⟩ := mem_filter.mp hy
      obtain ⟨t,_,rfl⟩ := mem_image.mp mem
      obtain ⟨i,eq,hi⟩ := direct z t ((G.mem_neighborFinset ..).mp adj)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩
    have cyc := (card_le_card cover).trans card_image_le
    rw [← card_on_cycle hD 0 z.val,Nat.zero_add] at cyc
    have split := sum_sdiff (f := fun w => if G.Adj z.val w then 1 else (0:ℕ)) sub
    have split' : ((H \ D).filter (G.Adj z.val)).card + (D.filter (G.Adj z.val)).card = (H.filter (G.Adj z.val)).card := by
      simpa only [card_filter] using split
    have all := deg_H hD hC (sub z.property)
    have d := mindeg z.val
    rw [internal_degree]
    simp only [sum_boole,Nat.cast_id,ext]
    change (cn G f z.val 0 c).card ≤ _ at cyc
    omega
  have bnd (i) (w) (hw : w ∈ A (nextContact i)) (x) (hx : x ∈ A i)
      (p : (G.induce (D:Set V)).Walk w x) (hp : p.IsPath) : p.length ≤ g i := by
    by_cases same : w=x
    · subst x
      have nil := Walk.isPath_iff_nil.mp hp
      cases nil; simp [g]
    obtain ⟨X,off,len,x0,x1⟩ := route i w hw x hx same p hp
    obtain ⟨lt,le,eq⟩ := step i
    have diff : pos i + gap i = s (i.val+1) := by dsimp [gap]; rw [← sEq]; omega
    have r1 := R1 hD off (b := pos i) (j := gap i) (by have := width i; omega)
      (by dsimp [gap]; omega) x0 (by rw [diff,eq]; exact x1)
    dsimp [g]; omega
  have order : c + Fintype.card D + (H \ D).card ≤ Fintype.card V := by
    rw [Fintype.card_coe,card_sdiff_of_subset sub]
    have d := card_le_card sub
    have := n_split hD hC
    omega
  have contra := contact_order _ Q cycle longest conn hk km cap long A non root mark hit g bnd
    ext total deg sums order
  omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.CycleIncidence

namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H D : Finset V} {c : ℕ} {f : ℕ → V}

lemma block_sep (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) {D : Finset V}
    (hDH : D ⊆ H) (hDk : k ≤ D.card) (S : Finset V)
    (hS : ∀ l, ABP G D ((Finset.range c).image f) l → ∃ x ∈ l, x ∈ S) : k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hH : H.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega); exact ⟨x, hDH hx⟩
  have hkc := k_le_c hD hC hK hH
  obtain ⟨d0, hd0D, hd0S⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show D ⊆ S from h); omega
  obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ (Finset.range c).image f, y ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (Finset.range c).image f ⊆ S from h)
    rw [card_cset hD] at this; omega
  classical
  set X : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩) with hX
  have memX : ∀ z, z ∈ X ↔ ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
      (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩ := by
    intro z; simp [hX]
  refine hK S (by omega) X (fun a ha => ((memX a).mp ha).1) ?_ ⟨d0, (memX d0).mpr
    ⟨hd0S, d0, hd0S, hd0D, Reachable.refl _⟩⟩ y hyS ?_
  · intro a ha b hab hbS
    obtain ⟨haS, d, hdS, hdD, hr⟩ := (memX a).mp ha
    exact (memX b).mpr ⟨hbS, d, hdS, hdD, hr.trans (Adj.reachable (G := G.induce ((S : Set V)ᶜ))
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab)⟩
  · intro hy
    obtain ⟨hyS', d, hdS, hdD, hr⟩ := (memX y).mp hy
    obtain ⟨w⟩ := hr
    obtain ⟨p, hp⟩ := w.toPath
    obtain ⟨x, hx, hxS⟩ := hS (p.support.map Subtype.val) ⟨hp.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr p.isChain_adj_support,
      ⟨d, hdD, by rw [← Walk.cons_tail_support, List.map_cons, List.head?_cons]⟩,
      ⟨y, hyC, by rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]; rfl⟩⟩
    obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
    exact x'.2 hxS

theorem arm_meets_block {M : List V} {d z : V} (head : M.head? = some d)
    (tail : ∀ y ∈ M.tail, y ∉ D) (mem : z ∈ M) (hz : z ∈ D) : z=d := by
  cases M with
  | nil => simp at head
  | cons x xs =>
    simp only [List.head?_cons,Option.some.injEq] at head
    rcases List.mem_cons.mp mem with rfl | h
    · exact head
    · exact (tail z h hz).elim

theorem long_cycle_block_contra (cy : Cy G c f) (comp : Comp G f H)
    (sub : D ⊆ H) {v : D} (Q : (G.induce (D:Set V)).Walk v v) (cycle : Q.IsCycle)
    (longest : (G.induce (D:Set V)).circumference = Q.length)
    (conn : (G.induce (D:Set V)).IsKConnected 2)
    {k δ : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ) (sep : KSep G k)
    (exterior : (∑ z ∈ D,((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card) : False := by
  classical
  have hc : 0<c := by have := cy.three; omega
  have enough : k ≤ D.card := by
    have n := cycle.support_nodup.length_le_card
    exact km.trans (by simpa using n)
  obtain ⟨P,paths,apart⟩ := menger_trim D ((range c).image f) k (block_sep cy comp sep sub enough)
  choose d a w M hPM head last hd hat edge inH tail nd chain using
    fun i => path_parts cy comp sub (paths i)
  choose t ht using hat
  let atC (i : Fin k) := t i % c
  have ft (i) : f (atC i) = a i := (cy.mod (t i)).symm.trans (ht i)
  have aP (i) : a i ∈ P i := by rw [hPM i]; simp
  have mP (i) {z} (hz : z ∈ M i) : z ∈ P i := by rw [hPM i]; exact List.mem_append_left _ hz
  have dP (i) := mP i (List.mem_of_head? (head i))
  have ti : Function.Injective atC := by
    intro i j e
    by_contra ne
    exact apart i j ne _ (aP i) (((ft i).symm.trans ((congrArg f e).trans (ft j))) ▸ aP j)
  let roots : Fin k ↪ D := ⟨fun i => ⟨d i,hd i⟩,by
    intro i j e
    by_contra ne
    have ee : d i=d j := congrArg Subtype.val e
    exact apart i j ne _ (dP i) (ee ▸ dP j)⟩
  let A (s : ℕ) := univ.filter (fun z : D => G.Adj z.val (f s) ∨ ∃ i, atC i=s ∧ d i=z.val)
  have label {s} {z : D} : z ∈ A s ↔ G.Adj z.val (f s) ∨ ∃ i, atC i=s ∧ d i=z.val := by simp [A]
  let T := (range c).filter (fun s => (A s).Nonempty)
  let pos := T.orderEmbOfFin rfl
  have posmem (i) : pos i ∈ T := T.orderEmbOfFin_mem rfl i
  have posOnto (s) (hs : s ∈ T) : ∃ j, pos j=s := by
    change s ∈ Set.range (T.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hs
  have occurs (i : Fin k) : atC i ∈ T := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),
    roots i,label.mpr (Or.inr ⟨i,rfl,rfl⟩)⟩
  choose j hj using fun i => posOnto _ (occurs i)
  let marked : Fin k ↪ Fin T.card := ⟨j,fun {i l} eq => ti ((hj i).symm.trans ((congrArg pos eq).trans (hj l)))⟩
  have realize (s : ℕ) (z : D) (hz : z ∈ A s) :
      ∃ (L : List V) (y : V), L.head?=some z.val ∧ L.getLast?=some y ∧ G.Adj y (f s) ∧
        (∀ u ∈ L, u ∈ H) ∧ (∀ u ∈ L.tail, u ∉ D) ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        (L=[z.val] ∨ ∃ i, d i=z.val ∧ L=M i) := by
    rcases label.mp hz with adj | ⟨i,rfl,eq⟩
    · exact ⟨[z.val],z.val,rfl,rfl,adj,by simpa using sub z.property,by simp,by simp,by simp,Or.inl rfl⟩
    · exact ⟨M i,w i,eq ▸ head i,last i,ft i ▸ edge i,inH i,tail i,nd i,chain i,Or.inr ⟨i,eq,rfl⟩⟩
  apply ordered_block_contra cy comp sub Q cycle longest conn hk km cap long mindeg size exterior
    pos pos.strictMono (fun i => mem_range.mp (mem_filter.mp (posmem i)).1)
    (fun i => ?_) (fun i => A (pos i)) (fun i => (mem_filter.mp (posmem i)).2) roots marked
  · intro i
    exact label.mpr (Or.inr ⟨i,(hj i).symm,rfl⟩)
  · intro z t adj
    have hz := (label (s := t % c) (z := z)).mpr (Or.inl (cy.mod t ▸ adj))
    obtain ⟨i,hi⟩ := posOnto _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),z,hz⟩)
    exact ⟨i,(congrArg f hi).trans (cy.mod t).symm,hi ▸ hz⟩
  · intro i y hy x hx ne p hp
    obtain ⟨U,u,uh,ul,ue,uH,uD,un,uc,uk⟩ := realize _ y hy
    obtain ⟨W,v,wh,wl,we,wH,wD,wn,wc,wk⟩ := realize _ x hx
    have diff : y.val ≠ x.val := fun e => ne (Subtype.ext e)
    have separate (r) (hu : r ∈ U) (hw : r ∈ W) : False := by
      rcases uk with rfl | ⟨α,ha,rfl⟩
      · obtain rfl := List.mem_singleton.mp hu
        exact diff (arm_meets_block wh wD hw y.property)
      rcases wk with rfl | ⟨β,hb,rfl⟩
      · obtain rfl := List.mem_singleton.mp hw
        exact diff (arm_meets_block uh uD hu x.property).symm
      have ab : α ≠ β := fun same => diff (ha.symm.trans ((congrArg d same).trans hb))
      exact apart α β ab r (mP α hu) (mP β hw)
    let X := p.support.map Subtype.val
    have inner : HP G D y.val x.val X := by
      refine ⟨hp.support_nodup.map Subtype.val_injective,(List.isChain_map _).mpr p.isChain_adj_support,?_,?_,?_⟩
      · intro r hr; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr; exact w.property
      · dsimp [X]; rw [← p.cons_tail_support]; rfl
      · dsimp [X]; rw [List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,Walk.getLast_support]; rfl
    exact (ends_linked comp sub uh ul wh wl ue we uH wH uD wD un wn uc wc separate inner
      (by simp [X]) diff).symm
  · obtain ⟨z,hz⟩ := (mem_filter.mp (posmem i)).2
    obtain ⟨L,y,_,last,edge,inH,_⟩ := realize _ z hz
    exact ⟨y,inH y (List.mem_of_getLast? last),edge.symm⟩

end OMA.BondyK
end
