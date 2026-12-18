import Conjectures.ArxivProblems.BondyOffCycle.Part008

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/


section
open SimpleGraph OMA.BondyContext

namespace OMA.BondyK

def remaining : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 2*k ≤ G.minDegree+1 →
    G.minDegree + 9 ≤ 5*k → IsKConnected G k →
    ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree →
    ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ k

theorem remaining_iff : remaining ↔ (OMA.BondyTarget) := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk V _ _ G _ conn degree a C cycle longest u v p path
      by_cases one : k = 1
      · subst k
        apply OMA.BondySmall.one conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      by_cases two : k = 2
      · subst k
        apply OMA.BondySmall.two conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      by_cases three : k = 3
      · subst k
        apply OMA.BondySmall.three conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      have four : 4 ≤ k := by omega
      by_cases small : G.minDegree+1 < 2*k
      · have pos : 1 ≤ k-1 := by omega
        have conn' : G.IsKConnected (k-1) := ⟨by have := conn.1; omega,
          fun S hs => conn.2 S (by omega)⟩
        have cast : ((k-1 : ℕ) : ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
        have diff : G.minDegree + 2 ≤ 2*k := by omega
        have diffR : (G.minDegree : ℝ)+2 ≤ 2*(k:ℝ) := by exact_mod_cast diff
        have prev := ih (k-1) (by omega) pos V G conn'
        have degree' : ((Fintype.card V : ℝ) + (k-1 : ℕ) * ((k-1 : ℕ) - (1:ℝ))) /
            ((k-1 : ℕ) + (1:ℝ)) ≤ G.minDegree := by
          rw [cast]
          have positive : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          apply (div_le_iff₀ (by linarith : 0 < (k:ℝ)-1+1)).mpr
          have bound := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp degree
          nlinarith only [bound,diffR]
        exact (prev degree' a C cycle longest u v p path).trans (by omega)
      by_cases dense : 5*k ≤ G.minDegree+8
      · exact mainK four dense conn degree C cycle longest u v p path
      exact h k four V G (by omega) (by omega) conn degree a C cycle longest u v p path
  · intro h k hk V _ _ G _ _ _
    exact h k (by omega) V G

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyContext

namespace OMA.BondyK

def ShortPathBills : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (H : Finset V) (j : ℕ), 4 ≤ j →
  (∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X) →
  (∃ l, VL G H l ∧ j ≤ l.length) →
  (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) →
  PathBill G H j

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exact_large_of_bills (prices : ShortPathBills) {k : ℕ} (hk : 4 ≤ k)
    (hG : IsKConnected G k)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [← Walk.cons_tail_support, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hVL : VL G H (P.support.map Subtype.val) := by
    refine ⟨hP.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr P.isChain_adj_support, ?_⟩
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * G.minDegree := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hd
    have h2 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [h2] at h1
    have h' : ((Fintype.card V + k * (k - 1) : ℕ) : ℝ) ≤ (((k + 1) * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  apply coreK_of_path_bills hD hComp hk (fun x => G.minDegree_le_degree x) hkn hKs hVL
    (by rw [List.length_map]; omega)
  intro j kj _ path cycles
  exact prices V G H j (hk.trans kj) hComp.conn path cycles

theorem catalogue_of_path_bills (prices : ShortPathBills) :
    OMA.BondyTarget := by
  apply remaining_iff.mp
  intro k hk V _ _ G _ _ _ conn deg a C cycle longest u v p path
  exact exact_large_of_bills prices hk conn deg C cycle longest u v p path

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.CycleLinkage OMA.BondyBlock
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem block_mark_cost {K l : ℕ} (hk : 4 ≤ K) (marks : l ≤ K) (root : Fin l ↪ V)
    (conn : G.IsKConnected 2) (limit : ∀ v (q : G.Walk v v), q.IsCycle → q.length < K)
    (four : K=4 → ∃ (x y : V) (q : G.Walk x y), q.IsPath ∧ 4 ≤ q.support.length) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(K-1) := by
  classical
  by_cases small : Fintype.card V ≤ K
  · refine ⟨root,fun _ => .nil,fun _ => Walk.IsPath.nil,?_,?_⟩
    · intro i j ne z hi hj; simp only [Walk.support_nil,List.mem_singleton] at hi hj
      exact ne (root.injective (hi.symm.trans hj))
    · have b (i : Fin l) : G.degree (root i) ≤ K-1 := by have := G.degree_lt_card_verts (root i); omega
      simpa using sum_le_sum (s := univ) (fun i _ => b i)
  by_cases fourK : K=4
  · obtain ⟨x,y,q,hq,long⟩ := four fourK
    exact (circumference_ge_four G conn q hq long (fun v p hp => by have := limit v p hp; omega)).elim
  rcases deletion_orders G (m := K-1) (by omega) (by omega) conn (fun v p hp => by have := limit v p hp; omega)
      with empty | ⟨A,a,size,ha,room,peel,ext⟩
  · exact bill_for_marks marks root (Or.inl ⟨(K-1)/2,by omega,empty⟩)
  · exact bill_for_marks marks root (Or.inr ⟨A,a,by omega,by omega,peel,ext⟩)

theorem robust_path_bill {H : Finset V} {j : ℕ} (hj : 4 ≤ j) (rob : Robust G H)
    (hp : ∃ l, VL G H l ∧ j ≤ l.length)
    (limit : ∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) :
    PathBill G H j := by
  classical
  obtain ⟨l,hl,jl⟩ := hp
  let P := l.take j
  have len : P.length=j := by simp [P,Nat.min_eq_left jl]
  have path : VL G H P := ⟨hl.1.take,hl.2.1.take _,fun z hz => hl.2.2 z (List.mem_of_mem_take hz)⟩
  let root : Fin j ↪ H := ⟨fun i => ⟨P[i.val]'(by have := i.isLt; omega),path.2.2 _ (List.getElem_mem _)⟩,by
    intro i j e; apply Fin.ext
    exact path.1.getElem_inj_iff.mp (congrArg Subtype.val e)⟩
  let inc := (Embedding.induce (G := G) (H:Set V)).toHom
  have cap (v : H) (q : (G.induce (H:Set V)).Walk v v) (hq : q.IsCycle) : q.length < j := by
    have room (z) (hz : z ∈ (q.map inc).support) : z ∈ H := by
      rw [Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property
    have b := limit v.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (H:Set V)).injective) room
    exact (Walk.length_map inc q).symm.le.trans_lt b
  have four (eq : j=4) : ∃ (x y : H) (q : (G.induce (H:Set V)).Walk x y), q.IsPath ∧ 4 ≤ q.support.length := by
    obtain ⟨x,t,hP⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at len; omega)
    have c := path.2.1
    rw [hP] at c
    obtain ⟨y,w,ws,_⟩ := walk_of_chain t x c
    have same := ws.trans hP.symm
    have inner (z) (hz : z ∈ w.support) : z ∈ (H:Set V) := path.2.2 _ (same ▸ hz)
    let q := w.induce (H:Set V) inner
    have mapW : q.map inc=w := Walk.map_induce w inner
    have wp : w.IsPath := Walk.IsPath.mk' (same ▸ path.1)
    refine ⟨_,_,q,Walk.IsPath.of_map (f := inc) ((congrArg Walk.IsPath mapW).mpr wp),?_⟩
    have d := (Walk.length_map inc q).symm.trans (congrArg Walk.length mapW)
    have n : w.support.length=j := (congrArg List.length same).trans len
    calc
      4 ≤ w.support.length := n ▸ hj
      _ = q.support.length := w.length_support.trans ((congrArg (fun n : ℕ => n+1) d.symm).trans q.length_support.symm)
  obtain ⟨tip,arm,paths,apart,total⟩ := block_mark_cost hj (le_refl j) root rob.induced cap four
  let zero : Fin j := ⟨0,by omega⟩
  let select (i : ℕ) : Fin j := if h : i<j then ⟨i,h⟩ else zero
  let R (i : ℕ) := (arm (select i)).support.map Subtype.val
  let u (i : ℕ) := (tip (select i)).val
  have sel (i : Fin j) : select i.val=i := by simp [select,i.isLt]
  have armData (i : Fin j) : R i.val=(arm i).support.map Subtype.val :=
    congrArg (fun k : Fin j => (arm k).support.map Subtype.val) (sel i)
  have tipData (i : Fin j) : u i.val=(tip i).val := congrArg (fun k : Fin j => (tip k).val) (sel i)
  have rpath (i : Fin j) : VL G H (R i.val) := by
    rw [armData]
    refine ⟨(paths i).support_nodup.map Subtype.val_injective,(List.isChain_map _).mpr (arm i).isChain_adj_support,?_⟩
    intro z hz; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property
  have disj (i b : Fin j) (hne : i ≠ b) (z) (hz : z ∈ R i.val) (hz' : z ∈ R b.val) : False := by
    rw [armData i] at hz
    rw [armData b] at hz'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a',ha',e⟩ := List.mem_map.mp hz'
    exact apart i b hne a ha (Subtype.ext e ▸ ha')
  have memRoot (i : Fin j) : (root i).val ∈ R i.val := by
    rw [armData]; exact List.mem_map.mpr ⟨_,(arm i).start_mem_support,rfl⟩
  refine ⟨P,R,u,0,⟨path,?_,?_⟩,len,by omega,?_⟩
  · intro i hi
    let a : Fin j := ⟨i,by omega⟩
    refine ⟨rpath a,?_,?_,?_⟩
    · change (R a.val).head?=P[a.val]?
      rw [armData a,List.getElem?_eq_getElem (show a.val<P.length from hi)]
      rw [← (arm a).cons_tail_support]; rfl
    · change (R a.val).getLast?=some (u a.val)
      rw [armData a,tipData a,List.getLast?_map,List.getLast?_eq_some_getLast (arm a).support_ne_nil,Walk.getLast_support]
      rfl
    · intro z hz onP
      obtain ⟨idx,hidx,eq⟩ := List.getElem_of_mem onP
      let b : Fin j := ⟨idx,by omega⟩
      have eb : (root b).val=z := eq
      have same : a=b := by by_contra ne; exact disj a b ne z hz (eb ▸ memRoot b)
      exact (List.getElem?_eq_getElem hi).trans (congrArg some ((congrArg (fun t : Fin j => (root t).val) same).trans eb))
  · intro i hi b hb ne z hz hz'
    exact disj ⟨i,by omega⟩ ⟨b,by omega⟩ (fun e => ne (congrArg Fin.val e)) z hz hz'
  · have equal (a : Fin j) : (H.filter (G.Adj (u a.val))).card=(G.induce (H:Set V)).degree (tip a) := by
      rw [internal_degree,tipData a]
    have cost : (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) ≤ j*(j-1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact (sum_congr rfl (fun a _ => equal a)).le.trans total
    have extra : (H.filter (G.Adj (u 0))).card < H.card := card_lt_card
      ((ssubset_iff_of_subset (filter_subset _ H)).mpr ⟨u 0,(tip (select 0)).property,
        fun mem => G.loopless.irrefl _ (mem_filter.mp mem).2⟩)
    omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock
namespace OMA.BondyK

def CutPathBills : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (H : Finset V) (j : ℕ), 4 ≤ j →
  (∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X) →
  (∃ d ∈ H, ∃ x ∈ H.erase d, ∃ y ∈ H.erase d, ¬Within G (H.erase d) x y) →
  (∃ l, VL G H l ∧ j ≤ l.length) →
  (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) →
  PathBill G H j

theorem catalogue_of_cut_path_bills (prices : CutPathBills) :
    OMA.BondyTarget := by
  apply catalogue_of_path_bills
  intro V _ _ G _ H j hj conn path cap
  by_cases robust : Robust G H
  · exact robust_path_bill hj robust path cap
  apply prices V G H j hj conn _ path cap
  have size : 3 ≤ H.card := by
    obtain ⟨l,hl,hj'⟩ := path
    have := hl.length_le
    omega
  have bad : ¬∀ (d x : V), x ∈ H.erase d → ∀ y ∈ H.erase d, Within G (H.erase d) x y :=
    fun h => robust ⟨size,h⟩
  push Not at bad
  obtain ⟨d,x,hx,y,hy,apart⟩ := bad
  refine ⟨d,?_,x,hx,y,hy,apart⟩
  by_contra out
  have eq := erase_eq_of_notMem out
  rw [eq] at hx hy apart
  obtain ⟨X,_,chain,inH,head,last⟩ := conn x hx y hy
  obtain ⟨t,xt⟩ := List.head?_eq_some_iff.mp head
  subst X
  obtain ⟨v,p,hp,endP⟩ := walk_of_chain t x chain
  have vy : v=y := Option.some.inj (endP.symm.trans last)
  subst v
  exact apart ⟨p,fun z hz => inH _ (hp ▸ hz)⟩

end OMA.BondyK
end

section
open SimpleGraph Finset
namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V]

def apexGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none,none => False
    | some x,some y => G.Adj x y
    | _,_ => True
  symm := ⟨by intro x y; cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

theorem apex_connected (G : SimpleGraph V) (conn : G.Connected) (enough : 2 ≤ Fintype.card V) :
    (apexGraph G).IsKConnected 2 := by
  classical
  let X := apexGraph G
  refine ⟨by simp; omega,?_⟩
  intro S size
  have unique {x y : Option V} (hx : x ∈ S) (hy : y ∈ S) : x=y := by
    by_contra ne
    have bound := card_le_card (show ({x,y}:Finset (Option V)) ⊆ S by simp [insert_subset_iff,hx,hy])
    rw [card_pair ne] at bound; omega
  let T := ((↑S : Set (Option V))ᶜ : Set (Option V))
  by_cases gone : none ∈ S
  · have clear (x : V) : some x ∈ T := fun h => Option.some_ne_none x (unique h gone)
    let emb : G →g X.induce T := ⟨fun x => ⟨some x,clear x⟩,fun e => e⟩
    have onto (z : T) : ∃ v, emb v = z := by
      obtain ⟨o,ho⟩ := z
      cases o with
      | none => exact (ho gone).elim
      | some v => exact ⟨v,rfl⟩
    letI : Nonempty V := conn.nonempty
    letI : Nonempty T := ⟨emb (Classical.arbitrary V)⟩
    refine ⟨?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    obtain ⟨p⟩ := conn.preconnected a b
    exact ⟨p.map emb⟩
  · let apex : T := ⟨none,gone⟩
    letI : Nonempty T := ⟨apex⟩
    refine ⟨?_⟩
    have toApex (v : T) : (X.induce T).Reachable v apex := by
      obtain ⟨o,ho⟩ := v
      cases o with
      | none => exact Reachable.refl _
      | some w => exact Adj.reachable (show (X.induce T).Adj ⟨some w,ho⟩ apex from trivial)
    intro x y
    exact (toApex x).trans (toApex y).symm

theorem apex_cycle_cap (G : SimpleGraph V) (d : V) {p : ℕ}
    (longest : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ p)
    (u : Option V) (q : (apexGraph G).Walk u u) (hq : q.IsCycle) : q.length ≤ p+1 := by
  have lower (L : List (Option V)) (nd : L.Nodup) (ch : L.IsChain (apexGraph G).Adj)
      (off : none ∉ L) : L.length ≤ p := by
    let proj (a : Option V) := a.getD d
    have restore (a) (ha : a ∈ L) : some (proj a) = a := by
      cases a with
      | none => exact (off ha).elim
      | some x => rfl
    have nd' := nd.map_on (f := proj) (fun a ha b hb eq => (restore a ha).symm.trans ((congrArg some eq).trans (restore b hb)))
    have chain : (L.map proj).IsChain G.Adj := by
      apply (List.isChain_map _).mpr
      apply ch.imp_of_mem_imp
      intro x y hx hy e
      change (apexGraph G).Adj (some (proj x)) (some (proj y))
      rw [restore x hx,restore y hy]; exact e
    simpa using longest _ nd' chain
  have length (z : Option V) (w : (apexGraph G).Walk z z) : w.support.tail.length=w.length := by
    rw [List.length_tail,Walk.length_support]; omega
  by_cases present : none ∈ q.support
  · let w := q.rotate none present
    have cyc : w.IsCycle := hq.rotate present
    have big := cyc.three_le_length
    have live : w.support.tail ≠ [] := by intro e; have len := length _ w; rw [e] at len; simp at len; omega
    have last : w.support.getLast?=some none := (List.getLast?_eq_some_getLast w.support_ne_nil).trans (by rw [Walk.getLast_support])
    have eq := w.cons_tail_support
    have last' := congrArg List.getLast? eq
    rw [List.getLast?_cons_of_ne_nil live,last] at last'
    obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp last'
    have nd := cyc.support_nodup
    rw [hL,List.nodup_append] at nd
    have ch := w.isChain_adj_support
    rw [← eq,hL] at ch
    have small := lower L nd.1 (List.isChain_cons.mp ch).2.left_of_append
      (fun h => nd.2.2 none h none (by simp) rfl)
    have l := length _ w
    rw [hL,List.length_append,List.length_singleton] at l
    have same : w.length=q.length := Walk.length_rotate ..
    omega
  · have small := lower q.support.tail hq.support_nodup q.isChain_adj_support.tail
      (fun h => present (List.mem_of_mem_tail h))
    rw [length] at small
    omega

theorem path_order_mark_cost (G : SimpleGraph V) [DecidableRel G.Adj] {l p : ℕ}
    (hp : 3 ≤ p) (marks : l ≤ p) (root : Fin l ↪ V) (conn : G.Connected)
    (longest : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ p) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)), (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(p-1) := by
  classical
  by_cases small : Fintype.card V ≤ p
  · refine ⟨root,fun _ => .nil,fun _ => Walk.IsPath.nil,?_,?_⟩
    · intro i j ne z hi hj; simp only [Walk.support_nil,List.mem_singleton] at hi hj
      exact ne (root.injective (hi.symm.trans hj))
    · have b (i : Fin l) : G.degree (root i) ≤ p-1 := by have := G.degree_lt_card_verts (root i); omega
      simpa using sum_le_sum (s := univ) (fun i _ => b i)
  let X := apexGraph G
  let emb : V ↪ Option V := ⟨some,Option.some_injective V⟩
  let up (W : Finset V) : Finset (Option V) := insert none (W.map emb)
  have noA (W : Finset V) : none ∉ W.map emb := by simp [emb]
  have cu (W : Finset V) : (up W).card=W.card+1 := by simp [up,noA]
  have within (W) (v : V) : some v ∈ up W ↔ v ∈ W := by
    change emb v ∈ insert none (W.map emb) ↔ _
    rw [mem_insert,mem_map']; simp [emb]
  have bill (W) (v : V) : ((X.neighborFinset (some v)) ∩ up W).card =
      ((G.neighborFinset v) ∩ W).card+1 := by
    have equal : (X.neighborFinset (some v)) ∩ up W = up ((G.neighborFinset v) ∩ W) := by
      ext y
      cases y with
      | none =>
        simp only [mem_inter,mem_neighborFinset,up,mem_insert_self,and_true,iff_true]
        trivial
      | some w => simp only [mem_inter,mem_neighborFinset,within]; rfl
    rw [equal,cu]
  have center (W) : ((X.neighborFinset none) ∩ up W).card = W.card := by
    suffices (X.neighborFinset none) ∩ up W = W.map emb by rw [this,card_map]
    ext z
    cases z with
    | none => simp [noA]
    | some w =>
      change (emb w ∈ (X.neighborFinset none) ∩ up W) ↔ emb w ∈ W.map emb
      rw [mem_inter,mem_map',mem_neighborFinset]
      change True ∧ some w ∈ up W ↔ _
      simp [within]
  have simple (W) (v) (hv : v ∈ W) : ((G.neighborFinset v) ∩ W).card < W.card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset inter_subset_right).mpr ⟨v,hv,fun h => G.notMem_neighborFinset_self v (mem_inter.mp h).1⟩
  have move (W) (non : W.Nonempty) (d : ℕ) (point : ∃ z ∈ up W, ((X.neighborFinset z) ∩ up W).card ≤ d) :
      ∃ v ∈ W, ((G.neighborFinset v) ∩ W).card ≤ d-1 := by
    obtain ⟨z,hz,bound⟩ := point
    cases z with
    | none =>
      obtain ⟨v,hv⟩ := non
      rw [center] at bound
      exact ⟨v,hv,by have := simple W v hv; omega⟩
    | some v =>
      rw [bill] at bound
      exact ⟨v,(within W v).mp hz,by omega⟩
  letI : Nonempty V := conn.nonempty
  have n : p+1 < Fintype.card (Option V) := by simp; omega
  obtain empty | ⟨A,a,ca,ha,lo,peel,ext⟩ := deletion_orders X (m := p+1)
    (by omega) n (apex_connected G conn (by omega)) (apex_cycle_cap G (Classical.arbitrary V) longest)
  · apply bill_for_marks marks root
    exact Or.inl ⟨(p+1)/2-1,by omega,fun W non => move W non _ (empty (up W) (by simp [up]))⟩
  · have centerIn : none ∈ A := by
      by_contra out
      have b := ext none out
      have full : (X.neighborFinset none) ∩ A = A := inter_eq_right.mpr (by
        intro z hz; rw [mem_neighborFinset]; cases z with
        | none => contradiction
        | some _ => trivial)
      rw [full] at b
      omega
    let B := univ.filter (fun v : V => some v ∈ A)
    have bMem (v) : v ∈ B ↔ some v ∈ A := by simp [B]
    have same : A = up B := by
      ext z
      cases z with
      | none => simp [centerIn,up]
      | some v => exact (bMem v).symm.trans (within B v).symm
    have size := congrArg Finset.card same
    rw [cu] at size
    apply bill_for_marks marks root
    right
    refine ⟨B,a-1,by omega,by omega,?_,?_⟩
    · intro W outside
      obtain ⟨v,hv,away⟩ := not_subset.mp outside
      apply move W ⟨v,hv⟩ a
      exact peel (up W) (fun sub => away ((bMem v).mpr (sub ((within W v).mpr hv))))
    · intro v hv
      have b := ext (some v) (fun h => hv ((bMem v).mpr h))
      rw [same,bill] at b
      omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev cutDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) := (S.filter (G.Adj x)).card

def CutConnected (G : SimpleGraph V) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, Within G S x y

def CutCap (G : SimpleGraph V) (S : Finset V) (j : ℕ) :=
  ∀ v (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ S) → q.length < j

structure CutFamily (G : SimpleGraph V) (S M : Finset V) where
  tip : V → V
  region : V → Finset V
  room : ∀ x ∈ M, region x ⊆ S
  route : ∀ x ∈ M, Within G (region x) x (tip x)
  apart : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (region x) (region y)

variable {S M : Finset V} {j : ℕ}

theorem CutFamily.start (a : CutFamily G S M) {x} (hx : x ∈ M) : x ∈ a.region x := by
  obtain ⟨w,h⟩ := a.route x hx
  exact h _ w.start_mem_support

theorem CutFamily.stop (a : CutFamily G S M) {x} (hx : x ∈ M) : a.tip x ∈ a.region x := by
  obtain ⟨w,h⟩ := a.route x hx
  exact h _ w.end_mem_support

theorem CutFamily.injTips (a : CutFamily G S M) {x y} (hx : x ∈ M) (hy : y ∈ M)
    (eq : a.tip x = a.tip y) : x=y := by
  by_contra ne
  exact disjoint_left.mp (a.apart x hx y hy ne) (a.stop hx) (eq ▸ a.stop hy)

theorem cutDeg_lt {x : V} (hx : x ∈ S) : cutDeg G S x < S.card := card_lt_card
  ((ssubset_iff_of_subset (filter_subset _ S)).mpr ⟨x,hx,fun h => G.irrefl (mem_filter.mp h).2⟩)

theorem cut_cap_induced (cap : CutCap G S j) (v : S) (q : (G.induce (S:Set V)).Walk v v)
    (hq : q.IsCycle) : q.length < j := by
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  have room (z) (hz : z ∈ (q.map inc).support) : z ∈ S := by
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact w.property
  have b := cap v.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (S:Set V)).injective) room
  exact (Walk.length_map inc q).symm.le.trans_lt b

theorem cut_four_walk {P : List V} (path : VL G S P) (long : 4 ≤ P.length) :
    ∃ (x y : S) (q : (G.induce (S:Set V)).Walk x y), q.IsPath ∧ 4 ≤ q.support.length := by
  obtain ⟨x,t,rfl⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at long)
  obtain ⟨y,w,ws,_⟩ := walk_of_chain t x path.2.1
  have inner (z) (hz : z ∈ w.support) : z ∈ (S:Set V) := path.2.2 _ (ws ▸ hz)
  let q := w.induce (S:Set V) inner
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  have eq : q.map inc=w := Walk.map_induce w inner
  have wp : w.IsPath := Walk.IsPath.mk' (ws ▸ path.1)
  refine ⟨_,_,q,Walk.IsPath.of_map (f := inc) ((congrArg Walk.IsPath eq).mpr wp),?_⟩
  have d := (Walk.length_map inc q).symm.trans (congrArg Walk.length eq)
  rw [← ws,Walk.length_support] at long
  rw [Walk.length_support,d]
  exact long

theorem cut_price_family {K : ℕ} (sub : M ⊆ S)
    (price : ∀ root : Fin M.card ↪ S,
      ∃ (tip : Fin M.card → S) (arm : ∀ i, (G.induce (S:Set V)).Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧ (∀ i k, i ≠ k → ∀ z ∈ (arm i).support, z ∉ (arm k).support) ∧
      (∑ i, (G.induce (S:Set V)).degree (tip i)) ≤ K) :
    ∃ a : CutFamily G S M, (∑ x ∈ M, cutDeg G S (a.tip x)) ≤ K := by
  classical
  let e := M.equivFin
  let root : Fin M.card ↪ S := ⟨fun i => ⟨(e.symm i).val,sub (e.symm i).property⟩,
    fun i k h => e.symm.injective (Subtype.ext (congrArg (fun z : S => z.val) h))⟩
  obtain ⟨t,w,_,disj,total⟩ := price root
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  let tip (x : V) := if hx : x∈M then (t (e ⟨x,hx⟩)).val else x
  let R (x : V) := if hx : x∈M then ((w (e ⟨x,hx⟩)).map inc).support.toFinset else ∅
  have memR {x z} (hx : x∈M) : z ∈ R x ↔ ∃ v ∈ (w (e ⟨x,hx⟩)).support, v.val=z := by
    simp only [R,dif_pos hx,List.mem_toFinset,Walk.support_map,List.mem_map]; rfl
  let a : CutFamily G S M := {
    tip := tip
    region := R
    room := by
      intro x hx z hz; obtain ⟨v,_,rfl⟩ := (memR hx).mp hz; exact v.property
    route := by
      intro x hx
      let i := e ⟨x,hx⟩
      have hr : (root i).val=x := congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
      have ht : tip x=(t i).val := dif_pos hx
      have route : Within G (R x) (root i).val (t i).val := ⟨(w i).map inc,fun z hz => by
        simp only [R,dif_pos hx,List.mem_toFinset]
        exact hz⟩
      rwa [hr,← ht] at route
    apart := by
      intro x hx y hy ne
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨u,hu,rfl⟩ := (memR hx).mp hz
      obtain ⟨v,hv,eq⟩ := (memR hy).mp hz'
      exact disj _ _ (fun h => ne (congrArg Subtype.val (e.injective h))) u hu (Subtype.ext eq ▸ hv) }
  refine ⟨a,?_⟩
  rw [← sum_attach]
  have eq (x : M) : cutDeg G S (a.tip x)=(G.induce (S:Set V)).degree (t (e x)) := by
    rw [internal_degree]; simp only [a,tip,dif_pos x.property,cutDeg]
  exact (sum_congr rfl (fun x _ => eq x)).le.trans ((Equiv.sum_comp e _).le.trans total)

def CutWitness (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (j : ℕ) : Prop :=
  ∃ (P : List V) (a : CutFamily G S P.toFinset) (x : V), VL G S P ∧ P.length=j ∧ x∈P ∧
    (∑ y ∈ P.toFinset, cutDeg G S (a.tip y)) + max (cutDeg G S (a.tip x)) (j-1) < S.card+j*(j-1)

theorem cut_witness_of_sum {P : List V} (path : VL G S P) (len : P.length=j) (pos : 0<j)
    (a : CutFamily G S P.toFinset) (price : (∑ y ∈ P.toFinset, cutDeg G S (a.tip y)) ≤ j*(j-1)) :
    CutWitness G S j := by
  obtain ⟨x,t,h⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at len; omega)
  have hx : x∈P := by simp [h]
  have hm := List.mem_toFinset.mpr hx
  have b := cutDeg_lt (G := G) (a.room x hm (a.stop hm))
  have n := path.length_le
  exact ⟨P,a,x,path,len,hx,by omega⟩

theorem cut_robust_case {P : List V} (path : VL G S P) (len : P.length=j) (hj : 4≤j)
    (rob : Robust G S) (cap : CutCap G S j) : CutWitness G S j := by
  have n := List.toFinset_card_of_nodup path.1
  obtain ⟨a,price⟩ := cut_price_family (G := G) (M := P.toFinset)
    (fun _ h => path.2.2 _ (List.mem_toFinset.mp h))
    (fun root => block_mark_cost hj (by omega) root rob.induced (cut_cap_induced cap)
      (fun _ => cut_four_walk path (by omega)))
  apply cut_witness_of_sum path len (by omega) a
  simpa only [n,len] using price

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B : Finset V} {d : V}

structure CutSides (G : SimpleGraph V) (S A B : Finset V) (d : V) : Prop where
  cover : A ∪ B = S
  meet : A ∩ B = {d}
  smaller : A.card < S.card ∧ B.card < S.card
  connected : CutConnected G A ∧ CutConnected G B
  separate : ∀ x ∈ A, x ≠ d → ∀ y ∈ B, y ≠ d → ¬ G.Adj x y

theorem CutSides.swap (s : CutSides G S A B d) : CutSides G S B A d :=
  ⟨(union_comm ..).trans s.cover,(inter_comm ..).trans s.meet,s.smaller.symm,s.connected.symm,
    fun x hx hxd y hy hyd e => s.separate y hy hyd x hx hxd e.symm⟩

theorem CutSides.sub (s : CutSides G S A B d) : A ⊆ S := s.cover ▸ subset_union_left

theorem CutSides.common (s : CutSides G S A B d) {z} (ha : z∈A) (hb : z∈B) : z=d := by
  have h := mem_inter.mpr ⟨ha,hb⟩
  rwa [s.meet,mem_singleton] at h

theorem CutSides.boundary (s : CutSides G S A B d) : d∈A ∧ d∈B := by
  apply mem_inter.mp
  simp [s.meet]

theorem CutSides.deg (s : CutSides G S A B d) {x} (hx : x ∈ A) (ne : x≠d) :
    cutDeg G S x=cutDeg G A x := by
  apply congrArg Finset.card
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy,e⟩
    rw [← s.cover,mem_union] at hy
    rcases hy with ha | hb
    · exact ⟨ha,e⟩
    · by_cases eq : y=d
      · exact ⟨eq ▸ s.boundary.1,e⟩
      · exact (s.separate x hx ne y hb eq e).elim
  · exact fun h => ⟨s.sub h.1,h.2⟩

theorem CutSides.at_boundary (s : CutSides G S A B d) :
    cutDeg G S d = cutDeg G A d + cutDeg G B d := by
  unfold cutDeg
  rw [← s.cover,filter_union,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha,e⟩ := mem_filter.mp hx
  exact G.ne_of_adj e (s.common ha (mem_filter.mp hy).1).symm

theorem cut_connected_part (conn : CutConnected G S) (hd : d∈S) (C : V → Prop) [DecidablePred C]
    (stable : ∀ {u v}, Within G (S.erase d) u v → C v → C u) :
    CutConnected G (insert d (S.filter C)) := by
  let T := insert d (S.filter C)
  have route (y : V) (hy : y∈T) : Within G T d y := by
    rcases mem_insert.mp hy with rfl | hy
    · exact Within.refl (mem_insert_self ..)
    obtain ⟨hy,hC⟩ := mem_filter.mp hy
    by_cases eq : y=d
    · subst y; exact Within.refl (mem_insert_self ..)
    obtain ⟨p,path,inside⟩ := (conn d hd y hy).path
    have nd := path.support_nodup
    rw [← p.cons_tail_support,List.nodup_cons] at nd
    have yt : y∈p.support.tail := by
      have h := p.end_mem_support
      rw [← p.cons_tail_support,List.mem_cons] at h
      exact h.resolve_left eq
    refine ⟨p,?_⟩
    intro z hz
    rw [← p.cons_tail_support,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact mem_insert_self .. 
    · have w := within_chain p.isChain_adj_support.tail (W := S.erase d) (fun a ha =>
        mem_erase.mpr ⟨fun he => nd.1 (he ▸ ha),inside a (List.mem_of_mem_tail ha)⟩) hz yt
      exact mem_insert_of_mem (mem_filter.mpr ⟨inside z (List.mem_of_mem_tail hz),stable w hC⟩)
  exact fun x hx y hy => (route x hx).symm.trans (route y hy)

theorem cut_find_sides (conn : CutConnected G S) (hd : d∈S) {x y}
    (hx : x∈S.erase d) (hy : y∈S.erase d) (apart : ¬ Within G (S.erase d) x y) :
    ∃ A B, CutSides G S A B d := by
  classical
  let C := fun z => Within G (S.erase d) x z
  let A := insert d (S.filter C)
  let B := insert d (S.filter (fun z => ¬ C z))
  have aM (z) : z∈A ↔ z=d ∨ z∈S ∧ C z := by simp only [A,mem_insert,mem_filter]
  have bM (z) : z∈B ↔ z=d ∨ z∈S ∧ ¬ C z := by simp only [B,mem_insert,mem_filter]
  have aS : A ⊆ S := by intro z hz; rcases (aM z).mp hz with rfl | h <;> first | exact hd | exact h.1
  have bS : B ⊆ S := by intro z hz; rcases (bM z).mp hz with rfl | h <;> first | exact hd | exact h.1
  have xc : C x := Within.refl hx
  have yout : y∉A := fun h => ((aM y).mp h).elim (mem_erase.mp hy).1 (fun h => apart h.2)
  have xout : x∉B := fun h => ((bM x).mp h).elim (mem_erase.mp hx).1 (fun h => h.2 xc)
  refine ⟨A,B,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · ext z
    rw [mem_union,aM,bM]
    by_cases eq : z=d
    · subst z; simp [hd]
    · tauto
  · ext z; rw [mem_inter,aM,bM,mem_singleton]; tauto
  · exact card_lt_card ((ssubset_iff_of_subset aS).mpr ⟨y,(mem_erase.mp hy).2,yout⟩)
  · exact card_lt_card ((ssubset_iff_of_subset bS).mpr ⟨x,(mem_erase.mp hx).2,xout⟩)
  · exact cut_connected_part conn hd C (fun w h => h.trans w.symm)
  · exact cut_connected_part conn hd (fun z => ¬ C z) (fun w h hu => h (hu.trans w))
  · intro u hu ne v hv ne' e
    obtain ⟨hu,yes⟩ := ((aM u).mp hu).resolve_left ne
    obtain ⟨hv,no⟩ := ((bM v).mp hv).resolve_left ne'
    exact no (yes.trans (Within.edge (mem_erase.mpr ⟨ne,hu⟩) (mem_erase.mpr ⟨ne',hv⟩) e))

theorem cut_induced_connected (conn : CutConnected G S) (non : S.Nonempty) :
    (G.induce (S:Set V)).Connected := by
  obtain ⟨d,hd⟩ := non
  refine { nonempty := ⟨⟨d,hd⟩⟩, preconnected := ?_ }
  intro x y
  obtain ⟨w,inside⟩ := conn x x.property y y.property
  exact ⟨w.induce (S:Set V) inside⟩

theorem cut_short_price {p : ℕ} {M : Finset V} (hp : 3≤p) (conn : CutConnected G S) (non : S.Nonempty)
    (short : ∀ L, VL G S L → L.length ≤ p) (sub : M ⊆ S) (size : M.card ≤ p) :
    ∃ a : CutFamily G S M, (∑ x ∈ M, cutDeg G S (a.tip x)) ≤ M.card*(p-1) := by
  apply cut_price_family sub
  intro root
  apply path_order_mark_cost _ hp size root (cut_induced_connected conn non)
  intro L nd ch
  have vl : VL G S (L.map Subtype.val) := ⟨nd.map Subtype.val_injective,(List.isChain_map _).mpr ch,by
    intro z hz; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property⟩
  simpa using short _ vl

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B M : Finset V} {d : V}

theorem cut_merge_oriented (s : CutSides G S A B d) (sub : M ⊆ S) (hd : d∈M)
    (a : CutFamily G A (M∩A)) (b : CutFamily G B (M∩B))
    (prefer : a.tip d=d → b.tip d=d) :
    ∃ c : CutFamily G S M, (∑ x ∈ M,cutDeg G S (c.tip x)) ≤
      (∑ x ∈ M∩A,cutDeg G A (a.tip x)) + ∑ x ∈ M∩B,cutDeg G B (b.tip x) := by
  classical
  have da := mem_inter.mpr ⟨hd,s.boundary.1⟩
  have db := mem_inter.mpr ⟨hd,s.boundary.2⟩
  have other {x} (hm : x∈M) (no : x∉A) : x∈M∩B := by
    have h := sub hm
    rw [← s.cover,mem_union] at h
    exact mem_inter.mpr ⟨hm,h.resolve_left no⟩
  have cross {x y} (hx : x∈M∩A) (hy : y∈M∩B) (ne : y≠d) : Disjoint (a.region x) (b.region y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have eq := s.common (a.room x hx hz) (b.room y hy hz')
    exact Finset.disjoint_left.mp (b.apart y hy d db ne) (eq ▸ hz') (b.start db)
  let c : CutFamily G S M := {
    tip := fun x => if x∈A then a.tip x else b.tip x
    region := fun x => if x∈A then a.region x else b.region x
    room := by
      intro x hx; split_ifs with h
      · exact (a.room x (mem_inter.mpr ⟨hx,h⟩)).trans s.sub
      · exact (b.room x (other hx h)).trans s.swap.sub
    route := by
      intro x hx; split_ifs with h
      · exact a.route x (mem_inter.mpr ⟨hx,h⟩)
      · exact b.route x (other hx h)
    apart := by
      intro x hx y hy ne
      by_cases xa : x∈A <;> by_cases ya : y∈A <;> simp only [if_pos,if_neg,xa,ya,ite_true,ite_false]
      · exact a.apart x (mem_inter.mpr ⟨hx,xa⟩) y (mem_inter.mpr ⟨hy,ya⟩) ne
      · exact cross (mem_inter.mpr ⟨hx,xa⟩) (other hy ya) (fun e => ya (e ▸ s.boundary.1))
      · exact (cross (mem_inter.mpr ⟨hy,ya⟩) (other hx xa) (fun e => xa (e ▸ s.boundary.1))).symm
      · exact b.apart x (other hx xa) y (other hy ya) ne }
  refine ⟨c,?_⟩
  have part : M=(M∩A) ∪ (M∩B).erase d := by
    ext x
    constructor
    · intro hx; by_cases h : x∈A
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => h (e ▸ s.boundary.1),other hx h⟩)
    · intro h; rcases mem_union.mp h with h | h
      · exact (mem_inter.mp h).1
      · exact (mem_inter.mp (mem_of_mem_erase h)).1
  have sep : Disjoint (M∩A) ((M∩B).erase d) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_erase.mp hy).1 (s.common (mem_inter.mp hx).2 (mem_inter.mp (mem_of_mem_erase hy)).2)
  have left (x) (hx : x∈M∩A) : cutDeg G S (c.tip x) ≤
      cutDeg G A (a.tip x) + if x=d then cutDeg G B (b.tip d) else 0 := by
    change cutDeg G S (if x∈A then a.tip x else b.tip x) ≤ _
    rw [if_pos (mem_inter.mp hx).2]
    by_cases atD : a.tip x=d
    · have eq : x=d := by
        by_contra ne
        exact Finset.disjoint_left.mp (a.apart x hx d da ne) (atD ▸ a.stop hx) (a.start da)
      subst x
      rw [atD,prefer atD,s.at_boundary,if_pos rfl]
    · rw [s.deg (a.room x hx (a.stop hx)) atD]
      omega
  have right (x) (hx : x∈(M∩B).erase d) : cutDeg G S (c.tip x)=cutDeg G B (b.tip x) := by
    obtain ⟨ne,hm⟩ := mem_erase.mp hx
    have no : x∉A := fun h => ne (s.common h (mem_inter.mp hm).2)
    change cutDeg G S (if x∈A then a.tip x else b.tip x)=_
    rw [if_neg no]
    apply s.swap.deg (b.room x hm (b.stop hm))
    intro eq
    exact Finset.disjoint_left.mp (b.apart x hm d db ne) (eq ▸ b.stop hm) (b.start db)
  have le := sum_le_sum left
  rw [sum_add_distrib] at le
  simp only [sum_ite_eq',if_pos da] at le
  have split := sum_erase_add (M∩B) (fun x => cutDeg G B (b.tip x)) db
  conv_lhs => arg 1; rw [part]
  rw [sum_union sep,sum_congr rfl right]
  omega

theorem cut_merge (s : CutSides G S A B d) (sub : M ⊆ S) (hd : d∈M)
    (a : CutFamily G A (M∩A)) (b : CutFamily G B (M∩B)) :
    ∃ c : CutFamily G S M, (∑ x ∈ M,cutDeg G S (c.tip x)) ≤
      (∑ x ∈ M∩A,cutDeg G A (a.tip x)) + ∑ x ∈ M∩B,cutDeg G B (b.tip x) := by
  by_cases orient : a.tip d=d → b.tip d=d
  · exact cut_merge_oriented s sub hd a b orient
  · have rev : b.tip d=d → a.tip d=d := by tauto
    simpa only [Nat.add_comm] using cut_merge_oriented s.swap sub hd b a rev

theorem cut_chain_side (s : CutSides G S A B d) {P : List V} (chain : P.IsChain G.Adj)
    (room : ∀ z∈P, z∈S) (avoid : d∉P) :
    (∀ z∈P,z∈A) ∨ (∀ z∈P,z∈B) := by
  induction P with
  | nil => exact Or.inl (by simp)
  | cons x t ih =>
    have sx := room x (by simp)
    rw [← s.cover,mem_union] at sx
    have xd : x≠d := fun e => avoid (by simp [e])
    cases t with
    | nil => simpa using sx
    | cons y t =>
      have adj := (List.isChain_cons_cons.mp chain).1
      have yd : y≠d := fun e => avoid (by simp [e])
      rcases ih (List.isChain_cons.mp chain).2 (fun z hz => room z (List.mem_cons_of_mem _ hz))
        (fun h => avoid (List.mem_cons_of_mem _ h)) with ha | hb
      · left
        have xa : x∈A := sx.resolve_right (fun xb => s.separate y (ha y (by simp)) yd x xb xd adj.symm)
        simpa only [List.forall_mem_cons] using And.intro xa ha
      · right
        have xb : x∈B := sx.resolve_left (fun xa => s.separate x xa xd y (hb y (by simp)) yd adj)
        simpa only [List.forall_mem_cons] using And.intro xb hb

theorem cut_both_short {P : List V} {j : ℕ} (s : CutSides G S A B d) (path : VL G S P) (len : P.length=j)
    (hj : 4≤j) (shortA : ∀ L, VL G A L → L.length ≤ j-1)
    (shortB : ∀ L, VL G B L → L.length ≤ j-1) : CutWitness G S j := by
  classical
  let M := P.toFinset
  have size : M.card=j := (List.toFinset_card_of_nodup path.1).trans len
  have sub : M ⊆ S := fun _ h => path.2.2 _ (List.mem_toFinset.mp h)
  have missing {T : Finset V} (sh : ∀ L, VL G T L → L.length ≤ j-1) : ¬ M ⊆ T := by
    intro h
    have := sh P ⟨path.1,path.2.1,fun _ hz => h (List.mem_toFinset.mpr hz)⟩
    omega
  have count {T : Finset V} (h : ¬ M ⊆ T) : (M∩T).card ≤ j-1 := by
    obtain ⟨x,hx,no⟩ := not_subset.mp h
    have := card_lt_card ((ssubset_iff_of_subset (inter_subset_left : M∩T ⊆ M)).mpr
      ⟨x,hx,fun hm => no (mem_inter.mp hm).2⟩)
    omega
  have dm : d∈M := by
    by_contra no
    rcases cut_chain_side s path.2.1 path.2.2 (fun h => no (List.mem_toFinset.mpr h)) with h | h
    · exact missing shortA (fun _ hz => h _ (List.mem_toFinset.mp hz))
    · exact missing shortB (fun _ hz => h _ (List.mem_toFinset.mp hz))
  obtain ⟨a,ha⟩ := cut_short_price (by omega : 3≤j-1) s.connected.1 ⟨d,s.boundary.1⟩
    shortA inter_subset_right (count (missing shortA))
  obtain ⟨b,hb⟩ := cut_short_price (by omega : 3≤j-1) s.connected.2 ⟨d,s.boundary.2⟩
    shortB inter_subset_right (count (missing shortB))
  obtain ⟨c,hc⟩ := cut_merge s sub dm a b
  have card := card_union_add_card_inter (M∩A) (M∩B)
  rw [← inter_union_distrib_left,s.cover,inter_eq_left.mpr sub] at card
  have meet : (M∩A)∩(M∩B)={d} := by
    ext z
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨⟨_,hz⟩,_,hz'⟩; exact s.common hz hz'
    · rintro rfl; exact ⟨⟨dm,s.boundary.1⟩,dm,s.boundary.2⟩
  rw [meet,card_singleton,size] at card
  apply cut_witness_of_sum path len (by omega) c
  calc
    _ ≤ _ := hc
    _ ≤ _ := Nat.add_le_add ha hb
    _ = (j+1)*(j-2) := by rw [← Nat.add_mul,← card]; congr 1
    _ ≤ j*(j-1) := by
      have h1 : j-1=(j-2)+1 := by omega
      rw [h1,Nat.mul_add,Nat.add_mul]; simp

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B M : Finset V} {d : V} {j : ℕ}

theorem cut_closed_list {x : V} {t : List V} (path : VL G S (x::t)) (cap : CutCap G S j)
    (long : 3≤(x::t).length) {y : V} (last : (x::t).getLast?=some y) (edge : G.Adj y x) :
    (x::t).length<j := by
  obtain ⟨v,p,hp,hl⟩ := walk_of_chain t x path.2.1
  obtain rfl := Option.some.inj (hl.symm.trans last)
  have wp : p.IsPath := Walk.IsPath.mk' (hp ▸ path.1)
  have len : p.length+1=(x::t).length := p.length_support.symm.trans (congrArg List.length hp)
  have cyc : (p.cons edge).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨wp,fun he => ?_⟩
    rw [Sym2.eq_swap] at he
    have h := start_edge p wp he
    have hy := p.getVert_length
    have := wp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy,← h])
    omega
  have inP {z} (hz : z∈p.support) := path.2.2 z (hp ▸ hz)
  have h := cap v _ cyc (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact inP p.end_mem_support
    · exact inP hz)
  exact len ▸ h

theorem cut_low_vertex (non : M.Nonempty) (sub : M ⊆ S) (cap : CutCap G S j) (hj : 4≤j) :
    ∃ v∈M, cutDeg G M v ≤ j-2 := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨v,Q,path,all⟩ := exists_headmax (G := G) hx
  have contained : M.filter (G.Adj v) ⊆ (Q.take (j-2)).toFinset := by
    intro z hz
    obtain ⟨hz,edge⟩ := mem_filter.mp hz
    have on := (List.mem_cons.mp (all z hz edge)).resolve_left (G.ne_of_adj edge).symm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem on
    have small : k<j-2 := by
      by_contra! big
      let L := v :: Q.take (k+1)
      have pref : L=(v::Q).take (k+2) := rfl
      have vl : VL G S L := by
        rw [pref]; exact ⟨path.1.take,path.2.1.take _,fun z hm => sub (path.2.2 z (List.mem_of_mem_take hm))⟩
      have nk : L.length=k+2 := by simp [L,Nat.min_eq_left (show k+1≤Q.length by omega)]
      have last : L.getLast?=some Q[k] := getLast_take_succ (a := v) (List.getElem?_eq_getElem hk)
      have bound := cut_closed_list vl cap (by change 3≤L.length; omega) last edge.symm
      change L.length<j at bound
      omega
    apply List.mem_toFinset.mpr
    have hlen : k < (Q.take (j-2)).length := by simp; omega
    simpa using List.getElem_mem hlen
  exact ⟨v,path.2.2 _ (by simp), (card_le_card contained).trans
    ((List.toFinset_card_le _).trans (by simp))⟩

theorem CutSides.low (s : CutSides G S A B d) (cap : CutCap G S j) (hj : 4≤j) :
    ∃ v∈B, cutDeg G S v ≤ j-1 := by
  have non : (B.erase d).Nonempty := by
    obtain ⟨v,hs,ha⟩ := exists_mem_notMem_of_card_lt_card s.smaller.1
    rw [← s.cover,mem_union] at hs
    exact ⟨v,mem_erase.mpr ⟨fun e => ha (e ▸ s.boundary.1),hs.resolve_left ha⟩⟩
  obtain ⟨v,hv,b⟩ := cut_low_vertex non ((erase_subset ..).trans s.swap.sub) cap hj
  have vb := mem_of_mem_erase hv
  refine ⟨v,vb,?_⟩
  rw [s.swap.deg vb (mem_erase.mp hv).1]
  have bound : cutDeg G B v ≤ cutDeg G (B.erase d) v + 1 := by
    have sub : B.filter (G.Adj v) ⊆ insert d ((B.erase d).filter (G.Adj v)) := by
      intro y hy
      by_cases e : y=d
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  omega

theorem cut_restore_sum (s : CutSides G S A B d) (a : CutFamily G A M) :
    (∑ x ∈ M,cutDeg G S (a.tip x)) ≤ (∑ x ∈ M,cutDeg G A (a.tip x)) + (S.card-A.card) := by
  classical
  have deg (x) (hx : x∈M) (ne : a.tip x≠d) := s.deg (a.room x hx (a.stop hx)) ne
  by_cases hit : ∃ t∈M, a.tip t=d
  · obtain ⟨t,ht,e⟩ := hit
    have pair := card_union_add_card_inter A B
    rw [s.cover,s.meet,card_singleton] at pair
    have bd := cutDeg_lt (G := G) s.boundary.2
    rw [← sum_erase_add M _ ht,← sum_erase_add M (fun x => cutDeg G A (a.tip x)) ht]
    have same (i) (hi : i∈M.erase t) := deg i (mem_of_mem_erase hi)
      (fun h => (mem_erase.mp hi).1 (a.injTips (mem_of_mem_erase hi) ht (h.trans e.symm)))
    rw [sum_congr rfl same,e,s.at_boundary]
    omega
  · have same (x) (hx : x∈M) := deg x hx (fun e => hit ⟨x,hx,e⟩)
    rw [sum_congr rfl same]; omega

theorem cut_lift (s : CutSides G S A B d) (cap : CutCap G S j) (hj : 4≤j)
    (witness : CutWitness G A j) : CutWitness G S j := by
  classical
  obtain ⟨P,a,t,path,len,ht,price⟩ := witness
  let M := P.toFinset
  have tm : t∈M := List.mem_toFinset.mpr ht
  have vl : VL G S P := ⟨path.1,path.2.1,fun z hz => s.sub (path.2.2 z hz)⟩
  have total := cut_restore_sum s a
  have n := card_le_card s.sub
  let lifted : CutFamily G S M := { a with room := fun x hx => (a.room x hx).trans s.sub }
  by_cases ok : cutDeg G S (a.tip t) ≤ max (cutDeg G A (a.tip t)) (j-1)
  · refine ⟨P,lifted,t,vl,len,ht,?_⟩
    change (∑ x ∈ P.toFinset,cutDeg G S (a.tip x)) + _ < _
    change _ + max (cutDeg G S (a.tip t)) (j-1) < _
    omega
  have atD : a.tip t=d := by
    by_contra ne
    exact ok ((s.deg (a.room t tm (a.stop tm)) ne).le.trans (le_max_left ..))
  obtain ⟨v,hv,cheap⟩ := s.low cap hj
  let R (x : V) := if x=t then a.region x ∪ B else a.region x
  let tip (x : V) := if x=t then v else a.tip x
  have clear {x} (hx : x∈M) (ne : x≠t) : Disjoint (a.region x) B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    have eq := s.common (a.room x hx hz) hb
    exact Finset.disjoint_left.mp (a.apart x hx t tm ne) (eq ▸ hz) (atD ▸ a.stop tm)
  let c : CutFamily G S M := {
    region := R
    tip := tip
    room := by
      intro x hx; simp only [R]; split_ifs
      · exact union_subset ((a.room x hx).trans s.sub) s.swap.sub
      · exact (a.room x hx).trans s.sub
    route := by
      intro x hx; by_cases e : x=t
      · subst x; simp only [R,tip,if_true]
        have w := (a.route t hx).mono (subset_union_left (s₂ := B))
        rw [atD] at w
        exact w.trans ((s.connected.2 d s.boundary.2 v hv).mono subset_union_right)
      · simp only [R,tip,if_neg e]; exact a.route x hx
    apart := by
      intro x hx y hy ne
      by_cases e : x=t
      · subst x; simp only [R,if_pos rfl,if_neg ne.symm,disjoint_union_left]
        exact ⟨a.apart t hx y hy ne,(clear hy ne.symm).symm⟩
      by_cases f : y=t
      · subst y; simp only [R,if_pos rfl,if_neg e,disjoint_union_right]
        exact ⟨a.apart x hx t hy ne,clear hx ne⟩
      simp only [R,if_neg e,if_neg f]; exact a.apart x hx y hy ne }
  have le : (∑ x∈M,cutDeg G S (tip x)) ≤ ∑ x∈M,cutDeg G S (a.tip x) := by
    apply sum_le_sum
    intro x _; by_cases e : x=t
    · subst x; simp only [tip,if_true]; omega
    · simp [tip,e]
  refine ⟨P,c,t,vl,len,ht,?_⟩
  change (∑ x∈M,cutDeg G S (tip x)) + max (cutDeg G S (tip t)) (j-1) < _
  simp only [tip,if_pos rfl] at le ⊢
  dsimp [M] at le ⊢
  omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cut_witness_exists {S : Finset V} {j : ℕ} (hj : 4≤j) (conn : CutConnected G S)
    (long : ∃ L, VL G S L ∧ j≤L.length) (cap : CutCap G S j) : CutWitness G S j := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨L,hL,large⟩ := long
    let P := L.take j
    have len : P.length=j := by simp [P,Nat.min_eq_left large]
    have path : VL G S P := ⟨hL.1.take,hL.2.1.take _,fun z hz => hL.2.2 z (List.mem_of_mem_take hz)⟩
    by_cases rob : Robust G S
    · exact cut_robust_case path len hj rob cap
    have size := path.length_le
    have bad : ¬ ∀ (d x : V), x∈S.erase d → ∀ y∈S.erase d, Within G (S.erase d) x y :=
      fun h => rob ⟨by omega,h⟩
    push Not at bad
    obtain ⟨d,x,hx,y,hy,bad⟩ := bad
    have hd : d∈S := by
      by_contra out
      rw [erase_eq_of_notMem out] at hx hy bad
      exact bad (conn x hx y hy)
    obtain ⟨A,B,s⟩ := cut_find_sides conn hd hx hy bad
    have localCap {T : Finset V} (sub : T ⊆ S) : CutCap G T j :=
      fun v q h inside => cap v q h (fun z hz => sub (inside z hz))
    by_cases ha : ∃ Q, VL G A Q ∧ j≤Q.length
    · exact cut_lift s cap hj (ih A.card (by have := s.smaller.1; omega) s.connected.1 ha (localCap s.sub) rfl)
    by_cases hb : ∃ Q, VL G B Q ∧ j≤Q.length
    · exact cut_lift s.swap cap hj (ih B.card (by have := s.smaller.2; omega) s.connected.2 hb (localCap s.swap.sub) rfl)
    apply cut_both_short s path len hj
    · intro Q hQ; by_contra! h; exact ha ⟨Q,hQ,by omega⟩
    · intro Q hQ; by_contra! h; exact hb ⟨Q,hQ,by omega⟩

theorem cut_witness_bill {S : Finset V} {j : ℕ} (price : CutWitness G S j) : PathBill G S j := by
  classical
  obtain ⟨P,a,t,hP,len,ht,total⟩ := price
  let f (i : ℕ) := P.getD i t
  have root {i : ℕ} (hi : i < P.length) : f i ∈ P.toFinset := List.mem_toFinset.mpr (getD_mem hi)
  choose w paths room using fun (x : P.toFinset) => (a.route x x.property).path
  let R (i : ℕ) := if h : i<P.length then (w ⟨f i,root h⟩).support else []
  let u (i : ℕ) := a.tip (f i)
  have link : Link G S P R u := by
    refine ⟨hP,?_,?_⟩
    · intro i hi
      let x : P.toFinset := ⟨f i,root hi⟩
      have eq : R i=(w x).support := dif_pos hi
      rw [eq]
      refine ⟨⟨(paths x).support_nodup,(w x).isChain_adj_support,
          fun z hz => a.room x x.property (room x z hz)⟩,?_,?_,?_⟩
      · rw [← (w x).cons_tail_support,getElem?_getD (d := t) hi]; rfl
      · exact (List.getLast?_eq_some_getLast (w x).support_ne_nil).trans (by rw [Walk.getLast_support])
      · intro z hz onP
        have hm := List.mem_toFinset.mpr onP
        have same : f i=z := by
          by_contra ne
          exact Finset.disjoint_left.mp (a.apart _ x.property z hm ne) (room x z hz) (a.start hm)
        exact (getElem?_getD (d := t) hi).trans (congrArg some same)
    · intro i hi k hk ne z hz hz'
      simp only [R,dif_pos hi,dif_pos hk] at hz hz'
      exact Finset.disjoint_left.mp (a.apart _ (root hi) _ (root hk) (fun h => ne (getD_inj hP.1 hi hk h)))
        (room ⟨f i,root hi⟩ z hz) (room ⟨f k,root hk⟩ z hz')
  obtain ⟨k,hk,eq⟩ := exists_getD (d := t) ht
  have imageEq : (range j).image f=P.toFinset := by
    ext x; rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact List.mem_toFinset.mp (root (by have := mem_range.mp hi; omega))
    · intro hx; obtain ⟨i,hi,eq⟩ := exists_getD (d := t) hx
      exact ⟨i,mem_range.mpr (by omega),eq⟩
  have inj : Set.InjOn f (range j : Finset ℕ) := by
    intro i hi k hk e
    exact getD_inj hP.1 (by have := mem_range.mp hi; omega) (by have := mem_range.mp hk; omega) e
  have sumEq : (∑ x ∈ (range j).image f, cutDeg G S (a.tip x)) =
      ∑ i ∈ range j, cutDeg G S (a.tip (f i)) := sum_image inj
  rw [imageEq] at sumEq
  refine ⟨P,R,u,k,link,len,by omega,?_⟩
  change (∑ i ∈ range j,cutDeg G S (a.tip (f i))) + cutDeg G S (a.tip (f k)) < _
  change f k=t at eq
  rw [← sumEq,eq]
  omega

theorem cut_path_bills : CutPathBills := by
  intro V _ _ G _ H j hj conn _ long cap
  apply cut_witness_bill
  apply cut_witness_exists hj _ long cap
  intro x hx y hy
  obtain ⟨L,_,ch,inside,head,last⟩ := conn x hx y hy
  exact within_chain ch inside (List.mem_of_head? head) (List.mem_of_getLast? last)

end OMA.BondyK
end

theorem OMA.solution : OMA.BondyTarget :=
  OMA.BondyK.catalogue_of_cut_path_bills OMA.BondyK.cut_path_bills

