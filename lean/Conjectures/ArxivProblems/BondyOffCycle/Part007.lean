import Conjectures.ArxivProblems.BondyOffCycle.Part006

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/


section
open SimpleGraph Finset
namespace OMA.BondyK
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

theorem two_k_le_cycle (cy : Cy G c f) (comp : Comp G f H) {k : ℕ} (sep : KSep G k)
    (enough : k ≤ H.card) : 2*k ≤ c := by
  classical
  have hc : 0<c := by have := cy.three; omega
  letI : NeZero c := ⟨by omega⟩
  obtain ⟨P,paths,apart⟩ := menger_trim H ((range c).image f) k (block_sep cy comp sep subset_rfl enough)
  choose d a w M parts head last hd hat edge inH _ _ _ using fun i => path_parts cy comp subset_rfl (paths i)
  choose tt htt using hat
  let pos (i : Fin k) : Fin c := ⟨tt i % c,Nat.mod_lt _ hc⟩
  have eval (i) : f (pos i).val=a i := (cy.mod _).symm.trans (htt i)
  have inP (i) : a i ∈ P i := by rw [parts i]; simp
  have inject : Function.Injective pos := by
    intro i j eq
    by_contra ne
    have e : a i=a j := (eval i).symm.trans ((congrArg (fun r : Fin c => f r.val) eq).trans (eval j))
    exact apart i j ne _ (inP i) (e ▸ inP j)
  have att (i) : Att G f H (pos i).val := ⟨w i,inH i _ (List.mem_of_getLast? (last i)),
    by rw [eval]; exact (edge i).symm⟩
  have avoid (i j) : finRotate c (pos i) ≠ pos j := by
    intro eq
    have e := congrArg Fin.val eq
    rw [finRotate_apply] at e
    have val : ((pos i).val + 1) % c = (pos j).val := by simpa [Fin.val_add,Nat.add_mod_mod] using e
    obtain ⟨v,hv,adj⟩ := att j
    rw [← val, ← cy.mod] at adj
    exact G1 cy comp (att i) v hv adj
  let e : Fin k ⊕ Fin k ↪ Fin c := ⟨Sum.elim pos (fun i => finRotate c (pos i)),by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (inject h)
      | inr j => exact (avoid j i h.symm).elim
    | inr i =>
      cases b with
      | inl j => exact (avoid i j h).elim
      | inr j => exact congrArg Sum.inr (inject ((finRotate c).injective h))⟩
  have h := Fintype.card_le_of_embedding e
  simpa [two_mul] using h

theorem weighted_order (cy : Cy G c f) (comp : Comp G f H) {δ j : ℕ}
    (mindeg : ∀ z, δ ≤ G.degree z) {P : List V} {R : ℕ → List V} {u : ℕ → V}
    (link : Link G H P R u) (len : P.length=j) (room : j+1 ≤ c)
    {cheap : ℕ} (index : cheap<j)
    (bill : (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) +
      (H.filter (G.Adj (u cheap))).card < H.card + j*(j-1)) :
    (j+1)*δ < Fintype.card V+j*(j-1) := by
  let W := Wp G c f u j
  let nb (i) := (cn G f (u i) 0 c).card
  let cost (i) := (H.filter (G.Adj (u i))).card
  have inH (i) (hi : i<j) : u i ∈ H := by
    obtain ⟨p,_,last,_⟩ := link.r i (len ▸ hi)
    exact p.2.2 _ (List.mem_of_getLast? last)
  have deg (i) (hi : i<j) : δ ≤ nb i+cost i :=
    (mindeg _).trans_eq (deg_H cy comp (inH i hi))
  have bound (i) (hi : i<j) : nb i ≤ W.card := by
    apply card_le_card
    intro t ht
    obtain ⟨hr,edge⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hr,i,mem_filter.mpr ⟨mem_range.mpr hi,edge⟩⟩
  have space : (∑ i ∈ range j, nb i) + nb cheap ≤ c := by
    by_cases enough : 2 ≤ W.card
    · have charge := L20 cy comp link (by simpa only [len] using enough)
      rw [len] at charge
      exact (Nat.add_le_add_left (bound cheap index) _).trans charge
    · have one (i) (hi : i ∈ range j) : nb i ≤ 1 := (bound i (mem_range.mp hi)).trans (by omega)
      have sum : (∑ i ∈ range j, nb i) ≤ j := by simpa using sum_le_sum one
      have other := bound cheap index
      omega
  have total := sum_le_sum (s := range j) (fun i hi => deg i (mem_range.mp hi))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
  have extra := deg cheap index
  have size := n_split cy comp
  change (∑ i ∈ range j, cost i)+cost cheap < _ at bill
  rw [Nat.add_mul,Nat.one_mul]
  omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock
namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

theorem residual_cycle_contra (cy : Cy G c f) (comp : Comp G f H)
    {u : V} (p : G.Walk u u) (cycle : p.IsCycle) (inside : ∀ z ∈ p.support, z ∈ H)
    (longest : ∀ (x : V) (q : G.Walk x x), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length ≤ p.length)
    {k δ : ℕ} (hk : 4 ≤ k) (km : k ≤ p.length) (cap : p.length ≤ 2*k+2)
    (long : δ+1 ≤ p.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ) (sep : KSep G k) : False := by
  classical
  obtain ⟨D,sD,dH,rob,ext⟩ := maximal_bill (G := G) (H := H) (cycle_robust p cycle)
    (fun z hz => inside z (List.mem_toFinset.mp hz))
  have on (z) (hz : z ∈ p.support) : z ∈ (D:Set V) := sD (List.mem_toFinset.mpr hz)
  let Q := p.induce (D:Set V) on
  let inc := (Embedding.induce (G := G) (D:Set V)).toHom
  have lift : Q.map inc = p := Walk.map_induce p on
  have len : Q.length=p.length := (Walk.length_map ..).symm.trans (congrArg Walk.length lift)
  have isCycle : Q.IsCycle := Walk.IsCycle.of_map (f := inc) ((congrArg Walk.IsCycle lift).mpr cycle)
  have order : (G.induce (D:Set V)).circumference = Q.length := by
    apply le_antisymm _ (le_circumference Q isCycle)
    apply csSup_le (show (G.induce (D:Set V)).cycleLengths.Nonempty from ⟨Q.length,_,Q,isCycle,rfl⟩)
    rintro n ⟨w,q,hq,rfl⟩
    have room : ∀ z ∈ (q.map inc).support, z ∈ H := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact dH a.property
    have bound := longest w.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (D:Set V)).injective) room
    exact (Walk.length_map inc q).symm.le.trans (bound.trans_eq len.symm)
  apply long_cycle_block_contra cy comp dH Q isCycle order rob.induced hk (len ▸ km)
    (len ▸ cap) (len ▸ long) mindeg size sep ext

end OMA.BondyK
end

section
open SimpleGraph Finset
namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

def PathBill (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (j : ℕ) : Prop :=
  ∃ (P : List V) (R : ℕ → List V) (u : ℕ → V) (t : ℕ), Link G H P R u ∧
    P.length=j ∧ t<j ∧ (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) +
      (H.filter (G.Adj (u t))).card < H.card+j*(j-1)

lemma open_cycle {u : V} (p : G.Walk u u) (cycle : p.IsCycle)
    (inside : ∀ z ∈ p.support, z ∈ H) :
    ∃ l, VL G H l ∧ CL G l ∧ l.length=p.length := by
  cases p with
  | nil => simp at cycle
  | @cons _ y _ e r =>
    rw [Walk.cons_isCycle_iff] at cycle
    have path := cycle.1
    have head : r.support.head? = some y := by rw [← r.cons_tail_support]; rfl
    have last : r.support.getLast? = some _ := (List.getLast?_eq_some_getLast r.support_ne_nil).trans (by rw [Walk.getLast_support])
    refine ⟨r.support,⟨path.support_nodup,r.isChain_adj_support,fun z hz => inside z (List.mem_cons_of_mem _ hz)⟩,
      ⟨r.isChain_adj_support,?_⟩,by simp⟩
    intro a ha b hb
    rw [last] at ha
    rw [head] at hb
    cases ha; cases hb
    exact e

theorem coreK_of_path_bills (cy : Cy G c f) (comp : Comp G f H) {k δ : ℕ}
    (hk : 4 ≤ k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V+k*(k-1) ≤ (k+1)*δ) (sep : KSep G k)
    {P : List V} (path : VL G H P) (large : k ≤ P.length)
    (bills : ∀ j, k ≤ j → j+1 ≤ 2*k → (∃ l, VL G H l ∧ j ≤ l.length) →
      (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length<j) →
      PathBill G H j) : False := by
  classical
  have outer := two_k_le_cycle cy comp sep (large.trans path.length_le)
  have pay (j) (kj : k≤j) (hj : j+1 ≤ 2*k) (existsPath : ∃ l, VL G H l ∧ j ≤ l.length)
      (cycles : ∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length<j) :
      (j+1)*δ < Fintype.card V+j*(j-1) := by
    obtain ⟨p,R,u,t,link,len,idx,bill⟩ := bills j kj hj existsPath cycles
    exact weighted_order cy comp mindeg link len (hj.trans outer) idx bill
  let S (i : ℕ) := ∃ (x : V) (q : G.Walk x x), q.IsCycle ∧ (∀ z ∈ q.support, z ∈ H) ∧ q.length=i
  by_cases found : ∃ i, k ≤ i ∧ S i
  swap
  · apply (Nat.not_lt_of_ge size)
    apply pay k (by omega) (by omega) ⟨P,path,large⟩
    intro x q hq incl
    by_contra! bound
    exact found ⟨_,bound,x,q,hq,incl,rfl⟩
  obtain ⟨i,ki,x,w,hw,mw,wi⟩ := found
  let m := Nat.findGreatest S (Fintype.card V)
  have existsW : S w.length := ⟨x,w,hw,mw,rfl⟩
  obtain ⟨a,Q,hQ,inH,len⟩ := Nat.findGreatest_spec (P := S) (cycle_length_le w hw) existsW
  have km : k ≤ m := (ki.trans_eq wi.symm).trans (Nat.le_findGreatest (cycle_length_le w hw) existsW)
  have maxQ (z) (r : G.Walk z z) (hr : r.IsCycle) (sub : ∀ y ∈ r.support, y ∈ H) : r.length ≤ m :=
    Nat.le_findGreatest (cycle_length_le r hr) (show S r.length from ⟨z,r,hr,sub,rfl⟩)
  by_cases big : 2*k ≤ m+2
  · obtain ⟨l,hl,cl,ll⟩ := open_cycle Q hQ inH
    have card := List.toFinset_card_of_nodup hl.1
    exact linked_contra cy comp mindeg (by omega) size sep (D := l.toFinset)
      (fun z hz => hl.2.2 z (List.mem_toFinset.mp hz)) (by omega) (cyc_linked hl cl.2 (by omega))
  by_cases long : δ+1 ≤ m+k
  · exact residual_cycle_contra cy comp Q hQ inH (fun z r hr ss => (maxQ z r hr ss).trans_eq len.symm)
      hk (by omega) (by omega) (by omega) mindeg size sep
  by_cases longer : ∃ l, VL G H l ∧ m+1 ≤ l.length
  · have bad := pay (m+1) (by omega) (by omega) longer (fun z r hr sub => by have := maxQ z r hr sub; omega)
    simp only [Nat.add_sub_cancel] at bad
    have km' : k-1+1=k := by omega
    have diff : (0:ℤ) ≤ ((m:ℤ)+1-k)*((δ:ℤ)-(m+k)) :=
      mul_nonneg (by omega) (by omega)
    zify at size bad
    push_cast at *
    nlinarith
  let p := Nat.findGreatest (fun j => ∃ l, VL G H l ∧ l.length=j) H.card
  obtain ⟨l,hl,ll⟩ := Nat.findGreatest_spec (P := fun j => ∃ l, VL G H l ∧ l.length=j) path.length_le ⟨P,path,rfl⟩
  have lm (z) (hz : VL G H z) : z.length ≤ l.length :=
    (Nat.le_findGreatest hz.length_le (show ∃ q, VL G H q ∧ q.length=z.length from ⟨z,hz,rfl⟩)).trans_eq ll.symm
  have kl := large.trans (lm P path)
  have less : l.length ≤ m := by by_contra! no; exact longer ⟨l,hl,no⟩
  obtain ⟨R,u,paths,apart,total,_⟩ := residual H l hl (by intro eq; simp [eq] at kl; omega) lm
    (max 2 H.card) (by omega) (fun z hz _ _ => hz.length_le.trans (Nat.le_max_right ..))
  exact resid_contra cy comp mindeg (by omega) size ⟨hl,paths,apart⟩ kl total (Or.inl ⟨by omega,by omega⟩)

end OMA.BondyK
end

section
open SimpleGraph Finset

namespace OMA.CycleLinkage
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bill_shift (d a : ℕ) : (∑ i ∈ range d, (a+i)) = d*a + ∑ i ∈ range d, i := by
  rw [sum_add_distrib]; simp

theorem bill_core (l M a : ℕ) (small : l ≤ a+M) (gap : a<M) :
    (∑ i ∈ range l, ceiling l M a i) ≤ l*(a+M-1) := by
  by_cases low : l ≤ M
  · have point (i) (hi : i ∈ range l) : ceiling l M a i ≤ a+M-1 := by
      have := mem_range.mp hi
      simp only [ceiling]; split <;> omega
    simpa using sum_le_sum point
  let d := l-M
  let b := M-d
  have hd : 0<d := by dsimp [d]; omega
  have hb : 0<b := by dsimp [b,d]; omega
  have hM : M=d+b := by dsimp [d,b]; omega
  have hL : l=(d+b)+d := by dsimp [d,b]; omega
  have l1 (i : ℕ) (hi : i ∈ range d) : ceiling l M a i=a+i := by
    rw [ceiling,if_pos (by have := mem_range.mp hi; omega)]
  have l2 (i : ℕ) (hi : i ∈ range b) : ceiling l M a (d+i)=a+M-1 := by
    rw [ceiling,if_neg (by omega)]
    have := mem_range.mp hi; omega
  have l3 (i : ℕ) (_ : i ∈ range d) : ceiling l M a (d+b+i)=a+(d+b)+i := by
    rw [ceiling,if_neg (by omega)]; omega
  have split : (∑ i ∈ range l,ceiling l M a i)=
      ((∑ i ∈ range d,(a+i))+(∑ _i ∈ range b,(a+M-1)))+
        (∑ i ∈ range d,(a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hL]
    rw [sum_range_add,sum_range_add,sum_congr rfl l1,sum_congr rfl l2,sum_congr rfl l3]
  rw [split]
  simp only [bill_shift,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have gauss := sum_range_id_mul_two d
  have save : (0:ℤ) ≤ (d:ℤ)*((b:ℤ)-1) := mul_nonneg (by omega) (by omega)
  rw [hM,hL]
  zify at gauss ⊢
  push_cast at *
  rw [show ((d-1:ℕ):ℤ)=d-1 by omega] at gauss
  rw [show ((a+(d+b)-1:ℕ):ℤ)=(a:ℤ)+(d+b)-1 by omega]
  nlinarith only [gauss,save]

theorem bill_empty (l K d : ℕ) (marks : l≤K) (peel : 2*d≤K-1) :
    (∑ i ∈ range l,(d+i)) ≤ l*(K-1) := by
  rcases Nat.eq_zero_or_pos l with rfl | pos
  · simp
  have gauss := sum_range_id_mul_two l
  have h1 := Nat.mul_le_mul_left l peel
  have h2 := Nat.mul_le_mul_left l (show l-1≤K-1 by omega)
  rw [bill_shift]
  nlinarith only [gauss,h1,h2]

theorem bill_for_marks {l K : ℕ} (marks : l ≤ K) (root : Fin l ↪ V)
    (structureBound : (∃ d, 2*d ≤ K-1 ∧ ∀ W : Finset V, W.Nonempty →
      ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ d) ∨
      ∃ (A : Finset V) (a : ℕ), a+A.card=K ∧ a<A.card ∧
        (∀ W : Finset V, ¬W ⊆ A → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(K-1) := by
  have sum_bound {f : Fin l → ℕ} (σ : Equiv.Perm (Fin l)) (F : ℕ → ℕ)
      (bound : ∀ i, f i ≤ F (σ i).val) : (∑ i, f i) ≤ ∑ j ∈ range l, F j := by
    calc
      _ ≤ ∑ i, F (σ i).val := sum_le_sum (fun i _ => bound i)
      _ = ∑ i : Fin l, F i.val := Equiv.sum_comp σ (fun i : Fin l => F i.val)
      _ = _ := Fin.sum_univ_eq_sum_range _ _
  rcases structureBound with ⟨d,hd,peel⟩ | ⟨A,a,eq,ha,peel,ext⟩
  · obtain ⟨σ,tip,arm,paths,apart,pay⟩ := degeneracy_linkage root d peel
    exact ⟨tip,arm,paths,apart,(sum_bound σ (fun j => d+j) pay).trans (bill_empty l K d marks hd)⟩
  · obtain ⟨σ,tip,arm,paths,apart,pay⟩ := core_linkage root A a peel ext
    subst K
    exact ⟨tip,arm,paths,apart,(sum_bound σ (ceiling l A.card a) pay).trans (bill_core l A.card a marks ha)⟩

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.Fan

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeIn (W : Finset V) (v : V) := (W.filter (G.Adj v)).card

def FixedEnds (W : Finset V) (x z : V) : Prop :=
  let U := (W.erase x).erase z
  ∃ p : G.Walk x z, p.IsPath ∧ (∀ v ∈ p.support, v ∈ W) ∧
    (∑ u ∈ U, degreeIn G W u) ≤ U.card*p.length

theorem degree_erase {W : Finset V} {x : V} (hx : x ∈ W) (u : V) :
    degreeIn G W u = degreeIn G (W.erase x) u + (if G.Adj x u then 1 else 0) := by
  classical
  unfold degreeIn
  have e : (W.erase x).filter (G.Adj u) = (W.filter (G.Adj u)).erase x := by
    ext v; simp [and_assoc,and_left_comm]
  rw [e]
  by_cases adj : G.Adj x u
  · have mem : x ∈ W.filter (G.Adj u) := mem_filter.mpr ⟨hx,adj.symm⟩
    rw [if_pos adj,card_erase_of_mem mem]
    have pos := card_pos.mpr (show (W.filter (G.Adj u)).Nonempty from ⟨x,mem⟩)
    omega
  · have out : x ∉ W.filter (G.Adj u) := fun mem => adj (mem_filter.mp mem).2.symm
    rw [if_neg adj,erase_eq_of_notMem out,Nat.add_zero]

theorem pivot {W : Finset V} {x z : V} (hx : x ∈ W) (hz : z ∈ W) (xz : x ≠ z)
    (many : 4 ≤ W.card) (positive : ∀ u ∈ W, 1 ≤ degreeIn G W u)
    (neighbor : ∃ u ∈ (W.erase x).erase z, G.Adj x u)
    (smaller : ∀ u ∈ (W.erase x).erase z, G.Adj x u → FixedEnds G (W.erase x) u z) :
    FixedEnds G W x z := by
  classical
  let U := (W.erase x).erase z
  let A := U.filter (G.Adj x)
  have nonempty : A.Nonempty := by
    obtain ⟨u,hu,h⟩ := neighbor
    exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
  obtain ⟨v,hv,minimal⟩ := A.exists_min_image (degreeIn G W) nonempty
  obtain ⟨vU,adj⟩ := mem_filter.mp hv
  have vW : v ∈ W := mem_of_mem_erase (mem_of_mem_erase vU)
  have zW : z ∈ W.erase x := mem_erase.mpr ⟨xz.symm,hz⟩
  have size : U.card+2=W.card := by
    dsimp [U]
    rw [card_erase_of_mem zW,card_erase_of_mem hx]
    omega
  have vdeg : degreeIn G W v ≤ W.card-1 := by
    have sub : W.filter (G.Adj v) ⊆ W.erase v := by
      intro u hu
      obtain ⟨inW,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨e.ne.symm,inW⟩
    simpa [degreeIn,card_erase_of_mem vW] using card_le_card sub
  have step (u) (hu : u ∈ U) :
      degreeIn G W v ≤ degreeIn G W u + (if u ∈ A then 0 else U.card) := by
    by_cases mem : u ∈ A
    · simpa [mem] using minimal u mem
    · have huW := mem_of_mem_erase (mem_of_mem_erase hu)
      have p := positive u huW
      rw [if_neg mem]
      omega
  have all := sum_le_sum step
  have sub : A ⊆ U := filter_subset .. 
  have leftover : (∑ u ∈ U, if u ∈ A then 0 else U.card) = (U.card-A.card)*U.card := by
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff,card_sdiff_of_subset sub]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,leftover] at all
  obtain ⟨p,hp,memP,smallerBill⟩ := smaller v vU adj
  have eU : ((W.erase x).erase v).erase z = U.erase v := by ext u; simp [U,and_left_comm]
  change (∑ u ∈ ((W.erase x).erase v).erase z,degreeIn G (W.erase x) u) ≤
    (((W.erase x).erase v).erase z).card*p.length at smallerBill
  rw [eU,card_erase_of_mem vU] at smallerBill
  have drop : (∑ u ∈ U.erase v, (if G.Adj x u then 1 else 0 : ℕ)) = A.card-1 := by
    rw [sum_boole]
    have sets : (U.erase v).filter (G.Adj x) = A.erase v := by
      ext u; simp [A,and_assoc,and_left_comm]
    rw [sets,card_erase_of_mem hv]
    rfl
  
  have sumD : (∑ u ∈ U.erase v,degreeIn G (W.erase x) u) + (A.card-1) + degreeIn G W v =
      (∑ u ∈ U,degreeIn G W u) := by
    have h := sum_erase_add (s := U) (a := v) (degreeIn G W) vU
    conv at h => lhs; arg 1; arg 2; ext u; rw [degree_erase G hx]
    rwa [sum_add_distrib,drop] at h
  refine ⟨p.cons adj,(Walk.cons_isPath_iff ..).mpr ⟨hp,fun h => (mem_erase.mp (memP x h)).1 rfl⟩,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx
    · exact mem_of_mem_erase (memP u hu)
  · change (∑ u ∈ U,degreeIn G W u) ≤ U.card*(p.length+1)
    have AU := card_le_card sub
    have aPos := card_pos.mpr nonempty
    have uPos : 1 < U.card := by omega
    have dropA := Nat.sub_add_cancel AU
    have am := Nat.sub_add_cancel (show 1 ≤ A.card by omega)
    have um := Nat.sub_add_cancel (show 1 ≤ U.card by omega)
    by_contra! bad
    have h1 := Nat.mul_le_mul_left U.card smallerBill
    have h2 := Nat.mul_lt_mul_of_pos_left bad (show 0 < U.card-1 by omega)
    zify at all sumD smallerBill bad h1 h2 ⊢
    push_cast at *
    rw [show ((U.card-1:ℕ):ℤ) = (U.card:ℤ)-1 by omega] at h1 h2
    rw [show ((U.card-A.card:ℕ):ℤ) = (U.card:ℤ)-A.card by omega] at all
    rw [show ((A.card-1:ℕ):ℤ)=(A.card:ℤ)-1 by omega] at sumD
    nlinarith only [all,h1,h2,congrArg (fun q : ℤ => U.card*q) sumD]

end OMA.Fan
end
