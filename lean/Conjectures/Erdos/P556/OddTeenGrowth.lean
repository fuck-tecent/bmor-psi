import Conjectures.Erdos.P556.NineBlocks
import Conjectures.Erdos.P556.OddLong
import Conjectures.Erdos.P556.OddLower
import Conjectures.Erdos.P556.OddSmallRange
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OddEarlyPrice
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
open OddSmall.Low (Bip Stuck Outside)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splice (s : Stuck G S x y P) (q : Outside G S P Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : G.Adj (Q.get i) (P.get a)) (v : G.Adj (Q.get j) (P.get b)) : False := by
  obtain ⟨np,ins,ch,start,stop⟩ := s.path
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := fun z m n =>
    (mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nd : D.Nodup := np.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by simp [D,List.head?_drop]
  have join : (A ++ M).IsChain G.Adj :=
    List.isChain_append.mpr ⟨ch.take _,(q.chain.take _).drop _,
      by simpa [la,fm] using u.symm⟩
  apply s.block
  refine ⟨(A ++ M) ++ D,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact ins _ (ma m)
      · exact (mem_sdiff.mp (q.sub z (mm m))).1
    · exact ins _ (md t)
  · exact List.isChain_append.mpr ⟨join,ch.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩
  · simp [List.head?_append,A,List.head?_take,start]
  · simp [List.getLast?_append,D,List.getLast?_drop,stop,show ¬P.length ≤ b.val by omega]
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem parity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val % 2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i % 2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega

private def disp {p r : ℕ} (i : Fin r) (j : Fin p) : ℕ := j.val + (r-1-i.val)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shifted (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {z : V} (hd : Q.head? = some z) :
    2*(Q.map (d G P.toFinset)).sum +
      (if s x = s z then Q.length % 2 else (Q.length+1) % 2) ≤ P.length + Q.length := by
  let t := if s x = s z then Q.length % 2 else (Q.length+1) % 2
  let J := fun i : Fin Q.length =>
    univ.filter fun j : Fin P.length => G.Adj (Q.get i) (P.get j)
  let C := univ.sigma J
  have cnt (i : Fin Q.length) : #(J i) = d G P.toFinset (Q.get i) := by
    apply card_bij (fun j _ => P.get j)
    · intro j h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem j),(mem_filter.mp h).2⟩
    · intro j _ k _ e
      exact List.nodup_iff_injective_get.mp p.path.1 e
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_filter.mp hw).1)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩
  have size : #C = (Q.map (d G P.toFinset)).sum := by
    rw [show C = univ.sigma J from rfl,card_sigma,←List.sum_toFinset _ q.nd]
    apply sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · exact fun _ _ _ _ h => List.nodup_iff_injective_get.mp q.nd h
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
      exact ⟨i,mem_univ _,rfl⟩
    · exact fun i _ => cnt i
  have even {i : Fin Q.length} {j : Fin P.length} (a : j ∈ J i) : disp i j % 2 = t := by
    obtain ⟨_,sub,ch,h,_⟩ := p.path
    have u := parity b sub ch h j
    have v := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain hd i
    have e := b _ (mem_sdiff.mp (q.sub _ (Q.get_mem i))).1 _
      (sub _ (P.get_mem j)) (mem_filter.mp a).2
    unfold t disp
    revert u v e
    cases s (Q.get i) <;> cases s (P.get j) <;> cases s x <;> cases s z <;> simp <;> omega
  let r := (P.length + Q.length - t) / 2
  have lim : #C ≤ r := by
    rw [←card_range r]
    apply card_le_card_of_injOn (fun z => disp z.1 z.2 / 2)
    · rintro ⟨i,j⟩ m
      have h := even (i:=i) (j:=j) (mem_sigma.mp m).2
      apply mem_range.mpr
      change disp i j / 2 < r
      unfold r disp at *
      omega
    rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
    have a : j ∈ J i := (mem_sigma.mp m).2
    have d : l ∈ J k := (mem_sigma.mp n).2
    have f := even a
    have g := even d
    change disp i j / 2 = disp k l / 2 at eq
    unfold disp at *
    rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
    · exact False.elim (splice p q lt (by omega) (mem_filter.mp a).2 (mem_filter.mp d).2)
    · have h : j = l := Fin.ext (by omega)
      have i' : i = k := Fin.ext same
      subst i j
      rfl
    · exact False.elim (splice p q gt (by omega) (mem_filter.mp d).2 (mem_filter.mp a).2)
  have nz : 0 < Q.length := by cases Q <;> simp_all
  rw [size] at lim
  unfold r t at *
  split_ifs at * <;> omega

private def bonus (a : V → ℕ) (s : V → Bool) (x : V) (L : ℕ) (z : V) : ℕ :=
  if 0 < a z ∧ s z = s x then L % 2 else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem extra (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {u v : V} (h : Q.head? = some u) (l : Q.getLast? = some v) :
    let a := d G P.toFinset
    2*(Q.map a).sum + 1 + bonus a s x P.length u + bonus a s x P.length v ≤
      P.length + P.length % 2 + Q.length := by
  have base := p.budget b q
  dsimp only [bonus]
  by_cases even : P.length % 2 = 0
  · simp only [even,ite_self] at *
    omega
  have nz : 0 < Q.length := by cases Q <;> simp_all
  have ends : s v = s u ↔ (Q.length-1) % 2 = 0 := by
    have d := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain h
      ⟨Q.length-1,by omega⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at l
    simpa only [List.get_eq_getElem,l] using d
  have e := shifted p b q h
  by_cases same : s x = s u
  · rw [if_pos same] at e
    by_cases a : s v = s x
    · have := ends.mp (a.trans same)
      split_ifs <;> omega
    simp only [a,and_false,ite_false]
    split_ifs <;> omega
  rw [if_neg same] at e
  simp only [Ne.symm same,and_false,ite_false]
  by_cases a : s v = s x
  · have := mt ends.mpr (fun t => same (a.symm.trans t))
    split_ifs <;> omega
  simp only [a,and_false,ite_false]
  omega

section Price
open PPDC.Dual

private def rate (a z : V → ℕ) : Price V where
  b x := (↑(a x - 1 : ℕ) : ℤ) + z x
  e x y := (a x : ℤ) + a y - 1
  symm _ _ := by omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem trim (a z : V → ℕ) (hx : a x = 0) (zx : z x = 0) (Q : List V) :
    value (rate a z) (x :: Q) ≤ value (rate a z) Q := by
  cases Q with
  | nil => simp [value,rate,hx,zx,term,links]
  | cons y Q =>
    unfold value
    rw [links,List.getLast?_cons_cons]
    simp only [term,List.head?_cons,Option.elim_some,rate,hx,zx]
    omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem turn (a z : V → ℕ) (Q : List V) :
    value (rate a z) Q.reverse = value (rate a z) Q := by
  unfold value
  rw [List.head?_reverse,List.getLast?_reverse,links_reverse]
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem linksCost (a z : V → ℕ) (Q : List V) :
    links (rate a z).e Q + (↑(Q.length-1 : ℕ) : ℤ) = links (pricing a).e Q := by
  induction Q with
  | nil => simp [links]
  | cons x Q ih =>
    cases Q with
    | nil => simp [links,term]
    | cons y Q =>
      rw [links,links.eq_2 (pricing a).e x (y :: Q)]
      simp only [List.length_cons,List.head?_cons,term,Option.elim_some] at *
      simp only [rate,pricing] at *
      omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem endpointCost (a z : V → ℕ) (Q : List V) (h : Q.head? = some x)
    (l : Q.getLast? = some y) (hx : 0 < a x) (hy : 0 < a y) :
    value (rate a z) Q + Q.length + 1 = 2 * ((Q.map a).sum : ℤ) + z x + z y := by
  have pos : 0 < Q.length := by cases Q <;> simp_all
  rw [←value_pricing]
  unfold value
  rw [h,l]
  have e := linksCost a z Q
  simp only [term,Option.elim_some]
  simp only [rate,pricing] at *
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem priced (a z : V → ℕ) (L : ℕ) (minL : 2 ≤ L)
    (zeroBonus : ∀ x, a x = 0 → z x = 0)
    (bound : ∀ Q, List.Nodup Q → List.IsChain G.Adj Q →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum+1 + z u + z v ≤ L+L % 2+Q.length) :
    capped (rate a z) G (L + (L % 2 : ℕ) - 2) := by
  intro Q
  induction nn : Q.length using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    intro nd ch
    have peel {R : List V} (num : R.length = n) (nr : R.Nodup) (cr : R.IsChain G.Adj)
        {u : V} (start : R.head? = some u) (zero : a u = 0) :
        value (rate a z) R ≤ L + (L % 2 : ℕ) - 2 := by
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp start
      exact (trim a z zero (zeroBonus u zero) R).trans (ih R.length (by simp at num; omega) R rfl
        (List.nodup_cons.mp nr).2 (List.isChain_cons.mp cr).2)
    by_cases ne : Q = []
    · simp [ne,value,links,term]; omega
    let u := Q.head ne
    let v := Q.getLast ne
    have f : Q.head? = some u := List.head?_eq_some_head ne
    have l : Q.getLast? = some v := List.getLast?_eq_some_getLast ne
    by_cases left : a u = 0
    · exact peel nn nd ch f left
    by_cases right : a v = 0
    · rw [←turn]
      exact peel (R:=Q.reverse) (by simpa using nn) (by simpa) (by simpa [List.isChain_reverse,adj_comm] using ch)
        (by simpa using l) right
    have c := endpointCost a z Q f l (by omega) (by omega)
    have d := bound Q nd ch u v f l
    omega

omit [DecidableEq V] in

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem score_eq [Fintype V] (a z : V → ℕ)
    (good : ∀ x y, G.Adj x y → 2 ≤ a x + a y) :
    score (rate a z) G =
      2 * ((∑ x, (a x - 1) * (G.degree x + 1) : ℕ) : ℤ) +
      ((∑ x, ∑ y, if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) +
      2 * ((∑ x, z x : ℕ) : ℤ) := by
  let w := fun x => a x - 1
  have step (x y : V) :
      (if G.Adj x y then (rate a z).e x y else 0) =
      (if G.Adj x y then (pricing w).e x y else 0) +
        ((if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
    by_cases h : G.Adj x y
    · have := good x y h
      simp only [h,true_and,ite_true,pricing,w,rate]
      split <;> omega
    simp [h]
  have eq := score_pricing G w
  unfold score at eq ⊢
  simp only [step,sum_add_distrib,←Nat.cast_sum]
  have v : (∑ x, 2 * (rate a z).b x) =
      (∑ x, 2 * (pricing w).b x) + 2 * ((∑ x, z x : ℕ) : ℤ) := by
    simp only [rate,pricing,w,mul_add,sum_add_distrib,←mul_sum,←Nat.cast_sum]
  rw [v]
  unfold w at *
  omega

end Price

section Charge
open PPDC.Dual

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem priceBound {U : Finset V} (a z : V → ℕ) {L : ℕ} (lo : 2 ≤ L)
    (zero : ∀ u, a u = 0 → z u = 0)
    (bound : ∀ Q : List V, (∀ z ∈ Q, z ∈ U) → Q.Nodup → Q.IsChain G.Adj →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum + 1 + z u + z v ≤ L + L % 2 + Q.length) :
    (∑ x ∈ U, (a x-1)*(d G U x+1)) + edges G (U.filter fun x => 0 < a x) +
      (∑ u ∈ U, z u) ≤
      ((L-1)/2) * #U := by
  let H := (retained G a).induce (U : Set V)
  let w := fun x : ↥U => a x.val
  have good : ∀ x y, H.Adj x y → 2 ≤ w x + w y := fun _ _ h => h.2
  let r := fun u : ↥U => z u.val
  have cap := priced (G:=H) w r L lo (fun u => zero u.val) (by
    intro Q nd ch u v hd tl
    have h := bound (Q.map Subtype.val)
      (by intro z hz; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; exact u.property)
      (nd.map Subtype.val_injective)
      ((List.isChain_map _).mpr (ch.imp (fun {_ _} e => e.1)))
      u.val v.val (by rw [List.head?_map,hd]; rfl) (by rw [List.getLast?_map,tl]; rfl)
    simpa [w,r,Function.comp_def] using h)
  have charge := dual_bound (rate w r) H _ cap
  rw [score_eq w r good,Fintype.card_coe] at charge
  let W := U.filter fun z => 0 < a z
  have row (x : ↥U) :
      (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
      if 0 < a x.val then d G W x.val else 0 := by
    have aux : (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
        ∑ y ∈ U, if (G.Adj x.val y ∧ 0 < a x.val ∧ 0 < a y) then 1 else 0 := by
      rw [←sum_coe_sort U]
      refine sum_congr rfl (fun y _ => ?_)
      apply if_congr _ rfl rfl
      change ((G.Adj x.val y.val ∧ 2 ≤ a x.val + a y.val) ∧ 0 < a x.val ∧ 0 < a y.val) ↔ _
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by omega⟩,t.2⟩⟩
    rw [aux]
    by_cases h : 0 < a x.val
    · simp only [h,true_and,ite_true]
      unfold W d N
      rw [filter_filter,card_filter]
      simp only [and_comm]
    simp [h]
  have row2 (x : ↥U) :
      (w x-1)*(H.degree x+1) = (a x.val-1)*(d G U x.val+1) := by
    by_cases large : 2 ≤ a x.val
    · have e : d (retained G a) U x.val = d G U x.val := by
        unfold d
        congr 1
        ext y
        simp only [N,mem_filter]
        exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,by omega⟩⟩
      unfold w H
      rw [EvenCore.degree_in,e]
    simp [w,show a x.val - 1 = 0 by omega]
  erw [sum_congr (s₁:=univ) rfl (fun x _ => row x)] at charge
  simp only [row2] at charge
  rw [sum_coe_sort U (fun x => (a x-1)*(d G U x+1)),
    sum_coe_sort U (fun x => if 0 < a x then d G W x else 0),←sum_filter,hand] at charge
  have rs : ∑ u, r u = ∑ u ∈ U, z u := sum_coe_sort U z
  rw [rs] at charge
  have ar : (L : ℤ) + ↑(L % 2) - 2 = 2 * (↑((L-1)/2 : ℕ) : ℤ) := by omega
  rw [ar,mul_assoc,←Nat.cast_mul] at charge
  omega

end Charge

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem price (p : Stuck G S x y P) (b : Bip G S s) (lo : 4 ≤ P.length) :
    let U := S \ P.toFinset
    let a := d G P.toFinset
    let W := U.filter fun z => 0 < a z
    (∑ z ∈ U, (a z-1)*(d G U z+1)) + edges G W +
      P.length % 2 * #(W.filter fun z => s z = s x) ≤ ((P.length-1)/2) * #U := by
  let U := S \ P.toFinset
  let a := d G P.toFinset
  let z := bonus a s x P.length
  have pay := priceBound (G:=G) (U:=U) a z (L:=P.length) (by omega)
    (fun u h => by simp [z,bonus,h])
    (fun Q sub nd ch _ _ h l => extra p b ⟨sub,nd,ch⟩ h l)
  have credits : ∑ u ∈ U, z u = P.length % 2 * #((U.filter fun u => 0 < a u).filter fun u =>
      s u = s x) := by
    unfold z bonus
    rw [filter_filter,← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [credits] at pay
  exact pay

end Erdos556.OddEarly
end

-- OddPan
section
namespace Erdos556.OddPan
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower OddMid
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem crossed (e : Least G S D r p v) (hp : 31 ≤ p) (hr : r ≤ 16)
    {i : ℕ} (a : 6 ≤ i) (b : i ≤ 7) (left : G.Adj (v i) (v (p+i-12)))
    (right : G.Adj (v (i+2)) (v (p+(i+2)-12))) : False := by
  let f := fun t : ℕ => if t ≤ i then t
    else if t ≤ p+i-13 then p+2*i-11-t else t+2
  apply e.least (p-2) (by omega) (by omega) (v ∘ f)
  refine ⟨by simpa [f] using e.start,?_,?_,?_,?_⟩
  · have eq : f (p-2+1) = p+1 := by unfold f; split_ifs <;> omega
    simpa only [Function.comp_apply,eq] using e.stop
  · intro t lo hi
    exact e.internal _ (by unfold f;split_ifs <;> omega)
      (by unfold f;split_ifs <;> omega)
  · intro x y a1 a2 eq
    have b1 (u : ℕ) (hu : u ≤ p-2+1) : f u ≤ p+1 := by unfold f;split_ifs <;> omega
    have := e.inj _ _ (b1 x a1) (b1 y a2) eq
    unfold f at this
    split_ifs at this <;> omega
  intro t ht
  change G.Adj (v (f t)) (v (f (t+1)))
  by_cases l : t = i
  · rw [show f t = i by unfold f;split_ifs <;>omega,
        show f (t+1) = p+i-12 by unfold f;split_ifs <;>omega]
    exact left
  by_cases z : t = p+i-13
  · rw [show f t = i+2 by unfold f;split_ifs <;>omega,
        show f (t+1) = p+(i+2)-12 by unfold f;split_ifs <;>omega]
    exact right
  have h : f (t+1) = f t + 1 ∨ f t = f (t+1)+1 := by unfold f;split_ifs <;> omega
  rcases h with h|h
  · rw [h]; exact e.edge _ (by unfold f;split_ifs <;> omega)
  rw [h]; exact (e.edge _ (by unfold f at h ⊢;split_ifs at * <;> omega)).symm

def toll (b i : ℕ) := 2 + (if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1)
  + (i-19) + (b-1-i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem position (e : Least G S D r p v) (hp : 31 ≤ p)
    {b : ℕ} (b14 : b = 14 ∨ b = 16) (hr : r ≤ b) (len : b+17 ≤ p)
    {i : ℕ} (lo : 6 ≤ i) (hi : i ≤ 25)
    {a c : ℕ} (ha : a = 6 ∨ a = 8) (hc : c = 7 ∨ c = 9)
    (ga : ¬ G.Adj (v a) (v (p+a-12))) (gc : ¬ G.Adj (v c) (v (p+c-12))) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i)
      + (if i = a then 1 else 0) + (if i = c then 1 else 0) ≤ toll b i := by
  have core : d G D (v i) ≤ if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1 := by
    split
    · rename_i h
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨xd,adj⟩ := mem_filter.mp hx
      have l := firstContact e (by omega) (by omega) xd adj
      have g := lastContact e (by omega) (by omega) xd adj
      have := e.inj 0 (p+1) (by omega) le_rfl (l.symm.trans g)
      omega
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => b.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => b) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => b.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have sz : #J ≤ 2+(i-19)+(b-1-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have z := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at z
    unfold J;omega
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have gain (u : i = a ∨ i = c) : #(N G ((Icc 1 p).image v) (v i)) < #J := by
    have key : p+i-12 ∈ J := by
      simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
      omega
    have notadj : ¬ G.Adj (v i) (v (p+i-12)) := by rcases u with rfl|rfl;exact ga;exact gc
    have strict : N G ((Icc 1 p).image v) (v i) ⊂ J.image v :=
      ⟨span,fun t => notadj (mem_filter.mp (t (mem_image_of_mem _ key))).2⟩
    exact (card_lt_card strict).trans_le card_image_le
  unfold toll d at *
  split_ifs at core ⊢ <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem total14 : ∑ i ∈ Icc 6 25, toll 14 i = 104 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem total16 : ∑ i ∈ Icc 6 25, toll 16 i = 126 := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem short14 (e : Least G S D r p v) (hk : 16 ≤ k) (hr : r ≤ 14 ∨ 20 ≤ k ∧ r ≤ 16)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 31 ≤ p := by omega
  let I := Finset.Icc 6 25
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 20 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have cx : #X+p+#D = #S := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  have miss (i : ℕ) (lo : 6 ≤ i) (up : i ≤ 7) :
      ∃ u, (u = i ∨ u = i+2) ∧ ¬ G.Adj (v u) (v (p+u-12)) := by
    by_cases a : G.Adj (v i) (v (p+i-12))
    · exact ⟨i+2,Or.inr rfl,crossed e hp (by omega) lo up a⟩
    exact ⟨i,Or.inl rfl,a⟩
  obtain ⟨a,ha,ga⟩ := miss 6 (by decide) (by decide)
  obtain ⟨z,hz,gz⟩ := miss 7 (by decide) (by decide)
  let b := if r ≤ 14 then 14 else 16
  have hb : b = 14 ∨ b = 16 := by unfold b;split <;>omega
  have top : (∑ x ∈ T, d G S x) + 2 ≤ (∑ i ∈ I, toll b i) + ∑ x ∈ T, d G X x := by
    have point (i : ℕ) (hi : i ∈ I) :
        d G S (v i) + (if i=a then 1 else 0) + (if i=z then 1 else 0) ≤
          toll b i + d G X (v i) := by
      have v1 := position e hp hb (by unfold b;split <;>omega) (by unfold b;split <;>omega)
        (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 ha hz ga gz
      change d G D (v i) + d G Q (v i) + _ + _ ≤ toll b i at v1
      rw [split_d G sd,split_d G qs]
      unfold X;omega
    have s := sum_le_sum point
    simp only [sum_add_distrib,sum_ite_eq',show a ∈ I by rw [mem_Icc];omega,
      show z ∈ I by rw [mem_Icc];omega,if_true] at s
    unfold T
    rw [sum_image tiv,sum_image tiv]
    omega
  let R := T.filter fun x => k < d G S x
  have sizeR : 19 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have low := Nat.mul_le_mul_right (k+1) sizeR
  have fee : (∑ i ∈ I, toll b i) = 104 ∧ r ≤ 14 ∨
      (∑ i ∈ I, toll b i) = 126 ∧ 20 ≤ k ∧ r ≤ 16 := by
    unfold b
    split
    · exact Or.inl ⟨total14,by omega⟩
    exact Or.inr ⟨total16,by omega⟩
  by_cases big : 4*k+2 < #S
  · have rn : 20 ≤ #R := by
      have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans (full big).le
      have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
      simp only [not_le] at split
      unfold R;omega
    have := Nat.mul_le_mul_right (k+1) rn
    omega
  omega

end Erdos556.OddPan
end

-- NineAnchored
section
namespace Erdos556.Nine.Blocks

open Core Detour OddLinkage OddLong Finset

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {S T Y : Group} {x y : Vertex 33}

private def tie (G : SimpleGraph (Vertex 33)) (Y : Group) : SimpleGraph (Vertex 33) where
  Adj i j := G.Adj i j ∨ (i ∈ Y ∧ j ∈ Y ∧ i ≠ j)
  symm := ⟨fun _ _ h => h.imp (fun t => t.symm) (fun t => ⟨t.2.1,t.1,t.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun t => t.ne rfl) (fun t => t.2.2 rfl)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem tied (h : Anchored c g Y S) :
    OddBlock.NoCut (tie (c.colourGraph g) Y) S := by
  intro z hz A D a d sep un
  by_cases u : Disjoint A Y
  · obtain ⟨i,m,j,n,e⟩ := h _ hz _ _ a u sep un
    exact ⟨i,m,j,n,.inl e⟩
  by_cases v : Disjoint D Y
  · obtain ⟨j,n,i,m,e⟩ := h _ hz _ _ d v sep.symm ((union_comm D A).trans un)
    exact ⟨i,m,j,n,.inl e.symm⟩
  obtain ⟨i,m,o⟩ := not_disjoint_iff.mp u
  obtain ⟨j,n,p⟩ := not_disjoint_iff.mp v
  exact ⟨i,m,j,n,.inr ⟨o,p,fun t => disjoint_left.mp sep m (t.symm ▸ n)⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem original {G : SimpleGraph (Vertex 33)} {W : List (Vertex 33)}
    (ne : W ≠ []) (avoid : ∀ z ∈ W, z ∉ Y)
    (chain : (x::(W++[y])).IsChain (tie G Y).Adj) :
    (x::(W++[y])).IsChain G.Adj := by
  induction W generalizing x with
  | nil => contradiction
  | cons z W ih =>
    obtain ⟨a,t⟩ := List.isChain_cons_cons.mp chain
    have out := avoid z (by simp)
    refine List.isChain_cons_cons.mpr ⟨a.resolve_right (fun k => out k.2.1),?_⟩
    by_cases empty : W = []
    · subst W
      have k : (tie G Y).Adj z y := (List.isChain_cons_cons.mp t).1
      exact List.IsChain.cons_cons (k.resolve_right (fun e => out e.1)) (by simp)
    exact ih empty (fun u m => avoid u (List.mem_cons_of_mem _ m)) t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem parity {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (hd : W.head? = some x) (tl : W.getLast? = some y)
    (mx : B x = true) (my : B y = true) (ne : x ≠ y)
    (nd : W.Nodup) (chain : W.IsChain (c.colourGraph g).Adj)
    (only : ∀ z ∈ W, B z = true → z = x ∨ z = y) :
    L x = L y ↔ (W.length-1) % 2 = 0 := by
  have non : W ≠ [] := by intro e; simp [e] at hd
  have len := List.length_pos_iff.mpr non
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem len,Option.some.injEq] at hd
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  let n := W.length-1
  let v := fun i : Nat => if h : i < W.length then W[i] else x
  have at' (i : Nat) (hi : i < W.length) : v i = W[i] := dif_pos hi
  have first : v 0 = x := (at' 0 len).trans hd
  have last : v n = y := (at' n (by unfold n; omega)).trans tl
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => ne
    (first.symm.trans ((congrArg v e.symm).trans last)))
  have inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j := by
    intro i j hi hj e
    rw [at' i (by unfold n at hi; omega),at' j (by unfold n at hj; omega)] at e
    exact (List.getElem_inj nd).mp e
  by_contra bad
  apply no
  refine ⟨n,v,pos,by rw [first,mx],by rw [last,my],?_,?_,inj,?_⟩
  · rw [first,last]
    unfold n
    by_cases h : L x = L y <;> simp [h] at bad ⊢ <;> omega
  · intro i lo hi
    refine ⟨Bool.eq_false_iff.mpr ?_,rfl⟩
    intro m
    have mem : v i ∈ W := by rw [at' i (by unfold n at hi; omega)]; exact List.getElem_mem _
    rcases only _ mem m with l|r
    · have := inj i 0 hi.le (by omega) (l.trans first.symm)
      omega
    · have := inj i n hi.le le_rfl (r.trans last.symm)
      omega
  · intro i hi
    have k : i+1 < W.length := by unfold n at hi; omega
    rw [at' _ (by omega),at' _ k]
    exact (List.isChain_iff_getElem.mp chain i k).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem properEar {f : Vertex 33 → Nat} {W : List (Vertex 33)}
    (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (yt : (verts B).toFinset ⊆ T)
    (good : Good (cutGraph (c.colourGraph g) f) T (verts B).toFinset)
    (col : ∀ i ∈ (verts B).toFinset, f i % 2 = if L i then 1 else 0)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y)
    (ear : OddLinkage.Ear (c.colourGraph g) T S x y W) :
    (f x+W.length+1) % 2 = f y % 2 := by
  let G := c.colourGraph g
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e; have := ea.head; simp [e] at this
  have hb : b ≠ [] := by intro e; have := eb.head; simp [e] at this
  let u := a.getLast ha
  let v := b.getLast hb
  have al : a.getLast? = some u := List.getLast?_eq_getLast_of_ne_nil ha
  have bl : b.getLast? = some v := List.getLast?_eq_getLast_of_ne_nil hb
  have mu := ea.stop _ al
  have mv := eb.stop _ bl
  have uv : u ≠ v := fun e => List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
    (e.symm ▸ List.mem_of_mem_getLast? bl)
  have chain : (a.reverse ++ (W ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have h : ([x] ++ (W ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp h
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have aw : a.reverse.Disjoint W := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have wb : W.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have ab : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd wb)
    (List.disjoint_append_right.mpr ⟨aw,ab⟩)
  have only : ∀ z ∈ a.reverse ++ (W ++ b), B z = true → z = u ∨ z = v := by
    intro z m h
    have core : z ∈ (verts B).toFinset := List.mem_toFinset.mpr (mem_verts.mpr h)
    simp only [List.mem_append,List.mem_reverse] at m
    rcases m with p|p|p
    · exact .inl (Option.some.inj ((ea.interior _ p core).symm.trans al))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ p)).2 (yt core))
    · exact .inr (Option.some.inj ((eb.interior _ p core).symm.trans bl))
  have first : (a.reverse ++ (W ++ b)).head? = some u := by
    rw [List.head?_append,List.head?_reverse,al];rfl
  have last : (a.reverse ++ (W ++ b)).getLast? = some v := by
    rw [List.getLast?_append,List.getLast?_append,bl];rfl
  have k := parity no first last (mem_verts.mp (List.mem_toFinset.mp mu))
    (mem_verts.mp (List.mem_toFinset.mp mv)) uv nd chain only
  rw [List.length_append,List.length_append,List.length_reverse] at k
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col _ mu
  have cj := col _ mv
  have sa := List.length_pos_iff.mpr ha
  have sb := List.length_pos_iff.mpr hb
  revert k ci cj
  cases L u <;> cases L v <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bip (no : ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v)
    (size : 2 ≤ size B) (sub : (verts B).toFinset ⊆ S)
    (h : Anchored c g (verts B).toFinset S) : Bip c g (restrict S) := by
  classical
  let G := c.colourGraph g
  let Y := (verts B).toFinset
  let P := fun T => Y ⊆ T ∧ ∃ f : Vertex 33 → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i ∈ Y, f i % 2 = if L i then 1 else 0
  have py : P Y := by
    refine ⟨Subset.refl _,fun i => if L i then 1 else 0,fun u hu v hv uv =>
      ⟨[u],[v],root _ hu,root _ hv,by simp [uv.symm]⟩,?_⟩
    intro i _
    cases h : L i <;> simp [h]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    refine ⟨fun i => decide (f i % 2 = 1),?_⟩
    intro x y ne mx my ed bad
    have adj : G.Adj x y := ⟨ne,ed⟩
    have ear : OddLinkage.Ear G S S x y [] := ⟨by simp,by simp [adj],by simp⟩
    have eq := properEar no yt good col (of_decide_eq_true mx) (of_decide_eq_true my) ne ear
    simp only [List.length_nil] at eq
    have same : f x % 2 = 1 ↔ f y % 2 = 1 := by simpa using congrArg (· = true) bad
    omega
  have big : 2 ≤ Y.card := by
    unfold Y
    rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length]
    exact size
  obtain ⟨u,ut,v,vt,uv,W,np,k⟩ := OddLinkage.cross _ (tied h) t
    (big.trans (card_le_card yt)) e
  have out (r) (hr : r ∈ T) : r ∉ W :=
    fun m => (mem_sdiff.mp (k.outside _ m)).2 hr
  have chain : (u::(W ++ [v])).IsChain G.Adj :=
    original np (fun _ m z => out _ (yt z) m) k.chain
  have ear : OddLinkage.Ear G T S u v W := ⟨k.nd,chain,k.outside⟩
  have par := properEar no yt good col ut vt uv ear
  obtain ⟨f',eq,ch⟩ := paint G k.nd (out _ ut) (out _ vt) chain par
  have same : ∀ r ∈ T, f' r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ W.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (k.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear' : OddLinkage.Ear (cutGraph G f') T U u v W := ⟨k.nd,ch,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (k.outside _ hz)).2⟩⟩
  have gu := OddLinkage.extend _ (goodCopy G good same) tu yt ut vt uv ear' (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i ∈ Y, f' i % 2 = if L i then 1 else 0 := fun i m => by rw [same _ (yt m),col _ m]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,f',gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have aw : a ∈ W := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr aw)
  exact False.elim (out a (equal.symm ▸ au) aw)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mediumImpossible (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) : False := by
  obtain ⟨cap,no⟩ := Detour.medium s avoid lo hi
  exact contradiction s avoid lo cap (fun _ => bip no (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem residual (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B := by
  rcases s.range with e|⟨l,_⟩
  · exact .inl e
  exact .inr (Nat.lt_of_not_ge (fun h => mediumImpossible s avoid l h))

end Erdos556.Nine.Blocks
end

-- NineLargePrice
section
namespace Erdos556.Nine.Large.Price
namespace Budget

def dim (h b : Nat) := 33-b-2*h
def lim (h X Y : Nat) := if h=2 then 4 else if 4≤X ∧ 4≤Y then 3 else 2
def offset (h X : Nat) := min (5-h) (X-1)

def ceiling (w q : Nat) := if w ≤ 2*q then q*(w-q) else w*w/4

def iceCap (h b X Y : Nat) :=
  let p := offset h X
  let q := offset h Y
  let w := dim h b-p-q
  ceiling w (max (X-p) (Y-q)) - (X-p)*(Y-q)

def posCap (h X Y : Nat) := min (X*(Y-(5-h))) (Y*(X-(5-h)))

def raw (h b X Y : Nat) :=
  h*dim h b + 5*(X+Y+h*h+lim h X Y) - 5*(8*h+1)

def augmented (h b X Y : Nat) :=
  raw h b X Y + (5-h-1)*posCap h X Y

def demand (h b X Y : Nat) := 175-8*h-b*(b-1)/2-iceCap h b X Y
def base (b : Nat) := if b=1 then 12 else 5
def maxD (h b X Y : Nat) :=
  (augmented h b X Y - (5-h)*(4*dim h b - iceCap h b X Y))/5

def screen (h b X Y : Nat) :=
  let r := 5-h
  let k := demand h b X Y
  let Q := augmented h b X Y
  let R := raw h b X Y
  decide (r*k + (5-r*b)*base b > Q + (r*b-5)*maxD h b X Y ∨
    (b≤5 ∧ k + (5-b)*base b > R))

def check (h b X Y : Nat) :=
  if 5-h ≤ X ∧ 5-h ≤ Y ∧ X+Y ≤ dim h b then screen h b X Y else true

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem checked : ∀ h : Fin 2, ∀ b : Fin 6, ∀ X Y : Fin 17,
    check (h.val+2) (b.val+1) X.val Y.val = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sq (i j : Nat) : 4*(i*j) ≤ (i+j)*(i+j) := by
  rcases Nat.le_total i j with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w i]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w j]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ceiling_bound {i j q : Nat} (low : q ≤ max i j) :
    i*j ≤ ceiling (i+j) q := by
  unfold ceiling
  split
  · rcases le_max_iff.mp low with left|right
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le left
      have u := Nat.mul_le_mul_left r (show j ≤ q by omega)
      rw [show q+r+j-q=r+j by omega,Nat.add_mul,Nat.mul_add,Nat.mul_comm q r];omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le right
      have u := Nat.mul_le_mul_right r (show i ≤ q by omega)
      rw [show i+(q+r)-q=i+r by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm q i];omega
  have := sq i j;omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fringe {h b X Y u v Z : Nat} (length : X+u+Y+v=dim h b)
    (cap : Z ≤ u*v+u*(Y-offset h Y)+(X-offset h X)*v) :
    Z ≤ iceCap h b X Y := by
  let p := X-offset h X
  let q := Y-offset h Y
  have d : dim h b-offset h X-offset h Y=(u+p)+(v+q) := by
    unfold p q offset;omega
  have bound := ceiling_bound (i:=u+p) (j:=v+q)
    (show max p q ≤ max (u+p) (v+q) by omega)
  unfold iceCap
  dsimp only
  rw [d]
  change Z ≤ ceiling _ (max p q)-p*q
  change Z ≤ u*v+u*q+p*v at cap
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at bound
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem impossible {h b X Y d E W Z : Nat}
    (hlo : 2 ≤ h) (hhi : h ≤ 3) (blo : 1 ≤ b) (bhi : b ≤ 6)
    (xl : 5-h ≤ X) (yl : 5-h ≤ Y) (xu : X≤16) (yu : Y≤16)
    (size : X+Y ≤ dim h b) (dl : base b ≤ d)
    (hot : E ≤ posCap h X Y) (cold : Z ≤ iceCap h b X Y)
    (profit : 4*dim h b ≤ E+W+Z)
    (total : 175 ≤ 8*h + b*(b-1)/2 + E+W+Z + b*d)
    (paid : 5*d + (5-h)*W + E ≤ raw h b X Y) : False := by
  have test : check h b X Y=true := by
    have c := checked ⟨h-2,by omega⟩ ⟨b-1,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change check (h-2+2) (b-1+1) X Y = true at c
    rwa [Nat.sub_add_cancel hlo,Nat.sub_add_cancel blo] at c
  unfold check screen at test
  rw [if_pos ⟨xl,yl,size⟩] at test
  simp only [decide_eq_true_eq] at test
  let r := 5-h
  let K := demand h b X Y
  have need : K ≤ E+W+b*d := by unfold K demand;omega
  have aug : 5*d+r*(E+W) ≤ augmented h b X Y := by
    have t := Nat.mul_le_mul_left (r-1) hot
    unfold augmented
    rw [Nat.mul_add,show r*E=(r-1)*E+E by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤r by unfold r;omega)]]
    change 5*d+r*W+E ≤ _ at paid
    change _ ≤ raw h b X Y+(r-1)*posCap h X Y
    omega
  have high : d ≤ maxD h b X Y := by
    have e := Nat.mul_le_mul_left r (show 4*dim h b-iceCap h b X Y ≤ E+W by omega)
    change d ≤ (augmented h b X Y-r*(4*dim h b-iceCap h b X Y))/5
    omega
  rcases test with p|⟨small,p⟩
  · have l := Nat.mul_le_mul_left r need
    rw [Nat.mul_add,←Nat.mul_assoc r b d] at l
    have u := Nat.mul_le_mul_left (r*b-5) high
    have v := Nat.mul_le_mul_left (5-r*b) dl
    have eq : (r*b-5)*d + 5*d = (5-r*b)*d + r*b*d := by
      rw [← Nat.add_mul,← Nat.add_mul,show r*b-5+5=5-r*b+r*b by omega]
    change r*K + (5-r*b)*base b > augmented h b X Y+(r*b-5)*maxD h b X Y at p
    omega
  · have w := Nat.mul_le_mul_right W (show 1 ≤ 5-h by omega)
    rw [Nat.one_mul] at w
    have e := Nat.mul_le_mul_left (5-b) dl
    have eq : (5-b)*d+b*d=5*d := by rw [← Nat.add_mul,Nat.sub_add_cancel small]
    unfold K at need
    omega
end Budget
end Erdos556.Nine.Large.Price

namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u v z : Vertex 33} {b : Bool}

def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (hot c g B L x P b).filter fun y => c.color z y=g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem active_hot : active c g B L P b ⊆ hot c g B L x P b := by
  intro y hy
  obtain ⟨m,k⟩ := mem_filter.mp hy
  obtain ⟨e,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨e,Nat.lt_add_right _ p⟩,k⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seenMem (m : u ∈ seen c g B L x P z b) (lz : L z = !b) :
    u ∈ exterior B P ∧ L u=b ∧ c.color z u=g ∧ u≠z ∧ 0 < wt c g P x u := by
  obtain ⟨a,e⟩ := mem_filter.mp m
  obtain ⟨r,k⟩ := mem_filter.mp a
  obtain ⟨s,w⟩ := mem_filter.mp r
  refine ⟨s,k,e,?_,w⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem floor (b : Bool) : 5-P.length/2 ≤ #(hot c g B L x P b) := by
  have l := t.len
  have f := (t.seed.activeFloor b).trans (card_le_card (active_hot (x:=x)))
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bound (avoid : ¬ HasMonoCycle c 9) (b : Bool) : #(hot c g B L x P b) ≤ 16 := by
  let T := if b then L else R
  have sub : hot c g B L x P b ⊆ (verts T).toFinset := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    have e := (mem_sdiff.mp (mem_filter.mp m).1).1
    have s := mem_verts.mp (List.mem_toFinset.mp e)
    rw [← t.seed.core.union] at s
    exact List.mem_toFinset.mpr (mem_verts.mpr (by cases b <;> simp_all only
      [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]))
  have h := card_le_card sub
  rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length] at h
  obtain ⟨p,q,_⟩ := t.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  unfold T at h;split at h <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem supply
    (aboveLimit : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2))
    (i : Nat) (pos : 1 ≤ i) (hi : i ≤ P.length) (side : b=true ↔ i % 2=0) :
    ∃ y ∈ seen c g B L x P z b, i ∈ hits c g L P x y := by
  let j : Fin P.length := ⟨i-1,by omega⟩
  have k : L (P.get j)= !b := by
    have a := t.seed.atLabel j
    change _ ↔ (i-1) % 2=0 at a
    revert a side
    cases L (P.get j) <;> cases b <;> simp <;> omega
  let A := hot c g B L x P b
  let D := seen c g B L x P z b
  have le : D ⊆ A := filter_subset ..
  have e := card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : (active c g B L P b).filter (fun y => j ∈ labels c g P y) ⊆ A \ D := by
    intro y my
    obtain ⟨p,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨active_hot p,fun m => bad y m
      (by rw [← show j.val+1=i from Nat.sub_add_cancel pos];exact oldHit h)⟩
  have f := (t.seed.labelFloor _ k).trans (card_le_card sub)
  have l := t.len
  change #A < #D + (5-P.length/2) at aboveLimit
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pair (mu : u ∈ exterior B P) (mv : v ∈ exterior B P)
    (ne : u≠v) (e : c.color u v=g)
    {i j : Nat} (a : i ∈ hits c g L P x u) (b : j ∈ hits c g L P x v)
    (next : i+1=j) : False := by
  exact t.splice (Q:=[u,v]) (by simp [mu,mv]) (by simp [ne]) (by simp [Green,e])
    (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a b

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem distant (mz : z ∈ exterior B P) (lz : L z = !b)
    (mu : u ∈ seen c g B L x P z b) (mv : v ∈ seen c g B L x P z b)
    {i j : Nat} (a : i ∈ hits c g L P x u) (p : j ∈ hits c g L P x v)
    (next : i+2=j) : u=v := by
  obtain ⟨ou,_,zu,nu,_⟩ := seenMem mu lz
  obtain ⟨ov,_,zv,nv,_⟩ := seenMem mv lz
  by_contra ne
  exact t.splice (Q:=[u,z,v]) (by simp [ou,ov,mz]) (by simp [ne,nu,nv.symm])
    (by simp [Green,(c.symmetric u z).trans zu,zv])
    (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem overfull (mz : z ∈ exterior B P) (lz : L z = !b)
    (aboveLimit : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2)) :
    wt c g P x z=0 ∧ #(seen c g B L x P z b) ≤ 1 := by
  have l := t.len
  constructor
  · by_contra! nz
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(hits c g L P x z) by rw [hitCard];omega)
    obtain ⟨u,s,_⟩ := t.label mz m
    rw [lz] at s
    let j := if i < P.length then i+1 else i-1
    have step : i+1=j ∨ j+1=i := by unfold j;split <;> omega
    have side : b=true ↔ j % 2=0 := by revert s;cases b <;> simp <;> omega
    obtain ⟨y,my,p⟩ := t.supply aboveLimit j (by unfold j;split <;> omega) (by unfold j;split <;> omega) side
    obtain ⟨oy,_,zy,ne,_⟩ := seenMem my lz
    rcases step with e|e
    · exact t.pair mz oy ne.symm zy m p e
    exact t.pair oy mz ne ((c.symmetric _ _).trans zy) p m e
  let i := if b then 2 else 1
  have step : b=true ↔ i % 2=0 := by cases b <;> simp [i]
  have low : 1 ≤ i ∧ i ≤ 2 := by unfold i;split <;> omega
  obtain ⟨u,mu,ui⟩ := t.supply aboveLimit i low.1 (by omega) step
  obtain ⟨v,mv,vi⟩ := t.supply aboveLimit (i+2) (by omega) (by omega) (by cases b <;> simp [i])
  have uv := t.distant mz lz mu mv ui vi rfl
  subst v
  have eq (y) (my : y ∈ seen c g B L x P z b) : y=u := by
    obtain ⟨oy,sy,_,_,w⟩ := seenMem my lz
    obtain ⟨j,jm⟩ := card_pos.mp (show 0 < #(hits c g L P x y) by rwa [hitCard])
    obtain ⟨upper,p,_⟩ := t.label oy jm
    rw [sy] at p
    have div : j % 2=i % 2 := by revert p; cases b <;> simp [i]
    have cases : j+2=i ∨ j=i ∨ j=i+2 ∨ j=i+4 ∨ j=i+6 := by omega
    rcases cases with e|e|e|e|e
    · exact t.distant mz lz my mu jm ui e
    · exact t.distant mz lz my mu jm vi (by omega)
    · exact (t.distant mz lz mu my ui jm e.symm).symm
    · exact (t.distant mz lz mu my vi jm (by omega)).symm
    obtain ⟨r,mr,ri⟩ := t.supply aboveLimit (i+4) (by omega) (by omega) (by cases b <;> simp [i])
    exact (t.distant mz lz mr my ri jm (by omega)).symm.trans
      (t.distant mz lz mu mr vi ri (by omega)).symm
  exact card_le_one.mpr fun y my w mw => (eq _ my).trans (eq _ mw).symm

open Price

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem unavailable (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := #(hot c g B L x P b)
    let h := P.length/2
    let taps := ∑ w ∈ hot c g B L x P b, arc c g L z w
    taps ≤ X - Budget.offset h X ∧ (0 < wt c g P x z → taps ≤ X-(5-h)) := by
  intro X h taps
  have le : taps ≤ #(seen c g B L x P z b) := by
    unfold taps
    simp only [arc,sum_boole,Nat.cast_id]
    apply card_le_card
    intro w m
    obtain ⟨u,_,k⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,k⟩
  unfold Budget.offset
  by_cases aboveLimit : X < #(seen c g B L x P z b) + (5-h)
  · obtain ⟨zero,one⟩ := t.overfull mz lz aboveLimit
    have low : 1 ≤ X := by
      have f := t.floor b
      have l := t.len
      unfold X; omega
    omega
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem between (b : Bool) :
    let F := hot c g B L x P
    links c g L (F (!b)) (F b) ≤ #(F (!b)) * (#(F b) - (5-P.length/2)) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  obtain ⟨mz,p⟩ := mem_filter.mp a
  exact (t.unavailable mz l).2 p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fringe (b : Bool) :
    let X := hot c g B L x P b
    let Z := ice c g B L x P (!b)
    links c g L Z X ≤ #Z * (#X - Budget.offset (P.length/2) #X) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  exact (t.unavailable (mem_filter.mp a).1 l).1

omit t in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (b : Bool) :
    Disjoint (hot c g B L x P b) (ice c g B L x P b) ∧
    hot c g B L x P b ∪ ice c g B L x P b = shore (exterior B P) L b := by
  constructor
  · apply disjoint_left.mpr
    intro i m n
    exact (mem_filter.mp (mem_filter.mp n).1).2 (mem_filter.mp (mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < wt c g P x i <;> simp [hot,ice,happy,shore,h] <;> grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cap : e c g (restrict P.toFinset) ≤ P.length/2 * (P.length/2) := by
  have sub : P.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  rw [t.seed.induced sub,linksSym]
  have l := t.len
  have k := (linkCap c g L _ _).trans
    (Nat.mul_le_mul (t.seed.shoreBound false) (t.seed.shoreBound true))
  rcases l with h|h <;> rw [h] at k ⊢ <;> exact k

omit t in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem balance {h b X Y d E A C J s D : Nat} (hh : h ≤ 3)
    (eq : d=J+s) (pr : 8*h+1+D ≤ C+A)
    (cap : C+s ≤ h*h+Budget.lim h X Y)
    (ch : 5*(A+J)+E ≤ h*(Budget.dim h b+D)+5*(X+Y)) :
    5*d+(5-h)*(C+A-(8*h+1))+E ≤ Budget.raw h b X Y := by
  let W := C+A-(8*h+1)
  have m := Nat.mul_le_mul_left h (show D ≤ W by unfold W;omega)
  have n := Nat.mul_le_mul_right W (show h≤5 by omega)
  change 5*d+(5-h)*W+E ≤ _
  rw [Nat.sub_mul]
  rw [Nat.mul_add h] at ch
  unfold Budget.raw
  have e : W+8*h+1=C+A := by unfold W;omega
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem residual (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) :
    let C := e c g (restrict P.toFinset)
    let s := contacts c x g P
    P.length=6 ∧ 12 ≤ C+s ∧
      (4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) → 13 ≤ C+s) := by
  intro C s
  let U := exterior B P
  let X := hot c g B L x P true
  let Y := hot c g B L x P false
  let D := ice c g B L x P true
  let F := ice c g B L x P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ z ∈ U, count c g P z
  let J := ∑ z ∈ U, extra c g x z
  let W := C+A-(8*(P.length/2)+1)
  let b := size (Nine.outside B)
  let h := P.length/2
  let n := contacts c x g (verts B)
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _ _
  have parts : #U = #X + #D + #Y + #F := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := card_union_of_disjoint ap
    rw [eq,←l,←r,card_union_of_disjoint dx,card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨order,tot,margin,contact⟩ := t.totals
  change P.length+#U = size B at order
  change e c g B = C+A+links c g L (shore U L true) (shore U L false) at tot
  rw [ed] at tot
  have lng := t.len
  have upper := (t.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have sizeb : size B+b=33 := outside_count B
  have bnds : 2 ≤ h ∧ h ≤ 3 ∧ P.length=2*h := by unfold h;omega
  have dim : Budget.dim h b=#U := by unfold Budget.dim; omega
  have high : h*h+Budget.lim h #X #Y < C+s := by
    by_contra! low
    apply Budget.impossible (X:=#X) (Y:=#Y) (d:=n) (E:=E) (W:=W) (Z:=Z)
      bnds.1 bnds.2.1 (show 1 ≤ b by omega) (by omega)
      (t.floor true) (t.floor false) (t.bound avoid true) (t.bound avoid false) (by omega)
    · unfold Budget.base n
      split
      · exact twelve (by omega)
      exact five
    · apply le_min
      · exact t.between false
      · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
        exact t.between true
    · apply Budget.fringe (u:=#D) (v:=#F) (by omega)
      have left : links c g L D Y ≤ #D*(#Y-Budget.offset h #Y) := t.fringe false
      have right : links c g L F X ≤ (#X-Budget.offset h #X)*#F := by
        rw [Nat.mul_comm]
        exact t.fringe true
      exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) left) right
    · have pos := t.seed.core.strict (by omega)
      change 4*_ ≤ E+(C+A-(8*h+1))+Z
      omega
    · change 352 ≤ 2*e c g B + 2*b*n + b*(b-1) at mass
      rw [Nat.mul_assoc] at mass
      change 175 ≤ 8*h+b*(b-1)/2+E+(C+A-(8*h+1))+Z+b*n
      omega
    · apply balance (D:=loss c g L U) (A:=A) (J:=J) bnds.2.1 contact _ low
      · rw [dim];exact t.charge
      change 4*P.length+1+loss c g L U ≤ C+A at margin
      omega
  have cap : C ≤ h*h := t.cap
  have cnt : s ≤ P.length := List.countP_le_length
  change P.length=6 ∧ 12 ≤ C+s ∧ (4 ≤ #X → 4 ≤ #Y → 13 ≤ C+s)
  unfold Budget.lim at high
  rcases lng with eq|eq
  · rw [show h=2 by omega] at high cap
    rw [if_pos rfl] at high;omega
  rw [show h=3 by omega] at high
  simp only [show ¬ (3:Nat)=2 by decide,if_false] at high
  split at high <;> omega

end Trial
end Erdos556.Nine.Large
end

-- NineLargePerm
section
namespace Erdos556.Nine.Large.Trial

open Core Repair Detour

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w : Vertex 33}

namespace Reorder

private structure Choices (r : Nat → Nat → Prop) : Prop where
  pick03 : r 4 1 ∨ r 2 5 ∧ r 9 1 ∨ r 9 2 ∨ r 2 5 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4
  pick04 : r 2 5 ∨ r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∨ r 9 3 ∧ r 9 4
  pick05 : r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∧ r 9 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 4
  pick14 : r 0 3 ∨ r 2 5 ∨ r 0 5 ∧ r 9 3 ∨ r 0 5 ∧ r 9 2
  pick15 : r 9 3 ∨ r 0 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 1 ∧ r 9 2 ∨ r 9 4
  pick25 : r 9 3 ∨ r 4 1 ∨ r 0 3 ∧ r 9 1 ∨ r 0 3 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem choices (r : Nat → Nat → Prop)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat)
    (h₀ : b₀ ≤ 1 ∧ (r 0 3 ↔ b₀ = 1))
    (h₁ : b₁ ≤ 1 ∧ (r 0 5 ↔ b₁ = 1))
    (h₂ : b₂ ≤ 1 ∧ (r 2 5 ↔ b₂ = 1))
    (h₃ : b₃ ≤ 1 ∧ (r 4 1 ↔ b₃ = 1))
    (h₄ : b₄ ≤ 1 ∧ (r 9 1 ↔ b₄ = 1))
    (h₅ : b₅ ≤ 1 ∧ (r 9 2 ↔ b₅ = 1))
    (h₆ : b₆ ≤ 1 ∧ (r 9 3 ↔ b₆ = 1))
    (h₇ : b₇ ≤ 1 ∧ (r 9 4 ↔ b₇ = 1))
    (rich : b₀+b₁+b₂+b₃+b₄+b₅+b₆+b₇ ≥ 5)
    (good : r 0 3 ∨ r 0 5 ∨ r 2 5) : Choices r := by
  simp only [h₀.2,h₁.2,h₂.2] at good
  constructor <;> simp only [h₀.2,h₁.2,h₂.2,h₃.2,h₄.2,h₅.2,h₆.2,h₇.2] <;> omega

private structure Frame (r : Nat → Nat → Prop) (n : Nat) : Prop where
  rev : ∀ {i j}, r i j → r j i
  picks : Choices r
  e90 : r 9 0
  e01 : r 0 1
  e12 : r 1 2
  e23 : r 2 3
  e34 : r 3 4
  e45 : r 4 5
  e59 : r 5 9
  blocked : ∀ Q : List Nat, Q.Nodup → (∀ i ∈ Q, i < n) → Q.length = 8 →
    (9 :: (Q ++ [9])).IsChain r → False

variable {r : Nat → Nat → Prop} {n : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair01 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 1)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,6,7,1,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,1,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e67,hj,h.e12,h.e23,h.e34,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair02 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 2)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,6,8,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,2,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e68,e87,hj,h.e23,h.e34,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair03 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick03 with e41|⟨e25,e91⟩|e92|⟨e25,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,6,7,3,2,1,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,2,1,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e41,h.e45,h.e59⟩
  · refine h.blocked [0,6,7,3,4,5,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,4,5,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.e34,h.e45,h.rev e25,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,3,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,3,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩
  · refine h.blocked [4,3,7,6,0,1,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,7,6,0,1,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev hj,h.rev e67,hi,h.e01,h.e12,e25,h.e59⟩
  · refine h.blocked [4,5,0,6,7,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,5,0,6,7,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.e45,h.rev e05,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e91⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair04 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick04 with e25|⟨e41,e93⟩|e91|e92|⟨e93,e94⟩
  · refine h.blocked [0,6,8,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,6,8,7,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,8,7,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,8,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,8,7,4,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e68,e87,hj,h.e45,h.e59⟩
  · refine h.blocked [4,7,8,6,0,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,7,8,6,0,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev hj,h.rev e87,h.rev e68,hi,h.e01,h.e12,h.e23,h.rev e93⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair05 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick05 with ⟨e41,e93⟩|e91|⟨e92,e93⟩|⟨e41,e92⟩|e94
  · refine h.blocked [0,6,7,5,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,7,5,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [2,3,4,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair12 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 2)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,6,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.e23,h.e34,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair13 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 3)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,6,8,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.e34,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair14 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick14 with e03|e25|⟨e05,e93⟩|⟨e05,e92⟩
  · refine h.blocked [0,3,2,1,6,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,7,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e67,hj,h.e45,h.e59⟩
  · refine h.blocked [0,1,6,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,4,3,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,5,4,7,6,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,5,4,7,6,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e05,h.rev h.e45,h.rev hj,h.rev e67,hi,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [2,3,4,7,6,1,0,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,7,6,1,0,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.rev hj,h.rev e67,hi,h.rev h.e01,e05,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair15 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick15 with e93|e03|⟨e41,e92⟩|⟨e91,e92⟩|e94
  · refine h.blocked [0,1,6,8,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,5,4,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,5,7,8,6,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,5,7,8,6,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.e45,h.rev hj,h.rev e87,h.rev e68,hi,h.rev e91⟩
  · refine h.blocked [4,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair23 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,6,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair24 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 2) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,6,8,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,8,7,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e68,e87,hj,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair25 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick25 with e93|e41|⟨e03,e91⟩|⟨e03,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,1,2,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,1,4,3,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,4,3,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev e41,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [0,3,4,5,7,6,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,4,5,7,6,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.e34,h.e45,h.rev hj,h.rev e67,hi,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [4,3,0,1,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,0,1,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev e03,h.e01,h.e12,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,6,7,5,0,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,6,7,5,0,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.rev e05,h.e01,h.rev e91⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair34 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 3) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,6,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,7,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e67,hj,h.e45,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair35 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 3) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,3,6,8,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,8,7,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e68,e87,hj,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pair45 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 4) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,4,6,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,4,6,7,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.e34,h.rev hi,e67,hj,h.e59⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cases6 (i j : Fin 6) : i < j →
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
    i = 0 ∧ j = 4 ∨ i = 0 ∧ j = 5 ∨ i = 1 ∧ j = 2 ∨
    i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 1 ∧ j = 5 ∨
    i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
    i = 3 ∧ j = 4 ∨ i = 3 ∧ j = 5 ∨ i = 4 ∧ j = 5 := by
  revert i j; decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cover (h : Frame r n) (i j : Fin 6) (lt : i < j)
    (hi : r 6 i.val) (hj : r 7 j.val)
    (conn : (i.val % 2 ≠ j.val % 2 ∧ 8 ≤ n ∧ r 6 7) ∨
      (i.val % 2 = j.val % 2 ∧ 9 ≤ n ∧ r 6 8 ∧ r 8 7)) : False := by
  rcases cases6 i j lt with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat) % 2 ≠ 1 % 2) t.1)
    exact pair01 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair02 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat) % 2 ≠ 3 % 2) t.1)
    exact pair03 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair04 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat) % 2 ≠ 5 % 2) t.1)
    exact pair05 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat) % 2 ≠ 2 % 2) t.1)
    exact pair12 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair13 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat) % 2 ≠ 4 % 2) t.1)
    exact pair14 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair15 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat) % 2 ≠ 3 % 2) t.1)
    exact pair23 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair24 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat) % 2 ≠ 5 % 2) t.1)
    exact pair25 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (3 : Nat) % 2 ≠ 4 % 2) t.1)
    exact pair34 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair35 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (4 : Nat) % 2 ≠ 5 % 2) t.1)
    exact pair45 h k hi hj e

private def read (T : List (Vertex 33)) (x : Vertex 33) (i : Nat) : Vertex 33 :=
  T[i]?.getD x

private def arcAt (c : Coloring 33) (g : Color) (T : List (Vertex 33)) (x : Vertex 33)
    (i j : Nat) : Prop := c.color (read T x i) (read T x j) = g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem readAt {T : List (Vertex 33)} (x : Vertex 33) {i : Nat} (h : i < T.length) :
    read T x i = T[i] := by simp [read,List.getElem?_eq_getElem h]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem readNine {T : List (Vertex 33)} (x : Vertex 33) (h : T.length ≤ 9) :
    read T x 9 = x := by simp [read,List.getElem?_eq_none h]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem blockedList (t : Trial c g B L R x a d P) {T : List (Vertex 33)}
    (nd : T.Nodup) (sub : T ⊆ verts B) (len : T.length ≤ 9) (q : P.length = 6)
    (Q : List Nat) (nq : Q.Nodup) (bound : ∀ i ∈ Q, i < T.length) (sz : Q.length = 8)
    (chain : (9 :: (Q ++ [9])).IsChain (arcAt c g T x)) : False := by
  apply t.blocked (Q.map (read T x))
  · apply nq.map_on
    intro i mi j mj e
    rw [readAt x (bound i mi),readAt x (bound j mj)] at e
    exact (List.getElem_inj nd).mp e
  · intro i mi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mi
    rw [readAt x (bound j m)]
    exact sub (List.getElem_mem _)
  · rw [List.length_map,sz,q]
  · have ch : ((9 :: (Q ++ [9])).map (read T x)).IsChain (Green c g) :=
      (List.isChain_map _).mpr chain
    simpa only [List.map_cons,List.map_append,List.map_nil,readNine x len] using ch

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem price (c : Coloring 33) (g : Color) (a d : Vertex 33) :
    extra c g a d ≤ 1 ∧ (c.color a d = g ↔ extra c g a d = 1) := by
  rw [c.symmetric a d]
  unfold extra
  split <;> simp_all

private def row (v : Fin 6 → Vertex 33) := [v 0,v 1,v 2,v 3,v 4,v 5]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem frame (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {S : List (Vertex 33)} (nd : S.Nodup) (sub : ∀ i ∈ S, i ∈ exterior B P)
    (small : S.length ≤ 3) :
    Frame (arcAt c g (row v ++ S) x) (row v ++ S).length := by
  subst P
  let T := row v ++ S
  have len : T.length ≤ 9 := by simp only [T,row,List.length_append,List.length_cons,List.length_nil]; omega
  have sep : (row v).Disjoint S := by
    intro i m n
    exact (Finset.mem_sdiff.mp (sub i n)).2 (List.mem_toFinset.mpr m)
  have inside : T ⊆ verts B := by
    intro i m
    rcases List.mem_append.mp m with l|r
    · exact t.seed.sub l
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ r)).1
  have almost := t.seed.chain
  simp only [row,List.isChain_cons_cons,List.isChain_singleton,and_true] at almost
  obtain ⟨e01,e12,e23,e34,e45⟩ := almost
  have hd : v 0 = a := Option.some.inj t.seed.head
  have tl : v 5 = d := Option.some.inj t.seed.last
  have picks : Choices (arcAt c g T x) := by
    refine choices _ _ _ _ _ _ _ _ _
      (price c g (v 0) (v 3)) (price c g (v 0) (v 5)) (price c g (v 2) (v 5))
      (price c g (v 4) (v 1)) ?_ ?_ ?_ ?_ rich ?_
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 1)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 2)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 3)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 4)
    · rw [c.symmetric (v 3) (v 0),c.symmetric (v 5) (v 0),c.symmetric (v 5) (v 2)] at good
      exact good
  refine ⟨fun e => (c.symmetric _ _).trans e,picks,?_,e01,e12,e23,e34,e45,?_,
    blockedList t (t.seed.nd.append nd sep) inside len rfl⟩
  · unfold arcAt
    rw [readNine x len]
    change c.color x (v 0) = g
    rw [hd]; exact t.first
  · unfold arcAt
    rw [readNine x len]
    change c.color (v 5) x = g
    rw [tl]; exact t.last

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem readLabel (v : Fin 6 → Vertex 33) (S : List (Vertex 33)) (x : Vertex 33) :
    ∀ i : Fin 6, read (row v ++ S) x i.val = v i := by
  simp [Fin.forall_fin_succ,read,row]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem orderedDetour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (lt : i < j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val % 2 ≠ j.val % 2 ∧ c.color u w=g) ∨
      (i.val % 2 = j.val % 2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
  · have h := frame t v eq rich good (S := [u,w]) (by simp [ne])
      (by simp [mu,mw]) (by simp)
    refine cover h i j lt ?_ ?_ (.inl ⟨pr,le_rfl,e⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'
  · have h := frame t v eq rich good (S := [u,w,z]) (by simp [ne,zu.symm,zw.symm])
      (by simp [mu,mw,mz]) (by simp)
    refine cover h i j lt ?_ ?_ (.inr ⟨pr,le_rfl,uz,zw'⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'

end Reorder

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem detour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {u w : Vertex 33} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (ij : i ≠ j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val % 2 ≠ j.val % 2 ∧ c.color u w=g) ∨
      (i.val % 2 = j.val % 2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases lt_or_gt_of_ne ij with lt|lt
  · exact Reorder.orderedDetour t v eq rich good mu mw ne i j lt hit hit' conn
  · refine Reorder.orderedDetour t v eq rich good mw mu ne.symm j i lt hit' hit ?_
    rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
    · exact .inl ⟨pr.symm,(c.symmetric _ _).trans e⟩
    · exact .inr ⟨pr.symm,z,mz,zw,zu,(c.symmetric _ _).trans zw',(c.symmetric _ _).trans uz⟩

end Erdos556.Nine.Large.Trial
end

-- OddTeenGrowth
section
namespace Erdos556.OddTeenGrowth
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A B C H : Finset V} {k m : ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem step (ba : B ⊆ A) (ac : A ⊆ C) (ch : C ⊆ H)
    (first : ∀ x ∈ H \ A, d G B x ≤ 1) (second : ∀ x ∈ H \ C, d G A x ≤ 1) :
    edges G H ≤ edges G A + edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) := by
  have ah := ac.trans ch
  have sub : C \ A ⊆ H \ A := sdiff_subset_sdiff ch Subset.rfl
  have eq : H \ (H \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ah hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show H \ A ⊆ H from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ H \ A, d G A x) ≤
      ∑ x ∈ H \ A, (1+(if x ∈ C \ A then #(A \ B) else 0)) := by
    refine sum_le_sum fun x hx => ?_
    split
    · rw [split_d G ba]
      exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
    · next no =>
      obtain ⟨hm,out⟩ := mem_sdiff.mp hx
      exact second x (mem_sdiff.mpr ⟨hm,fun h => no (mem_sdiff.mpr ⟨h,out⟩)⟩)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,Nat.mul_comm #(C \ A)] at cap
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem layer (ba : B ⊆ A) (ac : A ⊆ C)
    (first : ∀ x ∈ C \ A, d G B x ≤ 1) :
    edges G C ≤ edges G A + pairs #(C \ A) + #(C \ A)*(1+#(A \ B)) := by
  have eq : C \ (C \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ac hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show C \ A ⊆ C from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ C \ A, d G A x) ≤ ∑ _ ∈ C \ A, (1+#(A \ B)) := by
    refine sum_le_sum fun x hx => ?_
    rw [split_d G ba]
    exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
  rw [sum_const,smul_eq_mul] at cap
  have := bound_edges G (C \ A)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem price {u M : ℕ} (hu : u ≤ M) (hm : 2*k ≤ M) (hk : 10 ≤ k) :
    min (pairs u + peelCost (2*k)) (pairs (2*k) + peelCost u) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*u := by
  have mono {n : ℕ} (lo : 2*k ≤ n) (hi : n ≤ M) :
      peelCost n + (k-1)*M ≤ peelCost M + (k-1)*n := by
    clear hu hm
    induction M, hi using Nat.le_induction with
    | base => omega
    | succ m le ih =>
      rw [peelCost,Nat.mul_add,Nat.mul_one]
      omega
  by_cases big : 2*k ≤ u
  · have := mono big hu
    omega
  have a := mono le_rfl hm
  have t : pairs u + (k-1)*(2*k) ≤ pairs (2*k) + (k-1)*u := by
    have p := Nat.mul_le_mul_left u (show u-1 ≤ 2*k-1 by omega)
    have e : u*(2*k-1) + u = 2*((k-1)*u)+2*u := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    have q : 2*k*(2*k-1) = 2*((k-1)*(2*k)) + 2*k := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    unfold pairs
    omega
  omega

variable {c : Coloring m} {g : Color}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem peel (hk : 10 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {M : ℕ} (hu : #U ≤ M) (hm : 2*k ≤ M) :
    edges (c.colourGraph g) U + peelCost (2*k) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*#U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  have a := price hu hm hk
  have b := bound_edges G U
  unfold G at pay b
  omega

def lowBudget (k s : ℕ) :=
  if 5*k ≤ s then min 70 (k+2+(k-2)*(6*k-s)) else 4*k + k*(k-1)

private def amount (k s : ℕ) :=
  if k ≤ 11 then lowBudget k s else OddTeenRound.budget k s

private def highTest (k : ℕ) :=
  (List.range (k+1)).all fun t => (List.range (t+1)).all fun a =>
    let M := 2*k+1+t-a
    decide (pairs (2*k) + peelCost M + a*(t-a) ≤
      peelCost (2*k) + (k-1)*M + amount k (6*k-t))

private def lowTest (k : ℕ) :=
  (List.range (2*k+1)).all fun b =>
    decide (4*k-b + b*(2*k-b) + b + pairs b ≤ k*b +
      (if k ≤ 11 then 4*k + k*(k-1) else 120+35*(k-12)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem verified :
    ∀ k ∈ [10,11,12,13,14,15], (highTest k && lowTest k) = true := by
  rw [← List.all_eq_true]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked (hk : 10 ≤ k) (up : k ≤ 15) :
    highTest k = true ∧ lowTest k = true :=
  Bool.and_eq_true _ _ |>.mp (verified k (by simp;omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem high (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {s a b : ℕ} (big : 5*k ≤ s)
    (size : #U + s + a ≤ m) (cap : s+a+b ≤ 6*k) :
    edges (c.colourGraph g) U + #U + a*b ≤ k*#U + amount k s := by
  let t := 6*k-s
  let M := 2*k+1+t-a
  have t0 : t ≤ k := by unfold t;omega
  have t1 : a ≤ t := by unfold t;omega
  have p := peel (g:=g) hk avoid (U:=U) (M:=M) (by unfold M t;omega) (by unfold M;omega)
  have h := (checked hk up).1
  unfold highTest at h
  have q := List.all_eq_true.mp h t (List.mem_range.mpr (by omega))
  have r := of_decide_eq_true (List.all_eq_true.mp q a (List.mem_range.mpr (by omega)))
  change pairs (2*k) + peelCost M + a*(t-a) ≤
    peelCost (2*k) + (k-1)*M + amount k (6*k-t) at r
  rw [show 6*k-t=s by unfold t;omega] at r
  have b1 := Nat.mul_le_mul_left a (show b ≤ t-a by unfold t;omega)
  have w : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem small (hk : 12 ≤ k) (up : k ≤ 15) {a b c s u : ℕ}
    (lo : 4*k < s) (hi : s < 5*k) (size : u+a+b ≤ 4*k) (cap : a+b+c ≤ 2*k) :
    u + b*c + b*(1+a) + pairs b ≤ k*b + OddTeenRound.budget k s := by
  have h := (checked (by omega : 10 ≤ k) up).2
  unfold lowTest at h
  have v := of_decide_eq_true (List.all_eq_true.mp h b (List.mem_range.mpr (by omega)))
  rw [if_neg (show ¬k≤11 by omega)] at v
  have m := Nat.mul_le_mul_left b (show c+a ≤ 2*k-b by omega)
  rw [Nat.mul_add] at m
  rw [Nat.mul_add,mul_one,OddTeenRound.budget,if_neg (by omega),if_neg (by omega)]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lowTwo (hk : 10 ≤ k) (up : k ≤ 11) {a b s u : ℕ}
    (hi : s < 5*k) (size : u+a ≤ 4*k) (cap : a+b ≤ 2*k) :
    u + a*b ≤ lowBudget k s := by
  have m := Nat.mul_le_mul_left a (show b ≤ 2*k-a by omega)
  rw [lowBudget,if_neg (by omega)]
  have cert : ∀ i : Fin 2, ∀ j : Fin 23,
      4*(10+i.val)-j.val+j.val*(2*(10+i.val)-j.val) ≤
        4*(10+i.val)+(10+i.val)*(10+i.val-1) := by decide +kernel
  have w := cert ⟨k-10,by omega⟩ ⟨a,by omega⟩
  simp only [show 10+(k-10) = k by omega] at w
  omega

section Local
variable [Fintype V]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem outside {Q R : Finset V} (sub : Q ⊆ R) :
    ∀ x ∈ H \ (H ∩ Low.raise G R), d G Q x ≤ 1 := by
  intro x hx
  obtain ⟨hX,out⟩ := mem_sdiff.mp hx
  have no : x ∉ Low.raise G R := fun h => out (mem_inter.mpr ⟨hX,h⟩)
  by_contra! high
  have lt : 2 ≤ d G R x :=
    high.trans_le (card_le_card (filter_subset_filter _ sub))
  have away : x ∉ R := fun h => no (mem_union_left _ h)
  exact no (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,away⟩,lt⟩))

omit [Fintype V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem large (st : strict G k B) (ne : B.Nonempty) (no : ¬OddIn G B) :
    4*k < #B := by
  have p := st ∅ (empty_ssubset.mpr ne)
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G no
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega

end Local

variable {B H : Finset (Vertex m)}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem main (hk : 10 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + amount k #B := by
  let G := c.colourGraph g
  obtain ⟨s,bip⟩ := OddBip.bipOfNoOdd G no
  let R := Low.raise G B
  let S := Low.raise G R
  let A := H ∩ R
  let C := H ∩ S
  have ba : B ⊆ A := subset_inter sub subset_union_left
  have ah : A ⊆ H := inter_subset_left
  have ac : A ⊆ C := inter_subset_inter Subset.rfl subset_union_left
  have ch : C ⊆ H := inter_subset_left
  have first : ∀ x ∈ H \ A, d G B x ≤ 1 := outside G Subset.rfl
  have second : ∀ x ∈ H \ C, d G A x ≤ 1 := outside G inter_subset_right
  obtain ⟨⟨t,col⟩,ceiling⟩ := Low.two hk up eq avoid st bip
  have free : Low.Bip G A t :=
    fun x hx y hy => col x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A ah free.noOdd
  have bound : #C ≤ 6*k := (card_le_card (show C ⊆ S from inter_subset_right)).trans ceiling
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have rest := card_sdiff_add_card_eq_card ah
  have upper : #H ≤ m := (card_le_univ _).trans (by simp)
  have md := large G st ne no
  have cut := step G ba ac ch first second
  have times := congrArg (fun u => k*u) rest
  rw [Nat.mul_add] at times
  change edges G H + k*#B ≤ edges G B + k*#H + amount k #B
  by_cases big : 5*k ≤ #B
  · have v := high (g:=g) hk up eq avoid (U:=H \ A) (a:=#(A \ B)) (b:=#(C \ A))
      big (by omega) (by omega)
    change edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) ≤
      k*#(H \ A) + amount k #B at v
    omega
  by_cases young : k ≤ 11
  · have v := lowTwo hk young (u:=#(H \ A)) (a:=#(A \ B)) (b:=#(C \ A))
      (by omega : #B < 5*k) (by omega) (by omega)
    have w : edges G (H \ A) ≤ k*#(H \ A) := low _ (by omega)
    rw [amount,if_pos young]
    omega
  let D := H ∩ Low.raise G S
  have cd : C ⊆ D := inter_subset_inter Subset.rfl subset_union_left
  have dh : D ⊆ H := inter_subset_left
  have third : ∀ x ∈ H \ D, d G C x ≤ 1 := outside G inter_subset_right
  have cap : #D ≤ 6*k :=
    (card_le_card (show D ⊆ Low.raise G S from inter_subset_right)).trans
      (Low.three (by omega) up eq avoid st bip).2.2
  have three := card_sdiff_add_card_eq_card cd
  have hb := card_sdiff_add_card_eq_card ch
  have add := layer G ba ac (fun x hx => first x (sdiff_subset_sdiff ch Subset.rfl hx))
  have last := step G ac cd dh second third
  have w : edges G (H \ C) ≤ k*#(H \ C) := low _ (by omega)
  have v := small (by omega : 12 ≤ k) up (a:=#(A \ B)) (b:=#(C \ A)) (c:=#(D \ C))
    (u:=#(H \ C)) md (by omega) (by omega) (by omega)
  have u := congrArg (fun n => k*n) two
  have z := congrArg (fun n => k*n) hb
  rw [Nat.mul_add] at u z
  rw [amount,if_neg young]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem grow (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + OddTeenRound.budget k #B := by
  have h := main (by omega : 10 ≤ k) up eq avoid sub st ne no best low
  rwa [amount,if_neg (by omega : ¬ k ≤ 11)] at h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem growLow (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + lowBudget k #B := by
  have h := main hk (by omega : k ≤ 15) eq avoid sub st ne no best low
  rwa [amount,if_pos up] at h

end Erdos556.OddTeenGrowth
end
