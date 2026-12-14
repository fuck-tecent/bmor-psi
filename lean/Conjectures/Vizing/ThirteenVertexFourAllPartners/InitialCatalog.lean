import Conjectures.Vizing.ThirteenVertexFourAllPartners.Basis

section

namespace Vizing13

def aSort : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, a :: L => a :: L
  | k+1, a :: L =>
      aSort k ((a :: L).filter fun x => !x.testBit k) ++
        aSort k ((a :: L).filter fun x => x.testBit k)

theorem mem_aSort {a : ℕ} (k : ℕ) (L : List ℕ) : a ∈ aSort k L ↔ a ∈ L := by
  induction k generalizing L with
  | zero => cases L <;> rfl
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons b L =>
      simp only [aSort,List.mem_append,ih,List.mem_filter]
      cases a.testBit k <;> simp

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

def aRow (L : List ℕ) (i : ℕ) : ℕ := L[i]?.getD 0

def aAppend (L : List ℕ) (e : ℕ) : List ℕ :=
  L.mapIdx (fun i a => if e.testBit i then a ||| (1 <<< L.length) else a) ++
    [e ||| (1 <<< L.length)]

def aCard : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => aCard n a + (a.testBit n).toNat

theorem aCard_eq (n a : ℕ) : aCard n a = maskCard n a := by
  have hsum (k : ℕ) : aCard k a = ∑ i : Fin k, (a.testBit i.val).toNat := by
    induction k with
    | zero => simp [aCard]
    | succ k ih => rw [aCard, Fin.sum_univ_castSucc, ih]; rfl
  rw [hsum,maskCard,bitSet,Finset.card_filter]
  congr 1
  ext i
  cases a.testBit (i : ℕ) <;> rfl

def rowsDegree (m : ℕ) (L : List ℕ) : Bool := L.all fun a => decide (aCard L.length a ≤ 13-m)

def aFirstDiff (L : List ℕ) (i j : ℕ) : Option ℕ :=
  (List.range L.length).find? fun x => (x != i) && (x != j) && ((aRow L i).testBit x != (aRow L j).testBit x)

def aLocal (L : List ℕ) : Bool := (List.range L.length).all fun j => (List.range j).all fun i =>
  match aFirstDiff L i j with
  | none => true
  | some x => (aRow L i).testBit x

def aPair (L : List ℕ) : Bool :=
  L.all fun u => L.all fun v => !maskSub (2^L.length-1) (u ||| v)

def aStep (m k : ℕ) (L : List ℕ) : List (List ℕ) :=
  (List.range (2^k)).filterMap fun e =>
    let R := aAppend L e
    if rowsDegree m R && aLocal R then some R else none

def aLevel (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (aLevel m k).flatMap (aStep m k)

def aLeaves (m : ℕ) : List (List ℕ) := (aLevel m m).filter aPair

def KnowsRows (G : SimpleGraph V) (k : ℕ) (L : List ℕ) : Prop :=
  L.length = k ∧ ∀ i j : V, i.val < k → j.val < k → ((aRow L i.val).testBit j.val = true ↔ Cvr G i j)

theorem aRow_get {L : List ℕ} {i : ℕ} (hi : i < L.length) : aRow L i = L[i] := by
  rw [aRow,List.getElem?_eq_getElem hi]
  rfl

private theorem aAppend_lt (L : List ℕ) (e : ℕ) {i : ℕ} (hi : i < L.length) :
    aRow (aAppend L e) i = if e.testBit i then aRow L i ||| (1 <<< L.length) else aRow L i := by
  have hlen : i < (L.mapIdx (fun i a => if e.testBit i then a ||| (1 <<< L.length) else a)).length := by simpa using hi
  rw [aAppend,aRow,List.getElem?_append_left hlen,List.getElem?_mapIdx,List.getElem?_eq_getElem hi]
  simp only [Option.map_some,Option.getD_some,aRow_get hi]

private theorem aAppend_last (L : List ℕ) (e : ℕ) : aRow (aAppend L e) L.length = e ||| (1 <<< L.length) := by
  let P := L.mapIdx (fun i a => if e.testBit i then a ||| (1 <<< L.length) else a)
  have hp : P.length = L.length := List.length_mapIdx
  change ((P ++ [e ||| (1 <<< L.length)])[L.length]?).getD 0 = _
  rw [List.getElem?_append_right hp.le, hp, Nat.sub_self]
  rfl

private theorem aAppend_length (L : List ℕ) (e : ℕ) : (aAppend L e).length = L.length+1 := by
  simp [aAppend]

theorem extend_known {G : SimpleGraph V} {k : ℕ} {L : List ℕ} (hk : k < 13) (hL : KnowsRows G k L)
    (hsmall : ∀ i < k, aRow L i < 2^k) :
    ∃ e < 2^k, KnowsRows G (k+1) (aAppend L e) ∧
      (∀ i < k+1, aRow (aAppend L e) i < 2^(k+1)) := by
  let w : V := ⟨k,hk⟩
  let S : Finset (Fin k) := univ.filter (fun i => Cvr G ⟨i.val,i.isLt.trans hk⟩ w)
  obtain ⟨e,he,hEq⟩ := bitSet_exists k S
  have hb (i : V) (hi : i.val < k) : e.testBit i.val = true ↔ Cvr G i w := by
    have ha : (⟨i.val,hi⟩ : Fin k) ∈ bitSet k e ↔ Cvr G i w := by
      rw [hEq]
      simp [S]
    exact (mem_bitSet (i := (⟨i.val,hi⟩ : Fin k))).symm.trans ha
  have hp : 1 <<< L.length = 2^k := by rw [hL.1,Nat.shiftLeft_eq,one_mul]
  refine ⟨e,he,⟨by rw [aAppend_length,hL.1],?_⟩,?_⟩
  · intro i j hi hj
    have hdi : i.val < k ∨ i = w := by
      by_cases h : i.val < k
      · exact Or.inl h
      · exact Or.inr (Fin.ext (show i.val = k by omega))
    have hdj : j.val < k ∨ j = w := by
      by_cases h : j.val < k
      · exact Or.inl h
      · exact Or.inr (Fin.ext (show j.val = k by omega))
    rcases hdi with hlt | rfl
    · rw [aAppend_lt L e (hL.1.symm ▸ hlt),hp]
      rcases hdj with hlt' | rfl
      · have hzero : (2^k:ℕ).testBit j.val = false := Nat.testBit_two_pow_of_ne (by omega)
        split <;> simp only [Nat.testBit_or,hzero,Bool.or_false,hL.2 i j hlt hlt']
      · change (if e.testBit i.val then aRow L i.val ||| 2^k else aRow L i.val).testBit k = true ↔ Cvr G i w
        rw [← hb i hlt]
        have hzero := Nat.testBit_eq_false_of_lt (hsmall _ hlt)
        by_cases h : e.testBit i.val = true <;> simp [h,Nat.testBit_or,Nat.testBit_two_pow_self,hzero]
    · change (aRow (aAppend L e) k).testBit j.val = true ↔ _
      rw [← hL.1,aAppend_last,hp]
      rcases hdj with hlt' | rfl
      · have hz : (2^k:ℕ).testBit j.val = false := Nat.testBit_two_pow_of_ne (by omega)
        simp only [Nat.testBit_or,hz,Bool.or_false,hb _ hlt',cvr_comm (x:=w) (y:=j)]
      · change (e ||| 2^k).testBit k = true ↔ Cvr G w w
        simp [Nat.testBit_or,Nat.testBit_two_pow_self,Cvr]
  · intro i hi
    have hpow : (2^k:ℕ) < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
    by_cases hlt : i < k
    · rw [aAppend_lt L e (hL.1.symm ▸ hlt),hp]
      split
      · exact Nat.or_lt_two_pow ((hsmall _ hlt).trans hpow) hpow
      · exact (hsmall _ hlt).trans hpow
    · have heq : i = L.length := by have := hL.1; omega
      rw [heq,aAppend_last,hp]
      exact Nat.or_lt_two_pow (he.trans hpow) hpow

end Vizing13

end

section

open Finset

namespace Vizing13

private def aPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap (fun j => (List.range j).map fun i => (i,j))

def aCode (L : List ℕ) : ℕ := (aPairs L.length).foldr (fun ij a =>
  if (aRow L ij.1).testBit ij.2 then a ||| (2^edgePos ij.1 ij.2) else a) 0

private theorem mem_aPairs {k i j : ℕ} : (i,j) ∈ aPairs k ↔ i < j ∧ j < k := by
  simp only [aPairs,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨j',hj',i',hi',rfl,rfl⟩
    exact ⟨hi',hj'⟩
  · rintro ⟨hi,hj⟩
    exact ⟨j,hj,i,hi,rfl,rfl⟩

private theorem aCode_testBit (L : List ℕ) (h : ℕ) : (aCode L).testBit h = true ↔
    ∃ i j, i < j ∧ j < L.length ∧ edgePos i j = h ∧ (aRow L i).testBit j = true := by
  have he (q : List (ℕ × ℕ)) :
      (q.foldr (fun (ij : ℕ × ℕ) a => if (aRow L ij.1).testBit ij.2 then a ||| (2^edgePos ij.1 ij.2) else a) 0).testBit h = true ↔
      ∃ ij ∈ q, edgePos ij.1 ij.2 = h ∧ (aRow L ij.1).testBit ij.2 = true := by
    induction q with
    | nil => simp
    | cons a q ih =>
      simp only [List.foldr_cons,List.mem_cons]
      by_cases hh : (aRow L a.1).testBit a.2 = true
      · simp only [hh,ite_true,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,decide_eq_true_eq]
        rw [ih]
        constructor
        · rintro (⟨ij,hij,he,ht⟩ | ha)
          · exact ⟨ij,Or.inr hij,he,ht⟩
          · exact ⟨a,Or.inl rfl,ha,hh⟩
        · rintro ⟨ij,he | he,hp,ht⟩
          · subst ij; exact Or.inr hp
          · exact Or.inl ⟨ij,he,hp,ht⟩
      · simp only [ite_eq_right hh,ih]
        constructor
        · rintro ⟨ij,hi,hp,ht⟩
          exact ⟨ij,Or.inr hi,hp,ht⟩
        · rintro ⟨ij,he | he,hp,ht⟩
          · subst ij; exact (hh ht).elim
          · exact ⟨ij,he,hp,ht⟩
  rw [aCode,he]
  constructor
  · rintro ⟨⟨i,j⟩,hij,he,hb⟩
    exact ⟨i,j,(mem_aPairs.mp hij).1,(mem_aPairs.mp hij).2,he,hb⟩
  · rintro ⟨i,j,hi,hj,he,hb⟩
    exact ⟨(i,j),mem_aPairs.mpr ⟨hi,hj⟩,he,hb⟩

private theorem edgePos_small_inj {i j a b : ℕ} (hi : i < j) (hj : j < 8)
    (ha : a < b) (hb : b < 8) (h : edgePos i j = edgePos a b) : i = a ∧ j = b := by
  interval_cases j <;> interval_cases b <;> simp only [edgePos] at h <;> omega

theorem KnowsRows.knownA {G : SimpleGraph V} {m : ℕ} {L : List ℕ}
    (h : KnowsRows G m L) (hm : m ≤ 8) : KnownA G m (aCode L) := by
  intro i j hij hj
  have hij' : i.val < j.val := hij
  have hlen := h.1
  rw [aCode_testBit]
  constructor
  · rintro ⟨a,b,hab,hb,hpos,ht⟩
    obtain ⟨ha',hb'⟩ := edgePos_small_inj hab (by omega) hij (by omega) hpos
    rw [ha',hb'] at ht
    exact (h.2 i j (hij'.trans hj) hj).mp ht
  · intro hh
    exact ⟨i.val,j.val,hij,h.1.symm ▸ hj,rfl,(h.2 i j (hij'.trans hj) hj).mpr hh⟩

def aCodes (m : ℕ) : List ℕ := (aLeaves m).map aCode

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

private theorem known_degree {G : SimpleGraph V} {m k : ℕ} {L : List ℕ} (hk : k ≤ 13)
    (hL : KnowsRows G k L) (hn : Normal G m) (hm : m ≤ 12) : rowsDegree m L = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < k := hL.1 ▸ hi
  let x : V := ⟨i,hi'.trans_le hk⟩
  have hclos : (bitSet k (aRow L i)).card ≤ (insert x (univ.filter (G.Adj x))).card := by
    let f (y : Fin k) : V := ⟨y.val,y.isLt.trans_le hk⟩
    apply card_le_card_of_injOn f
    · intro y hy
      have hq := (hL.2 x ⟨y.val,y.isLt.trans_le hk⟩ hi' y.isLt).mp ((mem_bitSet (i := y)).mp hy)
      apply mem_insert.mpr
      exact hq.imp Eq.symm (fun h => mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact fun a _ b _ h => Fin.ext (congrArg (fun t : V => t.val) h)
  have hm' := hclos.trans (card_insert_le x (univ.filter (G.Adj x)))
  have hd := hn.cap x
  apply decide_eq_true
  rw [hL.1, ← he, ← aRow_get hi, aCard_eq]
  change (bitSet k (aRow L i)).card ≤ 13-m
  change (bitSet k (aRow L i)).card ≤ degree G x + 1 at hm'
  omega

private theorem known_local {G : SimpleGraph V} {m k : ℕ} {L : List ℕ} (hk : k ≤ m) (hm : m ≤ 12)
    (hL : KnowsRows G k L) (hn : Normal G m) : aLocal L = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro i hi
  have hj' : j < k := hL.1 ▸ List.mem_range.mp hj
  have hi' : i < j := List.mem_range.mp hi
  let u : V := ⟨i,by omega⟩
  let v : V := ⟨j,by omega⟩
  cases he : aFirstDiff L i j with
  | none => rfl
  | some z =>
    have hw := (List.find?_eq_some_iff_getElem.mp he)
    obtain ⟨hh,q,hq,heq,hprev⟩ := hw
    rw [List.getElem_range] at heq
    subst z
    have hq' : q < k := by simpa only [List.length_range,hL.1] using hq
    let w : V := ⟨q,by omega⟩
    simp only [Bool.and_eq_true,bne_iff_ne] at hh
    by_contra hnot
    have hvw : (aRow L j).testBit q = true := by
      cases hhj : (aRow L j).testBit q <;> cases hhi : (aRow L i).testBit q <;> simp_all
    have hprior (t : V) (ht : t < w) (htu : t ≠ u) (htv : t ≠ v) : Cvr G u t ↔ Cvr G v t := by
      have htt : t.val < q := ht
      have hn₁ : t.val ≠ i := fun h => htu (Fin.ext h)
      have hn₂ : t.val ≠ j := fun h => htv (Fin.ext h)
      have hv' := hprev t.val htt
      simp only [List.getElem_range] at hv'
      have hv'' : (aRow L i).testBit t.val = (aRow L j).testBit t.val := by simpa [hn₁,hn₂] using hv'
      have hut : u.val < k := by change i < k; omega
      have htk : t.val < k := by omega
      rw [← hL.2 u t hut htk, ← hL.2 v t hj' htk, hv'']
    have hu' := normal_first_neighbor hn hm (u := u) (v := v) (z := w) hi' (show j < m by omega) (show q < m by omega)
      (fun h => hh.1.1 (congrArg Fin.val h)) (fun h => hh.1.2 (congrArg Fin.val h)) hprior
      ((hL.2 v w hj' hq').mp hvw)
    exact hnot ((hL.2 u w (show i < k by omega) hq').mpr hu')

private theorem known_pair {G : SimpleGraph V} {m : ℕ} {L : List ℕ} (hm : m ≤ 12)
    (hL : KnowsRows G m L) (hn : Normal G m) (hg : Robust G) : aPair L = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < m := hL.1 ▸ hi
  have hj' : j < m := hL.1 ▸ hj
  let x : V := ⟨i,by omega⟩
  let y : V := ⟨j,by omega⟩
  obtain ⟨z,hxz,hyz,hr⟩ := hg x y 12
  have hz : z.val < m := lt_of_not_ge (fun hm => hr ((hn.root z).mpr hm))
  have hh : 2^m-1 < 2^m := by have := Nat.two_pow_pos m; omega
  rw [hL.1]
  have hbad : ¬ maskSub (2^m-1) (u ||| v) = true := by
    intro hb
    have hsub := (maskSub_iff hh).mp hb
    rw [bitSet_full,bitSet_or] at hsub
    have hc := hsub (mem_univ (⟨z.val,hz⟩ : Fin m))
    have hu' := (aRow_get hi).trans hei
    have hv' := (aRow_get hj).trans hej
    rw [← hu',← hv',mem_union,mem_bitSet,mem_bitSet] at hc
    exact hc.elim (fun h => hxz ((hL.2 x z hi' hz).mp h)) (fun h => hyz ((hL.2 y z hj' hz).mp h))
  simp [Bool.eq_false_iff.mpr hbad]

theorem generated_rows {G : SimpleGraph V} {m : ℕ} (hm : m ≤ 12) (hn : Normal G m) (hg : Robust G) :
    ∃ L ∈ aLeaves m, KnowsRows G m L := by
  have hl (k : ℕ) (hk : k ≤ m) : ∃ L ∈ aLevel m k, KnowsRows G k L ∧ (∀ i < k, aRow L i < 2^k) := by
    induction k with
    | zero => exact ⟨[],by simp [aLevel],⟨rfl,fun i _ hi _ => (Nat.not_lt_zero _ hi).elim⟩,
        fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      obtain ⟨L,hmem,hknow,hs⟩ := ih (by omega)
      obtain ⟨e,he,hR,hS⟩ := extend_known (by omega) hknow hs
      have hd := known_degree (by omega) hR hn hm
      have hloc := known_local hk hm hR hn
      refine ⟨aAppend L e,?_ ,hR,hS⟩
      apply List.mem_flatMap.mpr
      refine ⟨L,hmem,List.mem_filterMap.mpr ⟨e,List.mem_range.mpr he,?_⟩⟩
      simp [hd,hloc]
  obtain ⟨L,hL,hknow,_⟩ := hl m le_rfl
  exact ⟨L,List.mem_filter.mpr ⟨hL,known_pair hm hknow hn hg⟩,hknow⟩

end Vizing13

end
