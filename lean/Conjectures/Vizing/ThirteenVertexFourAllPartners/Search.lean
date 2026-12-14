import Conjectures.Vizing.ThirteenVertexFourAllPartners.Basis

section

namespace Vizing13

private def skipOne (full : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | _, [] => (full, [])
  | before, a :: rest =>
    let (after, output) := skipOne full (before &&& a) rest
    (a &&& after, (before &&& after) :: output)

private theorem skipOne_full {full h : ℕ} (hf : full.testBit h = true) (before : ℕ) (l : List ℕ)
    (hc : ∀ a ∈ l, a.testBit h = true) : (skipOne full before l).1.testBit h = true := by
  induction l generalizing before with
  | nil => exact hf
  | cons a l ih =>
    exact and_bit.mpr ⟨hc a List.mem_cons_self,
      ih _ (fun b hb => hc b (List.mem_cons_of_mem _ hb))⟩

private theorem skipOne_bit {full h : ℕ} (hf : full.testBit h = true)
    (l : List ℕ) (i before : ℕ) (hi : i < l.length) (hb : before.testBit h = true)
    (hc : ∀ a < l.length, a ≠ i → (l[a]?.getD 0).testBit h = true) :
    (((skipOne full before l).2)[i]?.getD 0).testBit h = true := by
  induction l generalizing i before with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have hall : ∀ a ∈ rest, a.testBit h = true := by
        intro a ha
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ha
        simpa [List.getElem?_eq_getElem hs] using hc (s+1) (by simpa using hs) (by omega)
      exact and_bit.mpr ⟨hb, skipOne_full hf _ _ hall⟩
    | succ i =>
      have hx : x.testBit h = true := by simpa using hc 0 (by simp) (by omega)
      apply ih i (before &&& x) (by simpa using hi) (and_bit.mpr ⟨hb, hx⟩)
      intro a ha hne
      simpa using hc (a+1) (by simpa using ha) (by omega)

private def rootMasks (full m : ℕ) (U : Matrix) : List (List (List ℕ)) :=
  (List.range 13).map fun j => (List.range (j+1)).map fun k =>
    (skipOne full full ((List.range m).map fun a => U j a ||| U k a)).2

private def rootMaskAt (a : List (List (List ℕ))) (j k i : ℕ) : ℕ :=
  ((((a[j]?.getD [])[k]?).getD [])[i]?).getD 0

private theorem rootMaskAt_bit {full h m i j k : ℕ} {U : Matrix}
    (hf : full.testBit h = true) (hi : i < m) (hj : j < 13) (hk : k < j+1)
    (hc : ∀ a < m, a ≠ i → (U j a ||| U k a).testBit h = true) :
    (rootMaskAt (rootMasks full m U) j k i).testBit h = true := by
  have hget {n t : ℕ} (ht : t < n) : (List.range n)[t]? = some t := by
    rw [List.getElem?_eq_getElem (by simpa using ht), List.getElem_range]
  simp only [rootMaskAt,rootMasks,List.getElem?_map,hget hj,hget hk,
    Option.map_some,Option.getD_some]
  apply skipOne_bit hf _ _ _ (by simpa using hi) hf
  intro a ha hne
  have ha' : a < m := by simpa using ha
  simpa only [List.getElem?_map,hget ha',Option.map_some,Option.getD_some] using hc a ha' hne

/-- Both possible ways to obtain a dominating triple after adding a root edge. -/
def fastRoot (full m : ℕ) (L U : Matrix) : ℕ :=
  let masks := rootMasks full m U
  allBits full m fun i =>
    (anyBits 13 fun j => anyBits (j+1) fun k =>
      rootMaskAt masks j k i &&& negBits full (L j i ||| L k i)) |||
    (anyBits m fun j => anyBits (j+1) fun k =>
      allBits full 12 (triRow U i j k))

private theorem rootOut_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ} {i j k : V}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m)
    (hm : m ≤ 12) (hi : i.val < m) (hk : k ≤ j)
    (hc : ∀ a : V, a ≠ i → Cvr G 12 a ∨ Cvr G j a ∨ Cvr G k a)
    (hnc : ¬ (Cvr G 12 i ∨ Cvr G j i ∨ Cvr G k i)) :
    (anyBits 13 (fun x => anyBits (x+1) fun y =>
      rootMaskAt (rootMasks full m U) x y i &&& negBits full (L x i ||| L y i))).testBit h = true := by
  rw [anyBits_bit]
  refine ⟨j,j.isLt,anyBits_bit.mpr ⟨k,Nat.lt_succ_of_le hk,?_⟩⟩
  rw [and_bit,negBits_bit hf,or_bit]
  refine ⟨rootMaskAt_bit hf hi j.isLt (Nat.lt_succ_of_le hk) ?_,?_⟩
  · intro a ha hne
    let z : V := ⟨a,ha.trans_le (hm.trans (by decide))⟩
    have hnot : ¬ Cvr G 12 z := fun ht => (Nat.not_le_of_lt ha) ((hn.root z).mp ht)
    have hz := (hc z (fun e => hne (congrArg Fin.val e))).resolve_left hnot
    exact or_bit.mpr (hz.imp (hh.upper _ _) (hh.upper _ _))
  · exact fun hz => hnc (Or.inr (hz.imp (hh.lower _ _) (hh.lower _ _)))

private theorem rootIn_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ} {i j k : V}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m)
    (hk : k ≤ j)
    (hc : ∀ a : V, a ≠ 12 → Cvr G i a ∨ Cvr G j a ∨ Cvr G k a)
    (hnc : ¬ (Cvr G i 12 ∨ Cvr G j 12 ∨ Cvr G k 12)) :
    (anyBits m (fun x => anyBits (x+1) fun y =>
      allBits full 12 (triRow U i x y))).testBit h = true := by
  have hj : j.val < m := Nat.lt_of_not_ge fun ht =>
    hnc (Or.inr (Or.inl (cvr_comm.mp ((hn.root j).mpr ht))))
  rw [anyBits_bit]
  refine ⟨j,hj,anyBits_bit.mpr ⟨k,Nat.lt_succ_of_le hk,?_⟩⟩
  rw [allBits_bit hf]
  intro a ha
  let z : V := ⟨a,ha.trans (by decide)⟩
  have hne : z ≠ 12 := fun e => (Nat.ne_of_lt ha) (congrArg Fin.val e)
  rcases hc z hne with hz | hz | hz
  · exact or_bit.mpr (Or.inl (or_bit.mpr (Or.inl (hh.upper _ _ hz))))
  · exact or_bit.mpr (Or.inl (or_bit.mpr (Or.inr (hh.upper _ _ hz))))
  · exact or_bit.mpr (Or.inr (hh.upper _ _ hz))

set_option maxHeartbeats 1000000 in
theorem fastRoot_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) (hn : Normal G m)
    (hm : m ≤ 12) : (fastRoot full m L U).testBit h = true := by
  rw [fastRoot,allBits_bit hf]
  intro a ha
  let i : V := ⟨a,ha.trans_le (hm.trans (by decide))⟩
  have hne : ¬ Cvr G 12 i := fun hh => (Nat.not_le_of_lt ha) ((hn.root i).mp hh)
  rw [or_bit]
  rcases (edge_witness hg 12 i).resolve_left hne with ⟨j,k,hc,hnc⟩ | ⟨j,k,hc,hnc⟩
  · apply Or.inl
    rcases le_total k j with hkj | hjk
    · exact rootOut_bit (i := i) (j := j) (k := k) hf hh hn hm ha hkj hc hnc
    · exact rootOut_bit (i := i) (j := k) (k := j) hf hh hn hm ha hjk (fun z hz => by specialize hc z hz; tauto) (by tauto)
  · apply Or.inr
    rcases le_total k j with hkj | hjk
    · exact rootIn_bit (i := i) (j := j) (k := k) hf hh hn hkj hc hnc
    · exact rootIn_bit (i := i) (j := k) (k := j) hf hh hn hjk (fun z hz => by specialize hc z hz; tauto) (by tauto)

end Vizing13

end

section

/-! # Pruning a batch of interval graphs -/

namespace Vizing13

private theorem excludes_edge {G : SimpleGraph V} {L U : Matrix} {h full : ℕ} {x y : V}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Robust G)
    (hxy : Cvr G x y) : ¬ (witness full L L x y).testBit h = true := by
  rw [witness,anyBits_bit]
  rintro ⟨j,hj,he⟩
  rw [anyBits_bit] at he
  obtain ⟨k,hk,hs⟩ := he
  rw [possibleAt,and_bit] at hs
  have hm := hs.1
  rw [allExc,and_bit,allBits_bit hf,allBits_bit hf] at hm
  obtain ⟨a,ha,hb,hc⟩ := hg x ⟨j,hj⟩ ⟨k,by omega⟩
  have hne : a.val ≠ y.val := fun e => ha ((Fin.ext e).symm ▸ hxy)
  have ht : (triRow L x j k a).testBit h = true := by
    rcases lt_or_gt_of_ne hne with h0|h0
    · exact hm.1 a h0
    · have hh' := hm.2 (12-a.val) (by omega)
      rwa [show 12-(12-a.val)=a.val by omega] at hh'
  rw [triRow, or_bit, or_bit] at ht
  exact ht.elim (fun t => t.elim (fun u => ha (hh.lower _ _ u)) (fun u => hb (hh.lower _ _ u)))
    (fun t => hc (hh.lower _ _ t))

def refineHigh (full m r : ℕ) (L U : Matrix) : Matrix :=
  fun i j =>
    if i < r ∨ j < r ∨ 12 ≤ i ∨ 12 ≤ j ∨ i = j then U i j
    else L i j ||| L j i ||| (U i j &&& negBits full
      (atCap full m L i ||| atCap full m L j ||| witness full L L i j ||| witness full L L j i))

theorem refineHigh_sound {G : SimpleGraph V} {L U : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Robust G) (hn : Normal G m) :
    Sandwich G L (refineHigh full m r L U) h := by
  refine ⟨hh.lower,fun x y ha => ?_⟩
  rw [refineHigh]
  split
  · exact hh.upper _ _ ha
  next hneq =>
    have hxy : x ≠ y := fun e => hneq (Or.inr <| Or.inr <| Or.inr <| Or.inr <| congrArg Fin.val e)
    rw [or_bit,or_bit,and_bit,negBits_bit hf,or_bit,or_bit,or_bit]
    by_cases hl : (L x y).testBit h = true ∨ (L y x).testBit h = true
    · exact Or.inl hl
    refine Or.inr ⟨hh.upper _ _ ha,?_⟩
    rintro (((h1|h2)|h3)|h4)
    · exact hl (Or.inl (atCap_forces hf hh hn h1 hxy ha))
    · have hw := atCap_forces hf hh hn h2 hxy.symm (cvr_comm.mp ha)
      exact hl (Or.inr hw)
    · exact excludes_edge hf hh hg ha h3
    · exact excludes_edge hf hh hg (cvr_comm.mp ha) h4

/-- Share the same thirteen rows across edge and degree queries. -/
def matrixStore (N : Matrix) : Matrix :=
  let table := (List.range 13).map fun i => (List.range 13).map fun j => N i j
  fun i j => if i < 13 ∧ j < 13 then ((table[i]?.getD [])[j]?).getD 0 else N i j

theorem matrixStore_eq (N : Matrix) : matrixStore N = N := by
  funext i j
  simp only [matrixStore]
  split
  next h => simp [h.1, h.2]
  next => rfl

def screen (coarse : Bool) (full m r : ℕ) (N : Matrix) : ℕ :=
  let L := matrixStore (lowMatrix m r full N)
  let U := matrixStore (highMatrix m r full N)
  let F := if coarse then U else matrixStore (refineHigh full m r L U)
  let E := if coarse then fastRoot full m L F else edgeTest full L F
  full &&& degreePass full m L &&& noTri full L &&& noPack full F &&&
    transposePass full m r N &&& E

theorem screen_bit {G : SimpleGraph V} {N : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hc : Carries G r N h) (hg : Good G)
    (hn : Normal G m) (hm : m ≤ 12) (coarse : Bool) :
    (screen coarse full m r N).testBit h = true := by
  simp only [screen, matrixStore_eq]
  have hh := hc.sandwich hn hf
  have hd := degreePass_bit hf hh hn
  have hr := noTri_bit hf hh hg.1
  have ho := transposePass_bit hf hn hc
  have hs := refineHigh_sound (r:=r) hf hh hg.1 hn
  cases coarse
  · exact and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨hf,hd⟩,hr⟩,
      noPack_bit hf hs hg.2.2⟩,ho⟩,edgeTest_bit hf hs hg⟩
  · exact and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨and_bit.mpr ⟨hf,hd⟩,hr⟩,
      noPack_bit hf hh hg.2.2⟩,ho⟩,fastRoot_bit hf hh hg hn hm⟩

end Vizing13

end

section

/-! # Slice, filter and compress the tables of graph completions -/

namespace Vizing13

def Deck.block (D : Deck) : Block := ⟨ones D.width,D.cols⟩

def rawDeck (m a : ℕ) : Deck :=
  let t := Deck.words (12-m) (choices m a)
  ⟨t.width, fun i j => if j < m then
    (if a.testBit (edgePos i j) then ones t.width else 0) else t.cols i (j-m)⟩

theorem rawDeck_present {G : SimpleGraph V} {m a : ℕ} (hm : m ≤ 8)
    (hg : Good G) (hn : Normal G m) (ha : KnownA G m a) :
    Present G m (rawDeck m a).block := by
  obtain ⟨h,hh,he⟩ := cross_words hm hg hn ha
  refine ⟨h,ones_bit.mpr hh,?_⟩
  intro i j hij hi hj
  by_cases h0 : j.val < m
  · simp only [rawDeck,Deck.block,ite_eq_left h0]
    split
    next ht => exact iff_of_true (ones_bit.mpr hh) ((ha i j hij h0).mp ht)
    next ht => simp [← ha i j hij h0,ht]
  · simp only [rawDeck,Deck.block,ite_eq_right h0]
    exact he i j hi (le_of_not_gt h0) hj

def Deck.slice (D : Deck) (start len : ℕ) : Deck :=
  ⟨len,fun i j => (D.cols i j >>> start) &&& ones len⟩

theorem sliced_present {G : SimpleGraph V} {r h : ℕ} {D : Deck} (hc : Carries G r D.cols h)
    {start len : ℕ} (hl : start ≤ h) (hr : h < start+len) :
    Present G r (D.slice start len).block := by
  have hk : (ones len).testBit (h-start) = true := ones_bit.mpr (by omega)
  refine ⟨h-start,hk,?_⟩
  intro i j hij hi hj
  simp only [Deck.block, Deck.slice, and_bit, Nat.testBit_shiftRight,
    Nat.add_sub_of_le hl,hk,and_true]
  exact hc i j hij hi hj

def spanAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, x =>
    let p := 1 <<< q
    let y := x >>> p
    if y = 0 then spanAux q x else p + spanAux q y

def spanWidth (q x : ℕ) := if x = 0 then 0 else spanAux q x + 1

structure Gate where
  output : Deck
  valid : Bool

def emptyGate : Gate := ⟨⟨0,fun _ _ => 0⟩,true⟩

def narrow (full width active : ℕ) (N : Matrix) : Gate :=
  if active = 0 then emptyGate else
    let steps := spanWidth 25 width
    let s := Route.run steps full ⟨active,N⟩ steps
    let width' := spanWidth steps s.block.live
    ⟨⟨width',s.block.data⟩,s.safe && (s.block.live == ones width')⟩

theorem narrow_present {G : SimpleGraph V} {r full width active : ℕ} {N : Matrix}
    (hp : Present G r ⟨active,N⟩) (hv : (narrow full width active N).valid = true) :
    Present G r (narrow full width active N).output.block := by
  rw [narrow] at hv ⊢
  split at hv
  next he =>
    obtain ⟨h,hh,_⟩ := hp
    simp [he] at hh
  next hn =>
    rw [ite_eq_right hn]
    let q := spanWidth 25 width
    let b := (⟨active,N⟩ : Block)
    let o := Route.run q full b q
    change (o.safe && (o.block.live == ones (spanWidth q o.block.live))) = true at hv
    rw [Bool.and_eq_true, beq_iff_eq] at hv
    have hs : Present G r o.block := hp.move (Route.run_works q full b q hv.1)
    obtain ⟨h,hh,hc⟩ := hs
    rw [hv.2] at hh
    exact ⟨h,hh,hc⟩

def prune (coarse : Bool) (m r : ℕ) (D : Deck) : Gate :=
  let full := ones D.width
  let N := matrixStore D.cols
  narrow full D.width (screen coarse full m r N) N

theorem prune_present {G : SimpleGraph V} {m r : ℕ} {D : Deck} {coarse : Bool}
    (hm : m ≤ 12) (hg : Good G) (hn : Normal G m) (hp : Present G r D.block)
    (hv : (prune coarse m r D).valid = true) :
    Present G r (prune coarse m r D).output.block := by
  simp only [prune, matrixStore_eq] at hv ⊢
  obtain ⟨h,hh,hc⟩ := hp
  have hb := screen_bit hh hc hg hn hm coarse
  exact narrow_present ⟨h,hb,hc⟩ hv

end Vizing13

end

section

namespace Vizing13

def BankValid (m : ℕ) (D : Deck) : Prop :=
  ∀ G : SimpleGraph V, Normal G m → Present G 11 D.block → Transfer G

end Vizing13

end

section

open scoped Classical

namespace Vizing13

private def writeEdge (D : Deck) (r c value : ℕ) : Deck :=
  ⟨D.width, fun i j =>
    if i = r ∧ j = c then value else D.cols i j &&& ones D.width⟩

private def forkEdge (D : Deck) (r c : ℕ) : Deck :=
  (writeEdge D r c 0).join (writeEdge D r c (ones D.width))

private theorem fork_width (D : Deck) (r c : ℕ) :
    (forkEdge D r c).width = D.width + D.width := rfl

private theorem writeEdge_test (D : Deck) {h : ℕ} (hh : h < D.width) (r c i j v : ℕ) :
    ((writeEdge D r c v).cols i j).testBit h =
      if i = r ∧ j = c then v.testBit h else (D.cols i j).testBit h := by
  by_cases hij : i = r ∧ j = c
  · simp [writeEdge,hij]
  · simp [writeEdge,hij,Nat.testBit_and,ones_bit.mpr hh]

private theorem fork_left (D : Deck) {h : ℕ} (hh : h < D.width) (r c i j : ℕ) :
    ((forkEdge D r c).cols i j).testBit h =
      if i = r ∧ j = c then false else (D.cols i j).testBit h := by
  rw [forkEdge, Deck.join_left _ _ (show h < (writeEdge D r c 0).width from hh)]
  simpa only [Nat.zero_testBit] using writeEdge_test D hh r c i j 0

private theorem fork_right (D : Deck) {h : ℕ} (hh : h < D.width) (r c i j : ℕ) :
    ((forkEdge D r c).cols i j).testBit (D.width+h) =
      if i = r ∧ j = c then true else (D.cols i j).testBit h := by
  change (((writeEdge D r c 0).join (writeEdge D r c (ones D.width))).cols i j).testBit
    ((writeEdge D r c 0).width + h) = _
  rw [Deck.join_right]
  simpa only [ones_bit.mpr hh] using writeEdge_test D hh r c i j (ones D.width)

private def expandPrefix (r : ℕ) (D : Deck) : ℕ → Deck
  | 0 => D
  | n+1 => forkEdge (expandPrefix r D n) r (r+1+n)

def expandRow (r : ℕ) (D : Deck) : Deck := expandPrefix r D (11-r)

private theorem expandPrefix_width (r : ℕ) (D : Deck) (n : ℕ) :
    (expandPrefix r D n).width = D.width * 2^n := by
  induction n with
  | zero => simp [expandPrefix]
  | succ n ih => rw [expandPrefix, fork_width, ih, pow_succ, Nat.mul_two, Nat.mul_add]

private theorem can_extend (G : SimpleGraph V) (r : ℕ) (D : Deck) {h : ℕ}
    (hh : h < D.width) (hc : Carries G r D.cols h) (n : ℕ) (hn : r+n ≤ 11) :
    ∃ k < 2^n, ∀ i j : V, i < j → j.val < 12 →
      (i.val < r ∨ i.val = r ∧ j.val ≤ r+n) →
      (((expandPrefix r D n).cols i j).testBit (h + D.width*k) = true ↔ Cvr G i j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,fun i j hij hj hi => ?_⟩
    have hi' : i.val < r := by
      rcases hi with ht | ⟨he,hj⟩
      · exact ht
      · have hlt : i.val < j.val := hij
        omega
    simpa only [expandPrefix, Nat.mul_zero, Nat.add_zero] using hc i j hij hi' hj
  | succ n ih =>
    let A := expandPrefix r D n
    have hprev : r+n ≤ 11 := by omega
    obtain ⟨k,hk,hx⟩ := ih hprev
    have hlen : A.width = D.width * 2^n := expandPrefix_width r D n
    have hb : h + D.width*k < A.width := by
      rw [hlen]
      calc
        _ < D.width + D.width*k := Nat.add_lt_add_right hh _
        _ = D.width*(k+1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
        _ ≤ D.width * 2^n := Nat.mul_le_mul_left _ hk
    let x : V := ⟨r,by omega⟩
    let y : V := ⟨r+1+n,by omega⟩
    by_cases he : Cvr G x y
    · refine ⟨k+2^n,by rw [pow_succ, Nat.mul_two]; omega,?_⟩
      intro i j hij hj hi
      have hadd : h + D.width*(k+2^n) = A.width + (h + D.width*k) := by
        rw [hlen,Nat.mul_add]
        ac_rfl
      rw [hadd, expandPrefix, fork_right A hb]
      by_cases hab : i.val = r ∧ j.val = r+1+n
      · have hi' : i = x := Fin.ext hab.1
        have hj' : j = y := Fin.ext hab.2
        rw [ite_eq_left hab, hi', hj']
        exact iff_of_true rfl he
      · rw [ite_eq_right hab]
        exact hx i j hij hj (by omega)
    · refine ⟨k, by have hh' := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := n); rw [pow_succ, Nat.mul_two]; omega,?_⟩
      intro i j hij hj hi
      rw [expandPrefix, fork_left A hb]
      by_cases hab : i.val = r ∧ j.val = r+1+n
      · have hi' : i = x := Fin.ext hab.1
        have hj' : j = y := Fin.ext hab.2
        rw [ite_eq_left hab, hi', hj']
        exact iff_of_false Bool.false_ne_true he
      · rw [ite_eq_right hab]
        exact hx i j hij hj (by omega)

theorem expandRow_present (G : SimpleGraph V) (r : ℕ) (D : Deck) (hr : r < 11)
    (hp : Present G r ⟨ones D.width,D.cols⟩) :
    Present G (r+1) ⟨ones (expandRow r D).width,(expandRow r D).cols⟩ := by
  obtain ⟨h,hh,hc⟩ := hp
  have hwidth := ones_bit.mp hh
  obtain ⟨k,hk,he⟩ := can_extend G r D hwidth hc (11-r) (by omega)
  refine ⟨h + D.width*k,ones_bit.mpr ?_,?_⟩
  · rw [expandRow, expandPrefix_width]
    calc
      _ < D.width + D.width*k := Nat.add_lt_add_right hwidth _
      _ = D.width*(k+1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
      _ ≤ D.width * 2^(11-r) := Nat.mul_le_mul_left _ hk
  · intro i j hij hi hj
    exact he i j hij hj (by omega)

end Vizing13

end

section

/-! # Independent interval checks for both enumeration stages -/

namespace Vizing13

def Next (s : Gate) (f : Deck → Gate) : Gate :=
  if s.output.width = 0 then s else
    let t := f s.output
    ⟨t.output,s.valid && t.valid⟩

theorem Next_sound {G : SimpleGraph V} {r z : ℕ} {s : Gate} {f : Deck → Gate}
    (hs : s.valid = true → Present G r s.output.block)
    (ht : Present G r s.output.block → (f s.output).valid = true →
      Present G z (f s.output).output.block)
    (hv : (Next s f).valid = true) : Present G z (Next s f).output.block := by
  rw [Next] at hv ⊢
  split at hv
  next he =>
    obtain ⟨h,hh,_⟩ := hs hv
    have h0 := ones_bit.mp hh
    omega
  next hn =>
    rw [ite_eq_right hn]
    exact ht (hs (Bool.and_eq_true _ _ |>.mp hv).1) (Bool.and_eq_true _ _ |>.mp hv).2

def front (m : ℕ) (D : Deck) : Gate :=
  Next (prune true m m D) (prune false m m)

theorem front_present {G : SimpleGraph V} {D : Deck} {m : ℕ}
    (hm : m ≤ 12) (hg : Good G) (hn : Normal G m) (hp : Present G m D.block)
    (hv : (front m D).valid = true) : Present G m (front m D).output.block :=
  Next_sound (prune_present hm hg hn hp) (prune_present hm hg hn) hv

def finish (m : ℕ) : ℕ → ℕ → Deck → Gate
  | 0, _, D => ⟨D,true⟩
  | n+1, r, D => Next (prune false m (r+1) (expandRow r D)) (finish m n (r+1))

theorem finish_present {G : SimpleGraph V} {D : Deck} {m n r : ℕ}
    (hm : m ≤ 12) (hg : Good G) (hn : Normal G m) (hr : r+n=11)
    (hp : Present G r D.block)
    (hv : (finish m n r D).valid = true) :
    Present G 11 (finish m n r D).output.block := by
  induction n generalizing r D with
  | zero =>
    have he : r=11 := by omega
    subst r
    exact hp
  | succ n ih =>
    have ht := expandRow_present G r D (by omega) hp
    rw [finish] at hv ⊢
    exact Next_sound (prune_present hm hg hn ht) (ih (by omega)) hv

def toBank (depth base : ℕ) (bank : Deck) (s : Gate) : Bool :=
  s.valid && (s.output.width == 0 ||
    (decide (base + s.output.width ≤ bank.width) &&
      ((anyBits 12 fun j => anyBits (min j depth) fun i =>
        s.output.cols i j ^^^ (bank.cols i j >>> base)) &&& ones s.output.width == 0)))

theorem toBank_sound {G : SimpleGraph V} {depth base : ℕ} {bank : Deck} {s : Gate}
    (hs : s.valid = true → Present G depth s.output.block)
    (hv : toBank depth base bank s = true) : Present G depth bank.block := by
  rw [toBank, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at hv
  obtain ⟨h,hh,hc⟩ := hs hv.1
  have hl := ones_bit.mp hh
  rcases hv.2 with e | ⟨hbase,hall⟩
  · omega
  refine ⟨base+h,ones_bit.mpr (by omega),?_⟩
  intro i j hij hi hj
  have he : (s.output.cols i j ^^^ (bank.cols i j >>> base)).testBit h ≠ true := by
    intro hp
    have ha : ((anyBits 12 fun y => anyBits (min y depth) fun x =>
        s.output.cols x y ^^^ (bank.cols x y >>> base)) &&& ones s.output.width).testBit h = true :=
      and_bit.mpr ⟨anyBits_bit.mpr ⟨j,hj,
      anyBits_bit.mpr ⟨i,lt_min hij hi,hp⟩⟩,hh⟩
    rw [hall] at ha
    simp at ha
  rw [Nat.testBit_xor,Nat.testBit_shiftRight] at he
  have hbit : (s.output.cols i j).testBit h = (bank.cols i j).testBit (base+h) := by
    cases ha : (s.output.cols i j).testBit h <;>
      cases hb : (bank.cols i j).testBit (base+h) <;> simp_all only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  change (bank.cols i j).testBit (base+h) = true ↔ _
  rw [← hbit]
  exact hc i j hij hi hj

def startCheck (m a start len base : ℕ) (mid : Deck) : Bool :=
  toBank m base mid (front m ((rawDeck m a).slice start len))

def endCheck (m start len base : ℕ) (mid bank : Deck) : Bool :=
  toBank 11 base bank (finish m (11-m) m (mid.slice start len))

end Vizing13

end

section

/-! # Combining intervals of bit columns -/

namespace Vizing13

def Region (m : ℕ) (D : Deck) (P : SimpleGraph V → Prop) (a b : ℕ) : Prop :=
  ∀ G : SimpleGraph V, Good G → Normal G m →
    ∀ h, a ≤ h → h < b → Carries G m D.cols h → P G

namespace Region

variable {m a b c : ℕ} {D : Deck} {P : SimpleGraph V → Prop}

theorem join (ha : Region m D P a b) (hb : Region m D P b c) : Region m D P a c := by
  intro G hg hn h h1 h2 he
  rcases lt_or_ge h b with hb'|hb'
  · exact ha G hg hn h h1 hb' he
  · exact hb G hg hn h hb' h2 he

theorem empty : Region m D P a a := by
  intro G hg hn h h1 h2
  omega

theorem complete (hr : Region m D P 0 b) (hw : D.width ≤ b)
    (G : SimpleGraph V) (hg : Good G) (hn : Normal G m) (hp : Present G m D.block) :
    P G := by
  obtain ⟨h,hh,hc⟩ := hp
  exact hr G hg hn h (Nat.zero_le _) ((ones_bit.mp hh).trans_le hw) hc

end Region

def Sent (m : ℕ) (D : Deck) (G : SimpleGraph V) : Prop := Present G m D.block

theorem first_region {m code start len base : ℕ} {mid : Deck} (hm : m ≤ 8)
    (hc : startCheck m code start len base mid = true) :
    Region m (rawDeck m code) (Sent m mid) start (start+len) := by
  intro G hg hn h hl hr hrw
  exact toBank_sound
    (front_present (by omega) hg hn (sliced_present hrw hl hr)) hc

theorem rear_region {m start len base : ℕ} {mid target : Deck} (hm : m ≤ 8)
    (ht : BankValid m target) (hc : endCheck m start len base mid target = true) :
    Region m mid Transfer start (start+len) := by
  intro G hg hn h hl hr hrw
  have hp : Present G m (mid.slice start len).block := sliced_present hrw hl hr
  exact ht G hn <| toBank_sound
    (finish_present (n:=11-m) (by omega) hg hn (by omega) hp) hc

def Sends (m : ℕ) (D : Deck) (L : List ℕ) : Prop :=
  ∀ a ∈ L, ∀ G : SimpleGraph V, Good G → Normal G m → KnownA G m a → Sent m D G

namespace Sends

variable {m a b : ℕ} {D : Deck} {L R : List ℕ}

theorem nil : Sends m D [] := by simp [Sends]

theorem cons (hm : m ≤ 8) (hr : Region m (rawDeck m a) (Sent m D) 0 b)
    (hw : (rawDeck m a).width ≤ b) (ht : Sends m D L) : Sends m D (a::L) := by
  intro x hx G hg hn ha
  rcases List.mem_cons.mp hx with rfl|h
  · exact hr.complete hw G hg hn (rawDeck_present hm hg hn ha)
  · exact ht x h G hg hn ha

theorem append (hl : Sends m D L) (hr : Sends m D R) : Sends m D (L ++ R) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hl a h
  · exact hr a h

end Sends

end Vizing13

end
