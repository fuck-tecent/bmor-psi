import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Reduction

/- Modified for order thirteen from Search by the goldbach-proofs contributors.
   Apache 2.0. Upstream CGandGameEngineLearner/goldbach-proofs,
   d9c12be172f775f229c925a9acfad4811f14a6f3, Vizing/TwelveVertexRankFourAllPartners.
   The bit-routing method follows Hacker’s Delight, second edition, section 7-4. -/
section

namespace Vizing13Inter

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

/-- Share the same twelve rows across edge and degree queries. -/
def matrixStore (N : Matrix) : Matrix :=
  let table := (List.range 13).map fun i => (List.range 13).map fun j => N i j
  fun i j => if i < 13 ∧ j < 13 then ((table[i]?.getD [])[j]?).getD 0 else N i j

theorem matrixStore_eq (N : Matrix) : matrixStore N = N := by
  funext i j
  simp only [matrixStore]
  split
  next h => simp [h.1, h.2]
  next => rfl

open Finset
open scoped Classical

def floorPass (full m : ℕ) (U : Matrix) : ℕ :=
  allBits full 13 fun x => atLeastBits full 13 (openRow U x) m

def pairPass (full : ℕ) (U : Matrix) : ℕ :=
  allBits full 13 fun x => allBits full x (canMeet U x)

def missPass (full : ℕ) (L : Matrix) : ℕ :=
  allBits full 13 fun i => allBits full i fun j =>
    atLeastBits full 13 (fun y => negBits full (L i y ||| L j y)) 3

theorem floorPass_bit {G : SimpleGraph V} {m full h : ℕ} {L U : Matrix}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m) :
    (floorPass full m U).testBit h = true := by
  rw [floorPass,allBits_bit hf]
  intro i hi
  let x : V := ⟨i,hi⟩
  rw [atLeastBits_bit hf,forced_card U h x]
  refine (hn.lower x).trans ?_
  apply card_le_card
  intro z hz
  have ha := mem_neighbors.mp hz
  exact mem_filter.mpr ⟨mem_univ _,ha.ne,hh.upper _ _ (.inr ha)⟩

theorem pairPass_bit {G : SimpleGraph V} {full h : ℕ} {L U : Matrix}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) :
    (pairPass full U).testBit h = true := by
  rw [pairPass,allBits_bit hf]
  intro i hi
  rw [allBits_bit hf]
  intro j hj
  exact canMeet_bit (x := ⟨i,hi⟩) (y := ⟨j,hj.trans hi⟩) hh (hg.2.2 ⟨i,hi⟩ ⟨j,hj.trans hi⟩)

theorem missPass_bit {G : SimpleGraph V} {full h : ℕ} {L U : Matrix}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) :
    (missPass full L).testBit h = true := by
  rw [missPass,allBits_bit hf]
  intro i hi
  rw [allBits_bit hf]
  intro j hj
  rw [atLeastBits_bit hf]
  let x : V := ⟨i,hi⟩
  let y : V := ⟨j,hj.trans hi⟩
  refine (three_miss hg x y).trans ?_
  rw [← card_map (f := Fin.valEmbedding)]
  apply card_le_card
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  have hm := (mem_filter.mp hv).2
  refine mem_filter.mpr ⟨mem_range.mpr v.isLt,?_⟩
  rw [negBits_bit hf,or_bit]
  exact fun h0 => h0.elim (fun k => hm.1 (hh.lower x v k)) (fun k => hm.2 (hh.lower y v k))

def screen (coarse : Bool) (full m r : ℕ) (N : Matrix) : ℕ :=
  let L := matrixStore (lowMatrix m r full N)
  let U := matrixStore (highMatrix m r full N)
  let F := if coarse then U else matrixStore (refineHigh full m r L U)
  let E := if coarse then transposePass full m r N else edgeTest full L F
  full &&& degreePass full m L &&& floorPass full m F &&& pairPass full F &&&
    missPass full L &&& noTri full L &&& E

theorem screen_bit {G : SimpleGraph V} {N : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hc : Carries G r N h) (hg : Good G)
    (hn : Normal G m) (hm : m ≤ 12) (coarse : Bool) :
    (screen coarse full m r N).testBit h = true := by
  simp only [screen, matrixStore_eq, and_bit]
  have hh := hc.sandwich hn hf
  have hd := degreePass_bit hf hh hn
  have hr := noTri_bit hf hh hg.1
  have ho := transposePass_bit hf hn hc
  have hp := missPass_bit hf hh hg
  have hs := refineHigh_sound (r:=r) hf hh hg.1 hn
  cases coarse
  · exact ⟨⟨⟨⟨⟨⟨hf,hd⟩,floorPass_bit hf hs hn⟩,pairPass_bit hf hs hg⟩,hp⟩,hr⟩,edgeTest_bit hf hs hg⟩
  · exact ⟨⟨⟨⟨⟨⟨hf,hd⟩,floorPass_bit hf hh hn⟩,pairPass_bit hf hh hg⟩,hp⟩,hr⟩,ho⟩
end Vizing13Inter

end

section

namespace Vizing13Inter

def Deck.block (D : Deck) : Block := ⟨ones D.width,D.cols⟩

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

end Vizing13Inter

end
section

open scoped Classical

namespace Vizing13Inter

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

end Vizing13Inter

end

section

namespace Vizing13Inter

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

def seed : Deck := ⟨1,fun _ _ => 0⟩

def pipeline (m : ℕ) : ℕ → Gate
  | 0 => ⟨seed,true⟩
  | r+1 => Next (pipeline m r) fun d => prune true m (r+1) (expandRow r d)

theorem pipeline_sound {G : SimpleGraph V} {m r : ℕ}
    (hg : Good G) (hn : Normal G m) (hm : m ≤ 6) (hr : r ≤ 11)
    (hv : (pipeline m r).valid = true) :
    Present G r (pipeline m r).output.block := by
  induction r with
  | zero => exact ⟨0,by simp [pipeline,Deck.block,seed]; decide,fun _ _ _ hi => by omega⟩
  | succ r ih =>
    rw [pipeline] at hv ⊢
    refine Next_sound (ih (by omega)) ?_ hv
    intro hp h
    exact prune_present (by omega) hg hn (expandRow_present G _ _ (by omega) hp) h

end Vizing13Inter
end
