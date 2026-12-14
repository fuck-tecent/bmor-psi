import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Foundation

open Finset
open scoped Classical
namespace Vizing13Inter

abbrev Code := List ℕ
def atC (A : Code) (i : ℕ) := A[i]?.getD 0

structure Plan where
  w : ℕ
  cells : Code
  acts : Code
  costs : Code

def fullStates := ones 378
def Z : Code := [0x8020101020844b004020204108960101020844b01020844b020844b04225844b12cb70010020080404082112c002,0x1004020204108950080404082112a0202041089502041089504108950844a88952555b00200401008081042254004,0x2008040408211260100808104224c04040821126040821126082112610893112649a6d00400802010102084498008,0x401008081042238020101020844700808104223808104223810422382111c22388e38e008010040202041088e0010,0x8020101020843c004020204108780101020843c01020843c020843c0421e043c0f03f001002008040408210f00020,0x1004020204107c000804040820f80020204107c00204107c004107c0083e007c00ffc000200401008081041f000040,0x20080404081f8000100808103f0000404081f80004081f800081f8000fc0007fff00000040080201010207e0000080,0x401008080fe000002010101fc000008080fe0000080fe00000fe00000fffff8000000000801004020203f800000100,0x8020100ff000000040201fe000000100ff0000000ff0000000fffffff0000000000000010020080403fc0000000200,0x100401ff000000000803fe000000001ff000000000fffffffff000000000000000000000200401007fc000000000400,0x2007fe00000000000ffc00000000001fffffffffff000000000000000000000000000000400801ff800000000000800,0x3ff80000000000000fffffffffffffe00000000000000000000000000000000000000000800ffe00000000000001000,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000fff00000000000000002000]
def useAt (x : ℕ) := atC Z x
def mark (h : ℕ) : Finset V := univ.filter fun x => (useAt x).testBit h

theorem marked {h : ℕ} {x : V} : x ∈ mark h ↔ (useAt x).testBit h = true := by
  simp [mark]

def rowMask (s : ℕ) : ℕ := allBits fullStates 13 fun i =>
  if s.testBit i then useAt i else negBits fullStates (useAt i)

def allRows : Bool := (rowMask 0 != 0) && (List.range 13).all fun i =>
  (List.range 13).all fun j => (List.range 13).all fun k =>
    rowMask (2^i ||| 2^j ||| 2^k) != 0

set_option maxHeartbeats 0 in
theorem allRows_true : allRows = true := by decide +kernel

theorem covers (s : ℕ) (hs : rowMask s ≠ 0) :
    ∃ h < 378, mark h = bitSet 13 s := by
  have hp : ∃ h, (rowMask s).testBit h = true := by
    by_contra! he
    exact hs (Nat.eq_of_testBit_eq fun i => by simp [he])
  obtain ⟨h,hh⟩ := hp
  have hf : fullStates.testBit h = true := by
    have hsub (n : ℕ) (f : ℕ → ℕ) : (allBits fullStates n f).testBit h = true →
        fullStates.testBit h = true := by
      induction n with
      | zero => exact id
      | succ n ih => exact fun u => ih (and_bit.mp u).1
    exact hsub _ _ hh
  refine ⟨h,ones_bit.mp hf,?_⟩
  ext x
  rw [marked,mem_bitSet]
  have hrow := (allBits_bit hf).mp hh x.val x.isLt
  split at hrow
  · exact iff_of_true hrow (by assumption)
  · exact iff_of_false ((negBits_bit hf).mp hrow) (by assumption)

theorem single_mask (x : V) : bitSet 13 (2^x.val) = {x} := by
  ext y
  simp [mem_bitSet,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem all_marks (S : Finset V) (hs : S.card < 4) : ∃ h < 378, mark h = S := by
  have ht := allRows_true
  simp only [allRows,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne] at ht
  have h3 (x y z : V) : ∃ h < 378, mark h = {x,y,z} := by
    obtain ⟨h,hh,he⟩ := covers _ (ht.2 _ x.isLt _ y.isLt _ z.isLt)
    refine ⟨h,hh,?_⟩
    rw [he,bitSet_or,bitSet_or,single_mask,single_mask,single_mask]
    ext a
    simp [or_assoc]
  interval_cases hc : S.card
  · obtain ⟨h,hh,he⟩ := covers _ ht.1
    exact ⟨h,hh,by rw [he,card_eq_zero.mp hc]; ext; simp [bitSet]⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    simpa using h3 x x x
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hc
    simpa using h3 x y y
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp hc
    exact h3 x y z

noncomputable def slot (S : Finset V) := if hs : S.card < 4 then (all_marks S hs).choose else 0

theorem slot_spec {S : Finset V} (hs : S.card < 4) : slot S < 378 ∧ mark (slot S) = S := by
  rw [slot,dif_pos hs]
  exact (all_marks S hs).choose_spec

def closedAt (R : Code) (x : ℕ) :=
  anyBits 13 fun y => if (atC R y).testBit x then useAt y else 0

def stateFits (p : Plan) (c : ℕ) := allBits fullStates 13 fun x =>
  if (atC p.cells c).testBit x then fullStates else negBits fullStates (useAt x)

def okSup (R : Code) (p : Plan) (b : ℕ) := allBits fullStates 13 fun x =>
  if (atC p.cells b).testBit x then fullStates else closedAt R x

def replaceAct (p : Plan) (b c : ℕ) := anyBits 16 fun d =>
  if maskImprove b c d then atC p.acts d else 0

def exchangeTest (R : Code) (p : Plan) := allBits fullStates 16 fun c =>
  allBits fullStates 16 fun b => if b ||| c = 15 then fullStates else
    negBits fullStates (okSup R p b &&& atC p.acts c) ||| replaceAct p b c

def monotest (p : Plan) := (List.range 16).all fun a =>
  (atC p.cells a < 8192) && (List.range 16).all fun b =>
  !(maskSub a b) || maskSub (atC p.cells a) (atC p.cells b)

def q0 (p : Plan) (i : ℕ) := atC p.costs i
def charge (p : Plan) (h : ℕ) :=
  if (q0 p 0).testBit h then 0 else if (q0 p 1).testBit h then 1 else
  if (q0 p 2).testBit h then 2 else if (q0 p 3).testBit h then 3 else 4

def allowed (p : Plan) (c : ℕ) := negBits fullStates (anyBits (maskCard 4 c) (q0 p))
def runPlan (R : Code) (p : Plan) : Bool :=
  (atC p.cells 15 == 8191) && monotest p &&
  ((anyBits 16 (atC p.acts)) == fullStates) &&
  ((allBits fullStates 16 fun c => negBits fullStates (atC p.acts c) |||
     (stateFits p c &&& allowed p c)) == fullStates) &&
  (exchangeTest R p == fullStates)

def Matches (G : SimpleGraph V) (R : Code) : Prop :=
  ∀ x y : V, (atC R x).testBit y = true ↔ Cvr G x y

end Vizing13Inter
