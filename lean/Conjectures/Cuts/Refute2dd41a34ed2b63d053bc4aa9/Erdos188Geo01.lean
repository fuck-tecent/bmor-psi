import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.OrderFacts

/-! Erdős #188. Nonexistence of a closed unit envelope over any least-upper-bound complete ordered field. -/
-- P188PureEliminated.lean
/-! Local lemmas for Erdős #188, private candidate. Not the full statement. -/

/-!
Erdős 188: certified exclusion of eight mixed-arm sign data.
This file proves a local geometric lemma, NOT the full coloring claim.
Every computation used by a theorem is reduced in the kernel.
-/
namespace Erdos188.Mixed

def full (d : Nat) : Nat := (1 <<< (2^d)) - 1

theorem full_bit (d x : Nat) : (full d).testBit x = decide (x < 2^d) := by
  simp [full, Nat.shiftLeft_eq]

/-- All assignments of d Boolean variables in parallel. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, j =>
    if j = d then full d <<< (2^d)
    else
      let c := column d j
      c ||| (c <<< (2^d))

theorem column_bit (d j x : Nat) :
    (column d j).testBit x = (decide (x < 2^d) && x.testBit j) := by
  induction d generalizing x with
  | zero =>
    by_cases h : x = 0
    · subst x; simp [column]
    · have : ¬ x < 1 := by omega
      simp [column, this]
  | succ d ih =>
    have hd : 2^(d+1) = 2^d + (2^d : Nat) := by rw [Nat.pow_succ]; omega
    rw [column]
    by_cases e : j = d
    · subst j
      rw [ite_eq_left rfl, Nat.testBit_shiftLeft, full_bit]
      by_cases h : x < 2^(d+1)
      · by_cases b : x < 2^d
        · simp [h, Nat.not_le.mpr b, Nat.testBit_lt_two_pow b]
        · have h₁ := Nat.le_of_not_gt b
          have h₂ : x - 2^d < 2^d := by omega
          simp [h, h₁, h₂, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h₁ h]
      · have h₂ : ¬ x - 2^d < 2^d := by omega
        simp [h,h₂]
    · rw [ite_eq_right e, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases h : x < 2^(d+1)
      · by_cases b : x < 2^d
        · simp [h,b,Nat.not_le.mpr b]
        · have h₁ := Nat.le_of_not_gt b
          have h₂ : x - 2^d < 2^d := by omega
          simp only [h, b, h₁, h₂, decide_true, decide_false, Bool.false_and,
             Bool.true_and, Bool.false_or]
          rcases Nat.lt_or_gt_of_ne e with lt | gt
          · have h₃ := Nat.testBit_two_pow_add_gt lt (x - 2^d)
            rw [Nat.add_sub_of_le h₁] at h₃
            exact h₃.symm
          · have hj := Nat.pow_le_pow_right (n:=2) (by decide) gt
            rw [Nat.testBit_lt_two_pow (show x - 2^d < 2^j by omega)]
            rw [Nat.testBit_lt_two_pow (show x < 2^j by omega)]
      · have r : ¬ x < 2^d := by omega
        have h₂ : ¬ x - 2^d < 2^d := by omega
        simp [r,h,h₂]


/-- A Boolean predicate and, provably, all its 2^18 values. -/
structure Rule where
  holds : Nat → Bool
  table : Nat
  sound : ∀ x, x < 2^18 → table.testBit x = holds x

namespace Rule
def atom (j : Nat) : Rule :=
  ⟨fun x => x.testBit j, column 18 j, by
    intro x h
    rw [column_bit]
    simp only [h, decide_true, Bool.true_and]⟩
def yes : Rule := ⟨fun _ => true, full 18, by intro x h; simp only [full_bit, h, decide_true]⟩
def no : Rule := ⟨fun _ => false, 0, by intro x _; simp⟩
def neg (f : Rule) : Rule :=
  ⟨fun x => !(f.holds x), f.table ^^^ full 18, by
    intro x h
    simp only [Nat.testBit_xor, full_bit, f.sound x h, h, decide_true, Bool.xor_true]⟩
def meet (f g : Rule) : Rule :=
  ⟨fun x => f.holds x && g.holds x, f.table &&& g.table, by
    intro x h
    simp only [Nat.testBit_and, f.sound x h, g.sound x h]⟩
def join (f g : Rule) : Rule :=
  ⟨fun x => f.holds x || g.holds x, f.table ||| g.table, by
    intro x h
    simp only [Nat.testBit_or, f.sound x h, g.sound x h]⟩
def all {α : Type} (l : List α) (f : α → Rule) : Rule :=
  l.foldr (fun i z => meet (f i) z) yes
def any {α : Type} (l : List α) (f : α → Rule) : Rule :=
  l.foldr (fun i z => join (f i) z) no
end Rule

/-- The first nine bits mean no negative vertical witness at j.
    The next nine mean no positive vertical witness at j. -/
def p (j : Nat) : Rule := Rule.atom j
def q (j : Nat) : Rule := Rule.atom (9+j)

def marks : List (List Nat) :=
  [[0,2,5,8],[0,3,5,8],[0,3,6,8],[1,3,6],[1,4,6],[1,4,7],[2,4,7],[2,5,7]]

/-- An arm is compatible with a vertical velocity of slope ±1 whose
    projection vanishes at one of its retained marks. -/
def vertical (t : List Nat) : Rule :=
  Rule.any t fun m =>
    Rule.any [true,false] fun up =>
      Rule.all t fun j =>
        if j == m then Rule.yes
        else if (decide (j < m)) == up then (p j).neg else (q j).neg

/-- At most n arms fail the vertical test. -/
def budget : List (List Nat) → Nat → Rule
  | [], _ => Rule.yes
  | t::ts, 0 => (vertical t).meet (budget ts 0)
  | t::ts, n+1 => ((vertical t).meet (budget ts (n+1))).join (budget ts n)

/-- The two roots are in {0,...,8}; plus selects the positive slope,
    leftA selects whether the A projection is used at the left anchor. -/
structure Probe where
  m : Nat
  n : Nat
  plus : Bool
  leftA : Bool

/-- A probe root is pinned. A same-sign strict witness also kills the slot.
    L,R are the sets of extra positive A and negative B witnesses. -/
def freeAt (L R : List Nat) (j root : Nat) (plus isA : Bool) : Rule :=
  if j == root then Rule.no
  else if decide (j < root) == plus then
    if (!isA && R.contains j) then Rule.no else p j
  else
    if (isA && L.contains j) then Rule.no else q j

def probe (L R : List Nat) (f : Probe) : Rule :=
  Rule.any [0,1,2,3,4,5,6,7] fun j =>
    (freeAt L R j f.m f.plus f.leftA).meet
    (freeAt L R (j+1) f.n f.plus (!f.leftA))

def probes (L R : List Nat) (fs : List Probe) : Rule :=
  Rule.all fs (probe L R)

/-- For a horizontal arm we may exchange A and B so A>B.
    At each of its retained marks either A>0 or B<0.
    Bit i of the choice selects A>0 at the i-th retained mark.
    Empty or missing test lists impose no extra condition. -/
def horizontal (t : List Nat) (choices : List (List Probe)) : Rule :=
  Rule.any (List.range (2^t.length)) fun a =>
    let positions := t.zipIdx
    let L := (positions.filter fun ji => a.testBit ji.2).map Prod.fst
    let R := (positions.filter fun ji => !(a.testBit ji.2)).map Prod.fst
    probes L R (choices[a]?.getD [])

def arms (c : List (List (List Probe))) : Rule :=
  Rule.all marks.zipIdx fun ti =>
    (vertical ti.1).join (horizontal ti.1 (c[ti.2]?.getD []))

/-- Each selected probe is a necessary condition; the complete
    mirror test has both slopes, both sides, and all 81 pairs of roots. -/
def central : List Probe :=
  [⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨4,6,false,true⟩, ⟨4,6,true,true⟩, ⟨6,8,false,true⟩, ⟨2,4,false,true⟩, ⟨6,8,true,true⟩, ⟨2,4,true,true⟩, ⟨2,6,false,true⟩, ⟨2,6,true,true⟩, ⟨1,7,false,true⟩, ⟨1,7,true,true⟩, ⟨3,5,false,true⟩, ⟨3,5,true,true⟩, ⟨1,3,false,true⟩, ⟨5,7,false,true⟩, ⟨1,3,true,true⟩, ⟨5,7,true,true⟩, ⟨1,5,false,true⟩, ⟨1,5,true,true⟩, ⟨3,7,false,true⟩, ⟨3,7,true,true⟩, ⟨0,4,false,true⟩, ⟨0,4,true,true⟩, ⟨4,8,false,true⟩, ⟨4,8,true,true⟩, ⟨0,6,false,true⟩, ⟨0,6,true,true⟩, ⟨2,8,false,true⟩, ⟨2,8,true,true⟩, ⟨0,8,false,true⟩, ⟨0,8,true,true⟩, ⟨1,4,false,true⟩, ⟨1,4,true,true⟩, ⟨2,5,false,true⟩, ⟨2,5,true,true⟩, ⟨3,6,false,true⟩, ⟨3,6,true,true⟩, ⟨4,7,false,true⟩, ⟨4,7,true,true⟩, ⟨0,3,false,true⟩, ⟨0,3,true,true⟩, ⟨5,8,false,true⟩, ⟨5,8,true,true⟩, ⟨6,2,false,true⟩, ⟨6,2,true,true⟩, ⟨5,0,false,true⟩, ⟨5,0,true,true⟩, ⟨7,3,false,true⟩, ⟨7,3,true,true⟩, ⟨0,7,false,true⟩, ⟨0,7,true,true⟩, ⟨1,8,false,true⟩, ⟨1,8,true,true⟩]

def certificate : List (List (List Probe)) :=
  [-- T0
   [[⟨2,1,false,true⟩, ⟨3,5,true,false⟩, ⟨6,8,true,false⟩, ⟨5,7,true,true⟩, ⟨3,6,true,true⟩, ⟨1,4,false,true⟩],
    [⟨2,4,false,true⟩, ⟨1,3,false,true⟩, ⟨6,8,true,false⟩, ⟨5,7,true,true⟩, ⟨3,5,true,false⟩, ⟨2,6,true,true⟩, ⟨0,0,false,false⟩, ⟨1,7,false,true⟩],
    [⟨5,4,false,true⟩, ⟨4,7,false,false⟩, ⟨0,2,false,true⟩, ⟨5,7,false,true⟩, ⟨0,3,false,false⟩, ⟨0,8,true,true⟩],
    [⟨3,2,false,true⟩, ⟨4,7,false,false⟩, ⟨5,4,false,true⟩, ⟨5,7,false,true⟩, ⟨0,8,true,true⟩],
    [⟨3,2,true,false⟩, ⟨4,7,true,true⟩, ⟨5,4,true,false⟩, ⟨5,8,true,false⟩, ⟨5,7,false,false⟩, ⟨6,1,false,true⟩, ⟨0,0,false,true⟩],
    [⟨5,4,true,false⟩, ⟨4,7,true,true⟩, ⟨1,3,false,true⟩, ⟨0,3,true,true⟩, ⟨5,8,true,false⟩, ⟨5,7,false,false⟩, ⟨0,2,true,false⟩, ⟨6,0,false,true⟩, ⟨1,7,false,true⟩],
    [⟨1,4,true,false⟩, ⟨6,5,false,true⟩, ⟨5,4,true,false⟩, ⟨5,7,false,false⟩, ⟨0,0,true,false⟩, ⟨0,2,false,true⟩, ⟨2,6,false,false⟩, ⟨0,0,true,true⟩, ⟨0,8,true,true⟩],
    [⟨3,5,false,true⟩, ⟨5,7,false,false⟩, ⟨6,2,false,true⟩, ⟨3,6,false,false⟩, ⟨0,2,true,true⟩, ⟨1,4,true,false⟩, ⟨3,7,true,true⟩],
    [⟨3,5,true,false⟩, ⟨5,7,true,true⟩, ⟨6,2,true,false⟩, ⟨3,6,true,true⟩, ⟨0,2,false,false⟩, ⟨1,4,false,true⟩, ⟨3,7,false,false⟩],
    [⟨1,4,false,true⟩, ⟨6,5,true,false⟩, ⟨5,4,false,true⟩, ⟨5,7,true,true⟩, ⟨0,0,false,true⟩, ⟨0,2,true,false⟩, ⟨2,6,true,true⟩, ⟨0,0,false,false⟩, ⟨0,8,false,false⟩],
    [⟨5,4,false,true⟩, ⟨4,7,false,false⟩, ⟨1,3,true,false⟩, ⟨0,3,false,false⟩, ⟨5,8,false,true⟩, ⟨5,7,true,true⟩, ⟨0,2,false,true⟩, ⟨6,0,true,false⟩, ⟨1,7,true,false⟩],
    [⟨3,2,false,true⟩, ⟨4,7,false,false⟩, ⟨5,4,false,true⟩, ⟨5,8,false,true⟩, ⟨5,7,true,true⟩, ⟨6,1,true,false⟩, ⟨0,0,true,false⟩],
    [⟨3,2,true,false⟩, ⟨4,7,true,true⟩, ⟨5,4,true,false⟩, ⟨5,7,true,false⟩, ⟨0,8,false,false⟩],
    [⟨5,4,true,false⟩, ⟨4,7,true,true⟩, ⟨0,2,true,false⟩, ⟨5,7,true,false⟩, ⟨0,3,true,true⟩, ⟨0,8,false,false⟩],
    [⟨2,4,true,false⟩, ⟨1,3,true,false⟩, ⟨6,8,false,true⟩, ⟨5,7,false,false⟩, ⟨3,5,false,true⟩, ⟨2,6,false,false⟩, ⟨0,0,true,true⟩, ⟨1,7,true,false⟩],
    [⟨2,1,true,false⟩, ⟨3,5,false,true⟩, ⟨6,8,false,true⟩, ⟨5,7,false,false⟩, ⟨3,6,false,false⟩, ⟨1,4,true,false⟩]],
   -- T1
   [[⟨2,5,false,false⟩, ⟨3,6,true,true⟩, ⟨6,8,true,false⟩],
    [⟨2,5,false,false⟩, ⟨6,4,false,true⟩, ⟨4,7,false,true⟩, ⟨3,6,true,true⟩],
    [⟨5,3,false,true⟩, ⟨5,7,false,true⟩, ⟨1,5,true,true⟩],
    [⟨5,3,false,true⟩, ⟨5,7,false,true⟩],
    [⟨5,3,true,false⟩, ⟨2,6,false,false⟩, ⟨4,7,false,true⟩],
    [⟨2,6,false,false⟩, ⟨3,5,true,true⟩, ⟨4,7,false,true⟩],
    [⟨6,5,false,true⟩, ⟨2,5,true,true⟩, ⟨3,5,false,false⟩],
    [⟨6,5,false,true⟩, ⟨4,3,false,true⟩],
    [⟨6,5,true,false⟩, ⟨4,3,true,false⟩],
    [⟨6,5,true,false⟩, ⟨2,5,false,false⟩, ⟨3,5,true,true⟩],
    [⟨2,6,true,true⟩, ⟨3,5,false,false⟩, ⟨4,7,true,false⟩],
    [⟨5,3,false,true⟩, ⟨2,6,true,true⟩, ⟨4,7,true,false⟩],
    [⟨5,3,true,false⟩, ⟨5,7,true,false⟩],
    [⟨5,3,true,false⟩, ⟨5,7,true,false⟩, ⟨1,5,false,false⟩],
    [⟨2,5,true,true⟩, ⟨6,4,true,false⟩, ⟨4,7,true,false⟩, ⟨3,6,false,false⟩],
    [⟨2,5,true,true⟩, ⟨3,6,false,false⟩, ⟨6,8,false,true⟩]],
   -- T2
   [[⟨7,6,true,false⟩, ⟨0,2,false,true⟩, ⟨1,3,false,false⟩, ⟨0,4,true,true⟩],
    [⟨3,2,false,true⟩, ⟨7,6,true,false⟩, ⟨1,3,false,false⟩, ⟨0,4,true,true⟩, ⟨0,0,false,false⟩],
    [⟨1,4,false,false⟩, ⟨5,7,false,true⟩, ⟨0,3,false,true⟩, ⟨1,3,true,true⟩, ⟨7,2,true,false⟩, ⟨0,0,false,false⟩],
    [⟨5,7,false,true⟩, ⟨1,4,false,false⟩, ⟨1,3,false,true⟩, ⟨0,3,true,true⟩, ⟨0,0,false,false⟩],
    [⟨1,4,true,true⟩, ⟨6,8,true,false⟩, ⟨1,3,true,false⟩, ⟨4,8,true,true⟩, ⟨0,3,false,false⟩, ⟨0,0,true,true⟩],
    [⟨1,4,true,true⟩, ⟨5,7,false,true⟩, ⟨4,8,true,true⟩, ⟨1,3,false,false⟩, ⟨0,3,true,false⟩, ⟨5,8,true,false⟩, ⟨6,2,false,true⟩, ⟨1,7,false,true⟩],
    [⟨3,2,true,false⟩, ⟨5,7,false,true⟩, ⟨1,3,true,true⟩, ⟨0,4,false,false⟩, ⟨6,8,true,false⟩, ⟨4,7,false,false⟩, ⟨0,0,true,true⟩],
    [⟨5,7,false,true⟩, ⟨0,2,true,false⟩, ⟨1,3,true,true⟩, ⟨0,4,false,false⟩, ⟨4,7,false,false⟩, ⟨1,7,false,true⟩],
    [⟨5,7,true,false⟩, ⟨0,2,false,true⟩, ⟨1,3,false,false⟩, ⟨0,4,true,true⟩, ⟨4,7,true,true⟩, ⟨1,7,true,false⟩],
    [⟨3,2,false,true⟩, ⟨5,7,true,false⟩, ⟨1,3,false,false⟩, ⟨0,4,true,true⟩, ⟨6,8,false,true⟩, ⟨4,7,true,true⟩, ⟨0,0,false,false⟩],
    [⟨1,4,false,false⟩, ⟨5,7,true,false⟩, ⟨4,8,false,false⟩, ⟨1,3,true,true⟩, ⟨0,3,false,true⟩, ⟨5,8,false,true⟩, ⟨6,2,true,false⟩, ⟨1,7,true,false⟩],
    [⟨1,4,false,false⟩, ⟨6,8,false,true⟩, ⟨1,3,false,true⟩, ⟨4,8,false,false⟩, ⟨0,3,true,true⟩, ⟨0,0,false,false⟩],
    [⟨5,7,true,false⟩, ⟨1,4,true,true⟩, ⟨1,3,true,false⟩, ⟨0,3,false,false⟩, ⟨0,0,true,true⟩],
    [⟨1,4,true,true⟩, ⟨5,7,true,false⟩, ⟨0,3,true,false⟩, ⟨1,3,false,false⟩, ⟨7,2,false,true⟩, ⟨0,0,true,true⟩],
    [⟨3,2,true,false⟩, ⟨7,6,false,true⟩, ⟨1,3,true,true⟩, ⟨0,4,false,false⟩, ⟨0,0,true,true⟩],
    [⟨7,6,false,true⟩, ⟨0,2,true,false⟩, ⟨1,3,true,true⟩, ⟨0,4,false,false⟩]],
   -- T3
   [[⟨0,3,false,false⟩, ⟨0,2,false,true⟩, ⟨4,6,true,false⟩, ⟨4,7,true,true⟩, ⟨0,6,false,false⟩, ⟨2,5,false,true⟩],
    [⟨3,1,false,true⟩, ⟨6,5,false,true⟩, ⟨2,5,false,true⟩, ⟨1,3,false,false⟩, ⟨3,7,true,true⟩],
    [⟨0,4,false,false⟩, ⟨6,5,false,true⟩, ⟨1,3,true,true⟩, ⟨0,3,false,true⟩, ⟨0,7,true,true⟩],
    [⟨1,4,false,false⟩, ⟨6,5,false,true⟩, ⟨2,1,false,true⟩, ⟨0,7,true,true⟩],
    [⟨1,4,true,true⟩, ⟨6,5,true,false⟩, ⟨2,1,true,false⟩, ⟨0,7,false,false⟩],
    [⟨0,4,true,true⟩, ⟨6,5,true,false⟩, ⟨1,3,false,false⟩, ⟨0,3,true,false⟩, ⟨0,7,false,false⟩],
    [⟨3,1,true,false⟩, ⟨6,5,true,false⟩, ⟨2,5,true,false⟩, ⟨1,3,true,true⟩, ⟨3,7,false,false⟩],
    [⟨0,3,true,true⟩, ⟨0,2,true,false⟩, ⟨4,6,false,true⟩, ⟨4,7,false,false⟩, ⟨0,6,true,true⟩, ⟨2,5,true,false⟩]],
   -- T4
   [[⟨4,7,true,true⟩, ⟨5,7,true,false⟩, ⟨0,0,false,false⟩],
    [⟨3,6,false,false⟩, ⟨6,5,false,true⟩, ⟨0,7,true,true⟩],
    [⟨3,7,true,true⟩, ⟨4,7,true,false⟩, ⟨2,5,false,true⟩, ⟨0,0,false,false⟩],
    [⟨4,6,false,false⟩, ⟨5,7,false,true⟩, ⟨5,8,false,false⟩],
    [⟨4,6,true,true⟩, ⟨5,7,true,false⟩, ⟨5,8,true,true⟩],
    [⟨3,7,false,false⟩, ⟨4,7,false,true⟩, ⟨2,5,true,false⟩, ⟨0,0,true,true⟩],
    [⟨3,6,true,true⟩, ⟨6,5,true,false⟩, ⟨0,7,false,false⟩],
    [⟨4,7,false,false⟩, ⟨5,7,false,true⟩, ⟨0,0,true,true⟩]],
   -- T5
   [[⟨1,3,false,true⟩, ⟨2,4,false,false⟩, ⟨0,0,false,false⟩],
    [⟨4,3,false,true⟩, ⟨2,4,false,false⟩],
    [⟨2,5,false,false⟩, ⟨1,4,false,true⟩, ⟨2,4,true,true⟩, ⟨0,0,false,false⟩, ⟨7,3,true,false⟩],
    [⟨2,4,false,true⟩, ⟨2,5,false,false⟩],
    [⟨2,4,true,false⟩, ⟨2,5,true,true⟩],
    [⟨2,5,true,true⟩, ⟨1,4,true,false⟩, ⟨2,4,false,false⟩, ⟨0,0,true,true⟩, ⟨7,3,false,true⟩],
    [⟨4,3,true,false⟩, ⟨2,4,true,true⟩],
    [⟨1,3,true,false⟩, ⟨2,4,true,true⟩, ⟨0,0,true,true⟩]],
   -- T6
   [[⟨1,4,false,false⟩, ⟨5,7,true,false⟩, ⟨0,3,false,true⟩, ⟨3,6,false,true⟩],
    [⟨2,4,false,false⟩, ⟨4,6,false,true⟩, ⟨0,3,false,true⟩, ⟨5,7,true,false⟩],
    [⟨1,5,false,false⟩, ⟨7,6,false,true⟩, ⟨2,4,true,true⟩, ⟨0,3,false,true⟩],
    [⟨5,4,false,true⟩, ⟨2,5,false,false⟩, ⟨7,6,false,true⟩, ⟨3,2,false,true⟩],
    [⟨5,4,true,false⟩, ⟨2,5,true,true⟩, ⟨7,6,true,false⟩, ⟨3,2,true,false⟩],
    [⟨1,5,true,true⟩, ⟨7,6,true,false⟩, ⟨2,4,false,false⟩, ⟨0,3,true,false⟩],
    [⟨2,4,true,true⟩, ⟨4,6,true,false⟩, ⟨0,3,true,false⟩, ⟨5,7,false,true⟩],
    [⟨1,4,true,true⟩, ⟨5,7,false,true⟩, ⟨0,3,true,false⟩, ⟨3,6,true,false⟩]],
   -- T7
   [[⟨5,8,true,true⟩, ⟨3,6,false,true⟩],
    [⟨4,7,false,false⟩, ⟨5,7,true,true⟩],
    [⟨4,8,true,true⟩, ⟨3,6,false,true⟩],
    [⟨7,5,false,true⟩, ⟨0,6,false,true⟩],
    [⟨7,5,true,false⟩, ⟨0,6,true,false⟩],
    [⟨4,8,false,false⟩, ⟨3,6,true,false⟩],
    [⟨4,7,true,true⟩, ⟨5,7,false,false⟩],
    [⟨5,8,false,false⟩, ⟨3,6,true,false⟩]]]

/-- The necessary finite conditions of the eight-arm obstruction. -/
def admissible : Rule :=
  ((budget marks 2).meet (probes [] [] central)).meet (arms certificate)

theorem no_table : admissible.table = 0 := by decide +kernel

theorem no_eight_mixed (assignment : Nat) (h : assignment < 2^18) :
    admissible.holds assignment = false := by
  rw [← admissible.sound assignment h, no_table, Nat.zero_testBit]


/- The following lemmas remove the selected probe lists from the conclusion:
   any model satisfying ALL two-root tests would satisfy the checked subset. -/
theorem Rule.all_iff {α : Type} (l : List α) (f : α → Rule) (x : Nat) :
    (Rule.all l f).holds x = true ↔ ∀ a ∈ l, (f a).holds x = true := by
  induction l with
  | nil => simp [Rule.all, Rule.yes]
  | cons a l ih =>
    change ((f a).holds x && (Rule.all l f).holds x) = true ↔ _
    simp only [Bool.and_eq_true, ih, List.forall_mem_cons]

theorem Rule.any_iff {α : Type} (l : List α) (f : α → Rule) (x : Nat) :
    (Rule.any l f).holds x = true ↔ ∃ a ∈ l, (f a).holds x = true := by
  induction l with
  | nil => simp [Rule.any, Rule.no]
  | cons a l ih =>
    change ((f a).holds x || (Rule.any l f).holds x) = true ↔ _
    simp [ih, List.mem_cons, or_and_right, exists_or]

theorem budget_of_length (ts : List (List Nat)) (x n : Nat)
    (h : (ts.filter fun t => !(vertical t).holds x).length ≤ n) :
    (budget ts n).holds x = true := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    cases n with
    | zero =>
      change ((vertical t).holds x && (budget ts 0).holds x) = true
      cases e : (vertical t).holds x
      · simp [e] at h
      · simp only [Bool.true_and]
        apply ih
        simpa [List.filter_cons, e] using h
    | succ n =>
      change (((vertical t).holds x && (budget ts (n+1)).holds x) ||
              (budget ts n).holds x) = true
      rw [Bool.or_eq_true]
      cases e : (vertical t).holds x
      · right
        apply ih
        simpa [List.filter_cons, e] using h
      · left
        simp only [Bool.true_and]
        apply ih
        simpa [List.filter_cons, e] using h

def inRange (f : Probe) : Bool := decide (f.m < 9) && decide (f.n < 9)
theorem central_valid : central.all inRange = true := by decide +kernel
theorem cert_valid :
    certificate.all (fun t => t.all (fun row => row.all inRange)) = true := by
  decide +kernel

theorem all_getD {α : Type} {l : List (List α)} {f : α → Bool} (i : Nat)
    (h : l.all (fun row => row.all f) = true) :
    (l[i]?.getD []).all f = true := by
  cases e : l[i]? with
  | none => rfl
  | some b => exact List.all_eq_true.mp h _ (List.mem_of_getElem? e)

/-- Both mirror sides, both slopes, every pair of roots 0,...,8. -/
def allProbes (x : Nat) (L R : List Nat) : Prop :=
  ∀ f : Probe, f.m < 9 → f.n < 9 → (probe L R f).holds x = true

theorem selected {x : Nat} {L R : List Nat} {fs : List Probe}
    (h : allProbes x L R) (v : fs.all inRange = true) :
    (probes L R fs).holds x = true := by
  apply (Rule.all_iff _ _ _).mpr
  intro f hf
  have h' := List.all_eq_true.mp v f hf
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h f h'.1 h'.2

def horizontalTests (x : Nat) (t : List Nat) : Prop :=
  ∃ a < 2^t.length,
    allProbes x ((t.zipIdx.filter fun ji => a.testBit ji.2).map Prod.fst)
      ((t.zipIdx.filter fun ji => !(a.testBit ji.2)).map Prod.fst)

theorem selected_horizontal {x : Nat} {t : List Nat}
    (h : horizontalTests x t) (i : Nat) :
    (horizontal t (certificate[i]?.getD [])).holds x = true := by
  obtain ⟨a,ha,hall⟩ := h
  apply (Rule.any_iff _ _ _).mpr
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  exact selected hall (all_getD a (all_getD i cert_valid))

theorem no_sign_table (x : Nat) (hx : x < 2^18)
    (hc : allProbes x [] [])
    (hb : (marks.filter fun t => !(vertical t).holds x).length ≤ 2)
    (ha : ∀ t ∈ marks, (vertical t).holds x = true ∨ horizontalTests x t) :
    False := by
  have no := no_eight_mixed x hx
  have base := selected hc central_valid
  have count := budget_of_length _ _ _ hb
  have active : (arms certificate).holds x = true := by
    apply (Rule.all_iff _ _ _).mpr
    rintro ⟨t,i⟩ hti
    have ht : t ∈ marks := by
      rw [(List.mem_zipIdx hti).2.2]
      exact List.getElem_mem _
    change ((vertical t).holds x ||
             (horizontal t (certificate[i]?.getD [])).holds x) = true
    rw [Bool.or_eq_true]
    exact (ha t ht).imp_right (fun h => selected_horizontal h i)
  change (((budget marks 2).holds x && (probes [] [] central).holds x) &&
           (arms certificate).holds x) = false at no
  rw [count, base, active] at no
  contradiction

/-! The public statement below uses two independent 9-bit masks, without
    the truth-table DSL, the probe certificate, or a selected test list. -/

def pack (P Q : Nat) : Nat := 2^9 * Q + P

theorem p_pack {P : Nat} (Q : Nat) (hp : P < 2^9) {j : Nat} (hj : j < 9) :
    (p j).holds (pack P Q) = P.testBit j := by
  change (2^9 * Q + P).testBit j = _
  simp only [Nat.testBit_two_pow_mul_add Q hp, hj, ite_true]

theorem q_pack {P : Nat} (Q : Nat) (hp : P < 2^9) (j : Nat) :
    (q j).holds (pack P Q) = Q.testBit j := by
  change (2^9 * Q + P).testBit (9+j) = _
  rw [Nat.testBit_two_pow_mul_add Q hp, ite_eq_right (by omega)]
  simp

def verticalFit (P Q : Nat) (t : List Nat) : Bool :=
  t.any fun m => [true,false].any fun up =>
    t.all fun j =>
      if j == m then true
      else if decide (j < m) == up then !(P.testBit j) else !(Q.testBit j)

def permitted (P Q : Nat) (L R : List Nat) (j root : Nat) (up useA : Bool) : Bool :=
  if j == root then false
  else if decide (j < root) == up then
    if (!useA && R.contains j) then false else P.testBit j
  else
    if (useA && L.contains j) then false else Q.testBit j

/-- Each probe must have a surviving neighboring pair of anchor projections. -/
def survives (P Q : Nat) (L R : List Nat) : Prop :=
  ∀ m < 9, ∀ n < 9, ∀ up leftA : Bool, ∃ j < 8,
    permitted P Q L R j m up leftA = true ∧
    permitted P Q L R (j+1) n up (!leftA) = true

def canBeHorizontal (P Q : Nat) (t : List Nat) : Prop :=
  ∃ a < 2^t.length,
    survives P Q ((t.zipIdx.filter fun ji => a.testBit ji.2).map Prod.fst)
      ((t.zipIdx.filter fun ji => !(a.testBit ji.2)).map Prod.fst)

theorem permitted_eq {P : Nat} (Q : Nat) (hp : P < 2^9) (L R : List Nat)
    {j : Nat} (hj : j < 9) (root : Nat) (up useA : Bool) :
    (freeAt L R j root up useA).holds (pack P Q) =
    permitted P Q L R j root up useA := by
  unfold freeAt permitted
  split
  · rfl
  · split <;> split <;> first | rfl | exact p_pack Q hp hj | exact q_pack Q hp j

theorem survives_probes {P Q : Nat} (hp : P < 2^9) {L R : List Nat}
    (h : survives P Q L R) : allProbes (pack P Q) L R := by
  rintro ⟨m,n,up,leftA⟩ hm hn
  obtain ⟨j,hj,h₁,h₂⟩ := h m hm n hn up leftA
  apply (Rule.any_iff _ _ _).mpr
  refine ⟨j, show j ∈ List.range 8 from List.mem_range.mpr hj, ?_⟩
  change ((freeAt L R j m up leftA).holds (pack P Q) &&
          (freeAt L R (j+1) n up (!leftA)).holds (pack P Q)) = true
  rw [permitted_eq Q hp L R (show j < 9 by omega),
      permitted_eq Q hp L R (show j+1 < 9 by omega), h₁, h₂]
  rfl

theorem vertical_eq {P : Nat} (Q : Nat) (hp : P < 2^9)
    (t : List Nat) (ht : t ∈ marks) :
    (vertical t).holds (pack P Q) = verticalFit P Q t := by
  have all_lt : marks.all (fun v => v.all (fun i => decide (i < 9))) = true := by
    decide +kernel
  have lt := List.all_eq_true.mp all_lt t ht
  apply Bool.eq_iff_iff.mpr
  simp only [vertical, verticalFit, Rule.any_iff, Rule.all_iff,
    List.any_eq_true, List.all_eq_true]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  apply exists_congr
  intro up
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hj' : j < 9 := of_decide_eq_true (List.all_eq_true.mp lt j hj)
  split
  · rfl
  · split
    · simp only [Rule.neg, p_pack Q hp hj']
    · simp only [Rule.neg, q_pack Q hp j]

/-- Eight-arm sign obstruction in its ordinary finite formulation.
    P[j] means every vertical witness at j is nonnegative;
    Q[j] means every vertical witness at j is nonpositive. -/
theorem eight_mixed (P Q : Nat) (hp : P < 512) (hq : Q < 512)
    (hc : survives P Q [] [])
    (hb : (marks.filter fun t => !(verticalFit P Q t)).length ≤ 2)
    (ha : ∀ t ∈ marks, verticalFit P Q t = true ∨ canBeHorizontal P Q t) :
    False := by
  have h : pack P Q < 2^18 := by unfold pack; omega
  apply no_sign_table (pack P Q) h (survives_probes hp hc)
  · have eq : marks.filter (fun t => !(vertical t).holds (pack P Q)) =
        marks.filter (fun t => !(verticalFit P Q t)) := by
      apply List.filter_congr
      intro t ht
      rw [vertical_eq Q hp t ht]
    rwa [eq]
  · intro t ht
    rw [vertical_eq Q hp t ht]
    rcases ha t ht with v | ⟨a,ha',s⟩
    · exact Or.inl v
    · exact Or.inr ⟨a,ha',survives_probes hp s⟩


/-! ## Unencoded witnesses
W t j isA neg is a strict witness of the specified sign for a projection
at retained mark j of arm t. The last bit is true for a negative sign.
No finiteness, computability or disjointness of witnesses is assumed. -/
abbrev Witness := List Nat → Nat → Bool → Bool → Prop
abbrev Choice := List Nat → Bool

def supported (W : Witness) (j : Nat) (isA neg : Bool) : Prop :=
  ∃ t ∈ marks, j ∈ t ∧ W t j isA neg

/-- A negative root sign is precisely (j < m) == up away from j=m. -/
def freeWitness (W : Witness) (j m : Nat) (up isA : Bool) : Prop :=
  j ≠ m ∧ ¬supported W j isA (decide (j < m) == up)

def hitsEveryProbe (W : Witness) : Prop :=
  ∀ m < 9, ∀ n < 9, ∀ up leftA : Bool, ∃ j < 8,
    freeWitness W j m up leftA ∧ freeWitness W (j+1) n up (!leftA)

/-- For an increasing nonzero affine projection, for each j < k,
    either the j-value is negative or the k-value positive.
    A decreasing projection has the reverse condition. A nonzero
    constant satisfies either condition. -/
def crossing (W : Witness) (t : List Nat) (up : Bool) : Prop :=
  ∀ j ∈ t, ∀ k ∈ t, j < k →
    (∀ c, W t j c up) ∨ (∀ c, W t k c (!up))

/-- Right-going motion has A > B, hence A positive or B negative.
    For left-going motion exchange A and B. -/
def separated (W : Witness) (t : List Nat) (right : Bool) : Prop :=
  ∀ j ∈ t, W t j right false ∨ W t j (!right) true

/-- Coded truth table for an arbitrary predicate on a finite initial segment. -/
theorem encode (f : Nat → Prop) (n : Nat) :
    ∃ z < 2^n, ∀ j < n, z.testBit j = true ↔ f j := by
  induction n with
  | zero => exact ⟨0, by decide, by intro j h; omega⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih
    by_cases e : f n
    · refine ⟨2^n+z, by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      by_cases d : i = n
      · subst i
        simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz, e]
      · have hi' : i < n := by omega
        rw [Nat.testBit_two_pow_add_gt hi']
        exact h _ hi'
    · refine ⟨z, by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      by_cases d : i = n
      · subst i; simp [Nat.testBit_lt_two_pow hz, e]
      · exact h i (by omega)

theorem choosePivot (t : List Nat) (ht : t ≠ []) (N P : Nat → Prop)
    (ord : ∀ j ∈ t, ∀ k ∈ t, j < k → N j ∨ P k) :
    ∃ m ∈ t, ∀ j ∈ t, (j < m → N j) ∧ (m < j → P j) := by
  classical
  let f := t.filter fun j => decide (¬N j)
  by_cases e : f = []
  · refine ⟨t.max ht, List.max_mem ht, ?_⟩
    intro j hj
    have hmax : j ≤ t.max ht := List.le_max_of_mem hj
    have n : N j := by
      apply Classical.byContradiction; intro hn
      have hf : j ∈ f := List.mem_filter.mpr ⟨hj, decide_eq_true hn⟩
      rw [e] at hf
      contradiction
    exact ⟨fun _ => n, fun k => False.elim ((Nat.not_lt.mpr hmax) k)⟩
  · let m := f.min e
    have hfm : m ∈ f := List.min_mem e
    have hm := List.mem_filter.mp hfm
    refine ⟨m, hm.1, ?_⟩
    intro j hj
    constructor
    · intro hlt
      apply Classical.byContradiction; intro hn
      have hf : j ∈ f := List.mem_filter.mpr ⟨hj, decide_eq_true hn⟩
      have hle : m ≤ j := List.min_le_of_mem hf
      omega
    · intro hlt
      exact (ord m hm.1 j hj hlt).resolve_left (of_decide_eq_true hm.2)

def Enc (W : Witness) (z : Nat) (neg : Bool) : Prop :=
  ∀ j < 9, z.testBit j = true ↔ ¬(∀ c, supported W j c neg)

theorem mark_info {t : List Nat} (ht : t ∈ marks) :
    t ≠ [] ∧ ∀ j ∈ t, j < 9 := by
  have h : marks.all (fun t => !(t.isEmpty) && t.all (fun j => decide (j < 9))) =
      true := by decide +kernel
  have g := List.all_eq_true.mp h t ht
  simpa [List.all_eq_true] using g

theorem crossing_fit {P Q : Nat} {W : Witness} (hp : Enc W P true)
    (hq : Enc W Q false) {t : List Nat} (ht : t ∈ marks) {up : Bool}
    (h : crossing W t up) : verticalFit P Q t = true := by
  have tt := mark_info ht
  obtain ⟨m,hm,signs⟩ := choosePivot t tt.1 (fun j => ∀ c, W t j c up)
    (fun j => ∀ c, W t j c (!up)) h
  apply List.any_eq_true.mpr
  refine ⟨m,hm,List.any_eq_true.mpr ⟨up, by cases up <;> simp, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro j hj
  have hj9 := tt.2 j hj
  have neg : (∀ c, W t j c true) → P.testBit j = false := by
    intro w
    exact Bool.eq_false_iff.mpr fun b =>
      (hp j hj9).mp b (fun c => ⟨t,ht,hj,w c⟩)
  have pos : (∀ c, W t j c false) → Q.testBit j = false := by
    intro w
    exact Bool.eq_false_iff.mpr fun b =>
      (hq j hj9).mp b (fun c => ⟨t,ht,hj,w c⟩)
  rcases Nat.lt_trichotomy j m with l | e | r
  · have w := (signs j hj).1 l
    cases up
    · simp [Nat.ne_of_lt l,l,pos w]
    · simp [Nat.ne_of_lt l,l,neg w]
  · subst j; simp
  · have w := (signs j hj).2 r
    cases up
    · simp [Nat.ne_of_gt r,Nat.not_lt.mpr (Nat.le_of_lt r),neg w]
    · simp [Nat.ne_of_gt r,Nat.not_lt.mpr (Nat.le_of_lt r),pos w]

theorem free_permits {P Q : Nat} {W : Witness} (hp : Enc W P true)
    (hq : Enc W Q false) (s : Bool) {L R : List Nat}
    (hL : ∀ j ∈ L, supported W j s false)
    (hR : ∀ j ∈ R, supported W j (!s) true)
    {j m : Nat} (hj : j < 9) {up c : Bool}
    (hf : freeWitness W j m up (if c then s else !s)) :
    permitted P Q L R j m up c = true := by
  have h := hf.2
  have e : (j == m) = false := by simp [hf.1]
  unfold permitted
  rw [e]
  simp only [Bool.false_eq_true, ite_false]
  cases hn : (decide (j < m) == up)
  · rw [hn] at h
    have hqj := (hq j hj).mpr (fun w => h (w _))
    have ex : (c && L.contains j) = false := by
      apply Bool.eq_false_iff.mpr
      intro h'
      have g := (Bool.and_eq_true _ _).mp h'
      rw [g.1] at h
      exact h (hL j (List.contains_iff_mem.mp g.2))
    rw [ex, hqj]; rfl
  · rw [hn] at h
    have hpj := (hp j hj).mpr (fun w => h (w _))
    have ex : (!c && R.contains j) = false := by
      apply Bool.eq_false_iff.mpr
      intro h'
      have g := (Bool.and_eq_true _ _).mp h'
      have hc : c = false := by simpa using g.1
      rw [hc] at h
      exact h (hR j (List.contains_iff_mem.mp g.2))
    rw [ex, hpj]; rfl

theorem probes_from_hits {P Q : Nat} {W : Witness} (hp : Enc W P true)
    (hq : Enc W Q false) (hits : hitsEveryProbe W)
    (s : Bool) {L R : List Nat}
    (hL : ∀ j ∈ L, supported W j s false)
    (hR : ∀ j ∈ R, supported W j (!s) true) : survives P Q L R := by
  intro m hm n hn up left
  obtain ⟨j,hj,h₁,h₂⟩ := hits m hm n hn up (if left then s else !s)
  refine ⟨j,hj,free_permits hp hq s hL hR (by omega) h₁,?_⟩
  apply free_permits hp hq s hL hR (by omega)
  have eq : (if !left then s else !s) = !(if left then s else !s) := by
    cases left <;> cases s <;> rfl
  rw [eq]
  exact h₂

theorem separated_fit {P Q : Nat} {W : Witness} (hp : Enc W P true)
    (hq : Enc W Q false) (hits : hitsEveryProbe W) {t : List Nat}
    (ht : t ∈ marks) {s : Bool} (h : separated W t s) : canBeHorizontal P Q t := by
  obtain ⟨a,ha,hbits⟩ := encode (fun i => W t (t[i]?.getD 0) s false) t.length
  refine ⟨a,ha,probes_from_hits hp hq hits s ?_ ?_⟩
  · intro j hj
    obtain ⟨⟨u,i⟩,hu,he⟩ := List.mem_map.mp hj
    have hpair := List.mem_filter.mp hu
    obtain ⟨_,hi,eq⟩ := List.mem_zipIdx hpair.1
    simp only [Nat.zero_add,Nat.sub_zero] at hi eq
    change u = j at he
    subst j
    rw [eq]
    have w := (hbits i hi).mp hpair.2
    rw [List.getElem?_eq_getElem hi] at w
    exact ⟨t,ht,List.getElem_mem _,w⟩
  · intro j hj
    obtain ⟨⟨u,i⟩,hu,he⟩ := List.mem_map.mp hj
    have hpair := List.mem_filter.mp hu
    obtain ⟨_,hi,eq⟩ := List.mem_zipIdx hpair.1
    simp only [Nat.zero_add,Nat.sub_zero] at hi eq
    change u = j at he
    subst j
    rw [eq]
    have w : ¬ W t t[i] s false := by
      intro z
      have off : a.testBit i = false := by simpa using hpair.2
      have bit := hbits i hi
      rw [List.getElem?_eq_getElem hi, off] at bit
      exact Bool.false_ne_true (bit.mpr z)
    exact ⟨t,ht,List.getElem_mem _, (h _ (List.getElem_mem hi)).resolve_left w⟩

theorem opposed_bound (P Q : Nat) (dir : Choice)
    (opp : ∀ t ∈ marks, ∀ u ∈ marks, t ≠ u →
      verticalFit P Q t = false → verticalFit P Q u = false → dir t ≠ dir u) :
    (marks.filter fun t => !(verticalFit P Q t)).length ≤ 2 := by
  let bad := marks.filter fun t => !(verticalFit P Q t)
  have md : marks.Nodup := by decide +kernel
  have bd : bad.Nodup := md.sublist List.filter_sublist
  have uniq : (bad.map dir).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ bd
    intro t u ht hu hne
    have pt := List.mem_filter.mp ht
    have pu := List.mem_filter.mp hu
    apply opp t pt.1 u pu.1 hne
    · simpa using pt.2
    · simpa using pu.2
  have sub : bad.map dir ⊆ [true,false] := by
    intro b _
    cases b <;> simp
  have z := uniq.length_le_of_subset sub
  simpa [bad] using z

/-- A sign-level version, with no masks or indices for choice tables.
    H distinguishes horizontal from vertical motion. The Boolean d(t)
    indicates rightward motion for horizontal t and increasing slope
    for vertical t. -/
theorem eight_mixed_witnesses (W : Witness) (H d : Choice)
    (vert : ∀ t ∈ marks, H t = false → crossing W t (d t))
    (hor : ∀ t ∈ marks, H t = true → separated W t (d t))
    (opp : ∀ t ∈ marks, ∀ u ∈ marks, t ≠ u →
      H t = true → H u = true → d t ≠ d u)
    (hits : hitsEveryProbe W) : False := by
  obtain ⟨P,pb,hp⟩ := encode (fun j => ¬∀ c, supported W j c true) 9
  obtain ⟨Q,qb,hq⟩ := encode (fun j => ¬∀ c, supported W j c false) 9
  have ec : Enc W P true := hp
  have ed : Enc W Q false := hq
  have need (t) (ht : t ∈ marks) (hf : verticalFit P Q t = false) :
      H t = true := by
    cases h : H t
    · have v := crossing_fit ec ed ht (vert t ht h)
      rw [hf] at v
      contradiction
    · rfl
  apply eight_mixed P Q pb qb
  · exact probes_from_hits ec ed hits true (by simp) (by simp)
  · apply opposed_bound P Q d
    intro t ht u hu hne ht' hu'
    exact opp t ht u hu hne (need t ht ht') (need u hu hu')
  · intro t ht
    cases e : verticalFit P Q t
    · exact Or.inr (separated_fit ec ed hits ht (hor t ht (need t ht e)))
    · exact Or.inl rfl


/-! ## Ordered projection bridge
The same increasing map advances the two projected coordinates of an arm.
For real affine motions it is translation by the common slope, but the
conclusion only needs strict order preservation. -/

theorem adjacent_marks {t u : List Nat} (ht : t ∈ marks) (hu : u ∈ marks)
    (hne : t ≠ u) : ∃ i ∈ t, ∃ j ∈ u, i+1 = j ∨ j+1 = i := by
  have a : marks.all (fun t => marks.all (fun u => t == u ||
    t.any fun i => u.any fun j => i+1 == j || j+1 == i)) = true := by decide +kernel
  have e := List.all_eq_true.mp (List.all_eq_true.mp a t ht) u hu
  simpa [List.any_eq_true, hne] using e

section
variable {α : Type} [LT α]

structure Arm (α : Type) where
  A : α
  B : α
  step : α → α

def iterate (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (iterate f a n)

def projected (g : Arm α) (j : Nat) (isA : Bool) : α :=
  iterate g.step (if isA then g.A else g.B) j

def geometricWitness (z : α) (motions : List Nat → Arm α) : Witness :=
  fun t j c neg =>
    if neg then projected (motions t) j c < z else z < projected (motions t) j c

def increasing (f : α → α) : Prop := ∀ a b, a < b → f a < f b

variable [Std.Trichotomous (fun a b : α => a < b)]
  [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)]

theorem split_strict {a b : α} (z : α) (h : a < b) : a < z ∨ z < b := by
  rcases Std.lt_trichotomy a z with az | az | za
  · exact .inl az
  · exact .inr (az ▸ h)
  · exact .inr (Std.lt_trans za h)

omit [Std.Trichotomous (fun a b : α => a < b)] [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)] in
theorem iter_order {f : α → α} (inc : increasing f) {a b : α} (h : a < b)
    (j : Nat) : iterate f a j < iterate f b j := by
  induction j with
  | zero => exact h
  | succ j ih => exact inc _ _ ih

omit [Std.Trichotomous (fun a b : α => a < b)] in
theorem iter_up {f : α → α} (inc : increasing f) {a : α}
    (h : a < f a) {j k : Nat} (lt : j < k) :
    iterate f a j < iterate f a k := by
  have step (n) : iterate f a n < iterate f a (n+1) := by
    induction n with
    | zero => exact h
    | succ n ih => exact inc _ _ ih
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : j = k
    · subst j; exact step k
    · exact Std.lt_trans (ih (by omega)) (step k)

omit [Std.Trichotomous (fun a b : α => a < b)] in
theorem iter_down {f : α → α} (inc : increasing f) {a : α}
    (h : f a < a) {j k : Nat} (lt : j < k) :
    iterate f a k < iterate f a j := by
  have step (n) : iterate f a (n+1) < iterate f a n := by
    induction n with
    | zero => exact h
    | succ n ih => exact inc _ _ ih
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : j = k
    · subst j; exact step k
    · exact Std.lt_trans (step k) (ih (by omega))

omit [Std.Trichotomous (fun a b : α => a < b)] [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)] [LT α] in
theorem iter_fixed {f : α → α} {a : α} (h : f a = a) (j : Nat) :
    iterate f a j = a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate, ih, h]

theorem vertical_motion {z : α} {g : List Nat → Arm α} {t : List Nat}
    (inc : increasing (g t).step) (eq : (g t).A = (g t).B)
    (nz : (g t).A = z → (g t).B = z → (g t).step z ≠ z) :
    ∃ d, crossing (geometricWitness z g) t d := by
  have proj (j : Nat) (c : Bool) :
      projected (g t) j c = iterate (g t).step (g t).A j := by
    cases c <;> simp [projected, eq]
  rcases Std.lt_trichotomy (g t).A ((g t).step (g t).A) with up | same | down
  · refine ⟨true,?_⟩
    intro j _ k _ lt
    rcases split_strict z (iter_up inc up lt) with a | b
    · left; intro c; simpa [geometricWitness,proj] using a
    · right; intro c; simpa [geometricWitness,proj] using b
  · have ne : (g t).A ≠ z := by
      intro h
      exact (nz h (eq.symm.trans h)) (by rw [←h]; exact same.symm)
    refine ⟨true,?_⟩
    intro j _ k _ _
    rcases Std.lt_trichotomy (g t).A z with neg | e | pos
    · left; intro c; simpa [geometricWitness,proj,iter_fixed same.symm] using neg
    · exact False.elim (ne e)
    · right; intro c; simpa [geometricWitness,proj,iter_fixed same.symm] using pos
  · refine ⟨false,?_⟩
    intro j _ k _ lt
    rcases split_strict z (iter_down inc down lt) with a | b
    · right; intro c; simpa [geometricWitness,proj] using a
    · left; intro c; simpa [geometricWitness,proj] using b

theorem horizontal_motion {z : α} {g : List Nat → Arm α} {t : List Nat}
    (inc : increasing (g t).step) (ne : (g t).A ≠ (g t).B) :
    ∃ d, separated (geometricWitness z g) t d ∧
      (if d then (g t).B < (g t).A else (g t).A < (g t).B) := by
  rcases Std.lt_trichotomy (g t).A (g t).B with l | eq | r
  · refine ⟨false,?_,l⟩
    intro j _
    exact (split_strict z (iter_order inc l j)).symm
  · exact False.elim (ne eq)
  · refine ⟨true,?_,r⟩
    intro j _
    exact (split_strict z (iter_order inc r j)).symm

/-- At adjacent retained stations in different arms, the horizontal
    velocities cannot be strictly of the same sign. -/
def adjacentRule (g : List Nat → Arm α) : Prop :=
  ∀ t ∈ marks, ∀ u ∈ marks, t ≠ u → ∀ i ∈ t, ∀ j ∈ u, i+1 = j ∨ j+1 = i →
    (¬ ((g t).B < (g t).A ∧ (g u).B < (g u).A)) ∧
    (¬ ((g t).A < (g t).B ∧ (g u).A < (g u).B))

theorem eight_mixed_ordered (z : α) (g : List Nat → Arm α)
    (inc : ∀ t ∈ marks, increasing (g t).step)
    (nz : ∀ t ∈ marks, (g t).A = z → (g t).B = z → (g t).step z ≠ z)
    (adj : adjacentRule g)
    (hits : hitsEveryProbe (geometricWitness z g)) : False := by
  classical
  let H : Choice := fun t => decide ((g t).A ≠ (g t).B)
  let W := geometricWitness z g
  have classify (t : List Nat) : ∃ d : Bool, t ∈ marks →
      (H t = false → crossing W t d) ∧ (H t = true →
        separated W t d ∧ (if d then (g t).B < (g t).A else (g t).A < (g t).B)) := by
    by_cases ht : t ∈ marks
    · by_cases e : (g t).A = (g t).B
      · obtain ⟨d,hd⟩ := vertical_motion (inc t ht) e (nz t ht)
        exact ⟨d,fun _ => ⟨fun _ => hd,by simp [H,e]⟩⟩
      · obtain ⟨d,hd⟩ := horizontal_motion (z:=z) (inc t ht) e
        exact ⟨d,fun _ => ⟨by simp [H,e],fun _ => hd⟩⟩
    · exact ⟨false,fun h => False.elim (ht h)⟩
  let d : Choice := fun t => Classical.choose (classify t)
  apply eight_mixed_witnesses W H d
  · exact fun t ht => (Classical.choose_spec (classify t) ht).1
  · exact fun t ht h => ((Classical.choose_spec (classify t) ht).2 h).1
  · intro t ht u hu hne th uh de
    obtain ⟨i,hi,j,hj,hij⟩ := adjacent_marks ht hu hne
    have bad := adj t ht u hu hne i hi j hj hij
    have dt := ((Classical.choose_spec (classify t) ht).2 th).2
    have du := ((Classical.choose_spec (classify u) hu).2 uh).2
    change (if d t then _ else _) at dt
    change (if d u then _ else _) at du
    rw [de] at dt
    cases e : d u
    · rw [e] at dt du
      exact bad.2 ⟨dt,du⟩
    · rw [e] at dt du
      exact bad.1 ⟨dt,du⟩
  · exact hits

variable [Add α] [OfNat α 0]

/-- Real motions are the special case where the step adds the angular
    coefficient to both projections. No field operations are needed. -/
def affine (A B h : List Nat → α) (t : List Nat) : Arm α :=
  ⟨A t, B t, fun x => x + h t⟩

theorem eight_mixed_affine (A B h : List Nat → α)
    (zero_add : ∀ x : α, 0 + x = x)
    (add_right : ∀ x y z : α, x < y → x+z < y+z)
    (nonzero : ∀ t ∈ marks, ¬(A t = 0 ∧ B t = 0 ∧ h t = 0))
    (adjacent : adjacentRule (affine A B h))
    (hit : hitsEveryProbe (geometricWitness 0 (affine A B h))) : False := by
  apply eight_mixed_ordered 0 (affine A B h) _ _ adjacent hit
  · exact fun t _ a b lt => add_right a b (h t) lt
  · intro t ht a b z
    change 0 + h t = 0 at z
    rw [zero_add] at z
    exact nonzero t ht ⟨a,b,z⟩

end


/-! ## Strict-distance geometry

The next interface can use squared distance instead of distance.
No topology library is needed: convergence is used only through
eventual strict inequalities and avoidance of an individual point.
-/
def Tail (P : Nat → Prop) : Prop := ∃ n, ∀ k, n ≤ k → P k

theorem Tail.pick {P : Nat → Prop} (h : Tail P) : ∃ k, P k := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn n (Nat.le_refl _)⟩

theorem Tail.both {P Q : Nat → Prop} (h : Tail P) (g : Tail Q) :
    Tail (fun k => P k ∧ Q k) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨max n m,fun k hk => ⟨hn k (by omega),hm k (by omega)⟩⟩

theorem Tail.map {P Q : Nat → Prop} (h : Tail P) (f : ∀ n, P n → Q n) : Tail Q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun k hk => f k (hn k hk)⟩

theorem tail_all {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ j < n, Tail (P j)) : Tail (fun k => ∀ j < n, P j k) := by
  induction n with
  | zero => exact ⟨0,fun _ _ j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n ih =>
    have before := ih (fun j hj => h j (by omega))
    have last := h n (Nat.lt_succ_self _)
    apply (before.both last).map
    intro k hk j hj
    by_cases e : j = n
    · subst j; exact hk.2
    · exact hk.1 _ (by omega)

theorem unbounded_hit {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ k, ∃ j < n, P j k) : ∃ j < n, ¬ Tail (fun k => ¬ P j k) := by
  apply Classical.byContradiction
  intro bad
  have t : ∀ j < n, Tail (fun k => ¬P j k) := by
    intro j hj
    apply Classical.byContradiction
    exact fun e => bad ⟨j,hj,e⟩
  obtain ⟨k,hk⟩ := (tail_all (P:=fun j k => ¬P j k) n t).pick
  obtain ⟨j,hj,p⟩ := h k
  exact hk j hj p

/-- Coordinates of the nine marks, the two baseline mirror windows,
    and the retained arm sequences. -/
structure PlaneData (X α : Type) where
  d : X → X → α
  unit : α
  C : X → Prop
  O : X → Prop
  K : Nat → X → Prop
  p : Nat → X
  mirror : Bool → Nat → X
  isWindow : (Nat → X) → Prop
  track : List Nat → Nat → Nat → X

section Metric
variable {X α : Type} [LT α]

def onSide (d r : α) (short : Bool) : Prop :=
  if short then d < r else r < d

/-- At most two points can have the prescribed distance to both centers.
    Written with no notion of cardinality or finite sets. -/
def twoCircles (G : PlaneData X α) : Prop :=
  ∀ a b : X, a ≠ b → ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
    (G.d x a = G.unit ∧ G.d x b = G.unit) →
    (G.d y a = G.unit ∧ G.d y b = G.unit) →
    (G.d z a = G.unit ∧ G.d z b = G.unit) → False

/-- The closed-cover hypotheses needed here; K j is a connected subset
    of C containing the j-th base mark and all its retained motions. -/
structure CoverLaws (G : PlaneData X α) : Prop where
  symm : ∀ x y, G.d x y = G.d y x
  base : ∀ j < 9, G.K j (G.p j)
  inside : ∀ j < 9, ∀ x, G.K j x → G.C x
  neighbor : ∀ i < 9, ∀ j < 9, i+1 = j ∨ j+1 = i → G.d (G.p i) (G.p j) = G.unit
  openUnit : ∀ x y, G.C x → G.O y → G.d x y ≠ G.unit
  noStraddle : ∀ j < 9, ∀ z x y, G.C z → G.K j x → G.K j y →
    G.d z x < G.unit → G.unit < G.d z y → False
  circles : twoCircles G
  cover : ∀ Y : Nat → X, G.isWindow Y → ∃ j < 8, G.C (Y j)

/-- Eventual signs given by a nonzero horizontal derivative.  A movement
    to the right makes the distance to the right neighbor short, and the
    one to the left neighbor long. A movement to the left reverses them. -/
structure HorizontalTraces (G : PlaneData X α) (g : List Nat → Arm α) : Prop where
  inside : ∀ t ∈ marks, ∀ i ∈ t, Tail fun n => G.K i (G.track t i n)
  approaches : ∀ t ∈ marks, ∀ i ∈ t, ∀ x, x ≠ G.p i →
    Tail fun n => G.track t i n ≠ x
  sides : ∀ t ∈ marks, ∀ i ∈ t, ∀ j < 9, i+1 = j ∨ j+1 = i → ∀ right : Bool,
    (if right then (g t).B < (g t).A else (g t).A < (g t).B) →
    Tail fun n => onSide (G.d (G.track t i n) (G.p j)) G.unit (decide (i < j) == right)

theorem oppose {G : PlaneData X α} (law : CoverLaws G)
    {j : Nat} (hj : j < 9) {z x y : X} (hz : G.C z) (hx : G.K j x) (hy : G.K j y)
    {s : Bool} (dx : onSide (G.d z x) G.unit s)
    (dy : onSide (G.d z y) G.unit (!s)) : False := by
  cases s
  · exact law.noStraddle _ hj _ _ _ hz hy hx dy dx
  · exact law.noStraddle _ hj _ _ _ hz hx hy dx dy

variable [Std.Irrefl (fun a b : α => a < b)]

theorem side_ne {a b : α} {s : Bool} (h : onSide a b s) : a ≠ b := by
  intro e
  subst b
  cases s <;> exact Std.lt_irrefl h

omit [Std.Irrefl (fun a b : α => a < b)] in
theorem three_witnesses {X : Type} {f : Nat → X} {o : X} {P : X → Prop}
    (h : Tail (fun n => P (f n)))
    (ne : ∀ a, P a → a ≠ o)
    (approach : ∀ a, a ≠ o → Tail fun n => f n ≠ a) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ P x ∧ P y ∧ P z := by
  obtain ⟨i,hi⟩ := h.pick
  have bi := approach _ (ne _ hi)
  obtain ⟨j,hj,hji⟩ := (h.both bi).pick
  have bj := approach _ (ne _ hj)
  obtain ⟨k,⟨hk,hki⟩,hkj⟩ := ((h.both bi).both bj).pick
  exact ⟨f i,f j,f k, Ne.symm hji, Ne.symm hki, Ne.symm hkj, hi,hj,hk⟩

theorem three_moved {G : PlaneData X α} {g : List Nat → Arm α}
    (law : CoverLaws G) (traces : HorizontalTraces G g)
    {t : List Nat} (ht : t ∈ marks) {i : Nat} (hi : i ∈ t)
    {j : Nat} (hj : j < 9) (ng : i+1 = j ∨ j+1 = i)
    {s : Bool} (hs : if s then (g t).B < (g t).A else (g t).A < (g t).B) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (G.K i x ∧ onSide (G.d x (G.p j)) G.unit (decide (i < j) == s)) ∧
      (G.K i y ∧ onSide (G.d y (G.p j)) G.unit (decide (i < j) == s)) ∧
      (G.K i z ∧ onSide (G.d z (G.p j)) G.unit (decide (i < j) == s)) := by
  apply three_witnesses (f:=G.track t i) (o:=G.p i)
    (P:=fun x => G.K i x ∧ onSide (G.d x (G.p j)) G.unit (decide (i < j) == s))
  · exact (traces.inside _ ht _ hi).both (traces.sides _ ht _ hi _ hj ng s hs)
  · intro x hx e
    subst x
    exact side_ne hx.2 (law.neighbor i ((mark_info ht).2 i hi) j hj ng)
  · exact traces.approaches t ht i hi

variable [Std.Trichotomous (fun a b : α => a < b)]

omit [Std.Irrefl (fun a b : α => a < b)] in
theorem cross_equal {G : PlaneData X α} (law : CoverLaws G)
    {i j : Nat} (hi : i < 9) (hj : j < 9) {x y : X}
    (hx : G.K i x) (hy : G.K j y) {s : Bool}
    (dx : onSide (G.d x (G.p j)) G.unit s)
    (dy : onSide (G.d y (G.p i)) G.unit (!s)) :
    G.d x y = G.unit := by
  have cx := law.inside i hi x hx
  have cy := law.inside j hj y hy
  have no1 : ¬ onSide (G.d x y) G.unit (!s) :=
    fun d => oppose law hj cx (law.base _ hj) hy dx d
  have no2 : ¬ onSide (G.d x y) G.unit s := by
    rw [law.symm x y]
    intro d
    exact oppose law hi cy hx (law.base _ hi) d dy
  rcases Std.lt_trichotomy (G.d x y) G.unit with l | e | r
  · cases s
    · exact False.elim (no1 l)
    · exact False.elim (no2 l)
  · exact e
  · cases s
    · exact False.elim (no2 r)
    · exact False.elim (no1 r)

theorem no_common_direction {G : PlaneData X α} {g : List Nat → Arm α}
    (law : CoverLaws G) (traces : HorizontalTraces G g)
    {t u : List Nat} (ht : t ∈ marks) (hu : u ∈ marks)
    {i j : Nat} (hi : i ∈ t) (hj : j ∈ u)
    (ng : i+1 = j ∨ j+1 = i) (s : Bool)
    (ts : if s then (g t).B < (g t).A else (g t).A < (g t).B)
    (us : if s then (g u).B < (g u).A else (g u).A < (g u).B) :
    False := by
  have i9 := (mark_info ht).2 i hi
  have j9 := (mark_info hu).2 j hj
  obtain ⟨x,y,z,hxy,hxz,hyz,dx,dy,dz⟩ :=
    three_moved law traces ht hi j9 ng (s:=s) ts
  obtain ⟨a,b,_,hab,_,_,da,db,_⟩ :=
    three_moved law traces hu hj i9 ng.symm (s:=s) us
  have opposite : (decide (j < i) == s) = !(decide (i < j) == s) := by
    rcases ng with e | e
    · have ij : i < j := by omega
      cases s <;> simp [ij,Nat.not_lt.mpr (Nat.le_of_lt ij)]
    · have ji : j < i := by omega
      cases s <;> simp [ji,Nat.not_lt.mpr (Nat.le_of_lt ji)]
  rw [opposite] at da db
  exact law.circles a b hab x y z hxy hxz hyz
    ⟨cross_equal law i9 j9 dx.1 da.1 dx.2 da.2,
     cross_equal law i9 j9 dx.1 db.1 dx.2 db.2⟩
    ⟨cross_equal law i9 j9 dy.1 da.1 dy.2 da.2,
     cross_equal law i9 j9 dy.1 db.1 dy.2 db.2⟩
    ⟨cross_equal law i9 j9 dz.1 da.1 dz.2 da.2,
     cross_equal law i9 j9 dz.1 db.1 dz.2 db.2⟩

theorem adjacent_from_distances {G : PlaneData X α} {g : List Nat → Arm α}
    (law : CoverLaws G) (traces : HorizontalTraces G g) :
    adjacentRule g := by
  intro t ht u hu _ i hi j hj ng
  exact ⟨fun h => no_common_direction law traces ht hu hi hj ng true h.1 h.2,
         fun h => no_common_direction law traces ht hu hi hj ng false h.1 h.2⟩

end Metric

section Mirrors
variable {X α : Type} [LT α]

/-- On side e the left anchor has normal type e; the right has type !e.
    True = upper side / positive x-component normal, respectively. -/
def incident (e : Bool) (j i : Nat) (c : Bool) : Prop :=
  (i = j ∧ c = e) ∨ (i = j+1 ∧ c = (!e))

/-- The distance to a moving anchor has first-order term -2 e L.
    For instance, on the upper side a positive projection makes it short. -/
def MirrorTraces (G : PlaneData X α) (W : Witness) : Prop :=
  ∀ e j, j < 8 → ∀ i c, incident e j i c →
    ∀ t ∈ marks, i ∈ t → ∀ neg, W t i c neg →
    Tail fun r => onSide (G.d (G.mirror e j) (G.track t i r)) G.unit (e != neg)

/-- Input from perturbation geometry. Y r is an actual progression;
    pins land at unit distance from O; each nonzero test projection
    has its strict distance comparison to the fixed mark; every
    fixed strict comparison at the unperturbed window persists.
    No C-membership or nonmembership of any slot is prescribed. -/
structure ProbeSequence (G : PlaneData X α) (m n : Nat) (up e : Bool)
    (Y : Nat → Nat → X) : Prop where
  win : ∀ r, G.isWindow (Y r)
  near : ∀ j < 8, ∀ x s, onSide (G.d (G.mirror e j) x) G.unit s →
    Tail fun r => onSide (G.d (Y r j) x) G.unit s
  pinned : ∀ j < 8, (j = m ∨ j+1 = n) →
    Tail fun r => ∃ o, G.O o ∧ G.d (Y r j) o = G.unit
  left : ∀ j < 8, j ≠ m →
    Tail fun r => onSide (G.d (Y r j) (G.p j)) G.unit (e == (decide (j < m) == up))
  right : ∀ j < 8, j+1 ≠ n →
    Tail fun r => onSide (G.d (Y r j) (G.p (j+1))) G.unit (e == (decide (j+1 < n) == up))

def realizable (G : PlaneData X α) : Prop :=
  ∀ m < 9, ∀ n < 9, ∀ up e : Bool, ∃ Y, ProbeSequence G m n up e Y

theorem projection_free {G : PlaneData X α} {g : List Nat → Arm α}
    {W : Witness} (law : CoverLaws G) (H : HorizontalTraces G g) (tr : MirrorTraces G W)
    {e up c : Bool} {j i root : Nat} {Y : Nat → Nat → X}
    (hj : j < 8) (incid : incident e j i c)
    (near : ∀ x s, onSide (G.d (G.mirror e j) x) G.unit s →
      Tail fun r => onSide (G.d (Y r j) x) G.unit s)
    (recurs : ¬ Tail fun r => ¬ G.C (Y r j)) (ne : i ≠ root)
    (baseSide : Tail fun r =>
      onSide (G.d (Y r j) (G.p i)) G.unit (e == (decide (i < root) == up))) :
    freeWitness W i root up c := by
  refine ⟨ne,?_⟩
  rintro ⟨t,ht,hi,sign⟩
  obtain ⟨r,hK,hd⟩ := ((H.inside t ht i hi).both (tr e j hj i c incid t ht hi _ sign)).pick
  have fixed := near _ _ hd
  have eq : (e != (decide (i < root) == up)) = !(e == (decide (i < root) == up)) := by
    cases e <;> cases up <;> cases decide (i < root) <;> rfl
  rw [eq] at fixed
  apply recurs
  apply (baseSide.both fixed).map
  intro k h cn
  have i9 := (mark_info ht).2 i hi
  exact oppose law i9 cn (law.base i i9) hK h.1 h.2

theorem hits_from_distances {G : PlaneData X α} {g : List Nat → Arm α}
    {W : Witness} (law : CoverLaws G) (H : HorizontalTraces G g)
    (tr : MirrorTraces G W) (real : realizable G) :
    hitsEveryProbe W := by
  intro m hm n hn up e
  obtain ⟨Y,seq⟩ := real m hm n hn up e
  obtain ⟨j,hj,recurs⟩ :=
    unbounded_hit (P:=fun j r => G.C (Y r j)) 8 (fun r => law.cover _ (seq.win r))
  have notPin : ¬ (j = m ∨ j+1 = n) := by
    intro pin
    apply recurs
    apply (seq.pinned j hj pin).map
    rintro k ⟨o,ho,hd⟩ cn
    exact law.openUnit _ _ cn ho hd
  have l : j ≠ m := fun eq => notPin (.inl eq)
  have r : j+1 ≠ n := fun eq => notPin (.inr eq)
  exact ⟨j,hj,projection_free law H tr hj (Or.inl ⟨rfl,rfl⟩) (seq.near j hj) recurs
      l (seq.left j hj l),
    projection_free law H tr hj (Or.inr ⟨rfl,rfl⟩) (seq.near j hj) recurs
      r (seq.right j hj r)⟩

variable [Std.Irrefl (fun a b : α => a < b)]
    [Std.Trichotomous (fun a b : α => a < b)]
    [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)]
    [Add α] [OfNat α 0]

/-- Exclusion of the eight simultaneous mixed motions from metric data.
    The affine input is the pair of projections and their common slope.
    The strict-comparison hypotheses and the pinned realizations here
    are geometric inputs, not derived from the plane coloring in this file. -/
theorem eight_mixed_metric (G : PlaneData X α) (A B h : List Nat → α)
    (zero_add : ∀ x : α, 0 + x = x)
    (add_right : ∀ x y z : α, x < y → x+z < y+z)
    (nonzero : ∀ t ∈ marks, ¬(A t = 0 ∧ B t = 0 ∧ h t = 0))
    (law : CoverLaws G)
    (H : HorizontalTraces G (affine A B h))
    (tr : MirrorTraces G (geometricWitness 0 (affine A B h)))
    (real : realizable G) : False :=
  eight_mixed_affine A B h zero_add add_right nonzero
    (adjacent_from_distances law H) (hits_from_distances law H tr real)

end Mirrors


namespace Coordinates

abbrev Pt (R : Type) := R × R
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def sqd (a b : Pt R) : R := (a.1-b.1)^2 + (a.2-b.2)^2

theorem sumSq_nonzero {x y : R} (ne : x = 0 → y = 0 → False) :
    x^2 + y^2 ≠ 0 := by
  intro eq
  by_cases h : x = 0
  · have hy : y ≠ 0 := ne h
    have := Erdos188.OrderFacts.rule_sq_pos hy
    have := Erdos188.OrderFacts.rule_sq_nonneg (a:=x)
    grind
  · have := Erdos188.OrderFacts.rule_sq_pos h
    have := Erdos188.OrderFacts.rule_sq_nonneg (a:=y)
    grind

theorem sqd_nonzero {a b : Pt R} (ne : a ≠ b) : sqd a b ≠ 0 := by
  apply sumSq_nonzero
  intro hx hy
  exact ne (Prod.ext (by grind) (by grind))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem dep_det (a b c d e f : R)
    (ha : a*e + b*f = 0) (hb : c*e+d*f=0) :
    (a*d-b*c)*(e^2 + f^2) = 0 := by
  calc
    _ = (a*e+b*f)*(d*e-c*f) - (c*e+d*f)*(b*e-a*f) := by grind
    _ = 0 := by rw [ha,hb]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_ne (a b c d : R) (ha : a^2+b^2 ≠ 0) (hb : c^2+d^2 ≠ 0)
    (hp : a*c+b*d=0) : a*d-b*c ≠ 0 := by
  intro hd
  have eq : (a^2 + b^2)*(c^2 + d^2)=0 := by
    calc
      _ = (a*c+b*d)^2 + (a*d-b*c)^2 := by grind
      _ = 0 := by rw [hd,hp]; grind
  exact (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).elim ha hb

theorem circle_midpoint {a b x y : Pt R} {u : R} (ab : a ≠ b) (xy : x ≠ y)
    (xa : sqd x a = u) (xb : sqd x b = u)
    (ya : sqd y a = u) (yb : sqd y b = u) :
    x.1+y.1-a.1-b.1=0 ∧ x.2+y.2-a.2-b.2=0 := by
  have dx : (a.1-b.1)*(x.1-y.1)+(a.2-b.2)*(x.2-y.2)=0 := by
    unfold sqd at *; grind
  have da : (a.1-b.1)*(x.1+y.1-a.1-b.1)+(a.2-b.2)*(x.2+y.2-a.2-b.2)=0 := by
    unfold sqd at *; grind
  have dc : (x.1-y.1)*(x.1+y.1-a.1-b.1)+(x.2-y.2)*(x.2+y.2-a.2-b.2)=0 := by
    unfold sqd at *; grind
  have valid := det_ne _ _ _ _ (sqd_nonzero ab) (sqd_nonzero xy) dx
  have zero := (Erdos188.OrderFacts.rule_of_mul_eq_zero (dep_det _ _ _ _ _ _ da dc)).resolve_left valid
  apply Classical.byContradiction
  intro bad
  exact sumSq_nonzero (fun z₁ z₂ => bad ⟨z₁,z₂⟩) zero

theorem circle_count (u : R) (a b : Pt R) (ab : a ≠ b) (x y z : Pt R)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : sqd x a = u ∧ sqd x b = u) (dy : sqd y a = u ∧ sqd y b = u)
    (dz : sqd z a = u ∧ sqd z b = u) : False := by
  obtain ⟨e₁,e₂⟩ := circle_midpoint ab xy dx.1 dx.2 dy.1 dy.2
  obtain ⟨f₁,f₂⟩ := circle_midpoint ab xz dx.1 dx.2 dz.1 dz.2
  exact yz (Prod.ext (by grind) (by grind))

/-- Elementary sequential limits, used here only for one-sided real secants. -/
def Lim {S : Type} [Field S] [LT S] (f : Nat → S) (a : S) : Prop :=
  ∀ ε : S, 0 < ε → Tail fun n => a-ε < f n ∧ f n < a+ε

variable {f g : Nat → R} {x y : R}

theorem Lim.const (x : R) : Lim (fun _ => x) x := by
  intro ε h
  exact ⟨0,fun _ _ => by grind⟩

omit [IsStrictOrderedRing R] in
theorem Lim.eq (h : Lim f x) (p : Tail fun i => g i = f i) : Lim g x := by
  intro ε e
  apply ((h _ e).both p).map
  rintro i ⟨a,b⟩
  rw [b]
  exact a

omit [IsStrictOrderedRing R] in
theorem Lim.same (h : Lim f x) (p : ∀ i, g i = f i) : Lim g x :=
  h.eq ⟨0,fun i _ => p i⟩

theorem Lim.add (h : Lim f x) (k : Lim g y) : Lim (fun i => f i + g i) (x + y) := by
  intro ε e
  have hε : 0 < ε/2 := by grind
  apply ((h _ hε).both (k _ hε)).map
  intro i h
  grind

theorem Lim.sub (h : Lim f x) (k : Lim g y) : Lim (fun i => f i - g i) (x - y) := by
  intro ε e
  have hε : 0 < ε/2 := by grind
  apply ((h _ hε).both (k _ hε)).map
  intro i h
  grind

theorem Lim.above (h : Lim f x) (a : R) (hx : a < x) : Tail fun i => a < f i := by
  apply (h (x-a) (by grind)).map
  intro i h
  grind

theorem Lim.below (h : Lim f x) (a : R) (hx : x < a) : Tail fun i => f i < a := by
  apply (h (a-x) (by grind)).map
  intro i h
  grind

theorem Lim.bound (h : Lim f x) :
    ∃ M : R, 0 < M ∧ Tail fun i => -M < f i ∧ f i < M := by
  by_cases hx : 0 ≤ x
  · refine ⟨x+1,by grind,?_⟩
    apply (h 1 (by grind)).map
    intro i h
    grind
  · refine ⟨1-x,by grind,?_⟩
    apply (h 1 (by grind)).map
    intro i h
    grind

theorem product_box {a b M D : R} (ha : -M < a ∧ a < M) (hb : -D < b ∧ b < D) :
    -(D*M) < a*b ∧ a*b < D*M := by
  have md : 0 < D := by grind
  by_cases k : 0 < a
  · have i := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left hb.1 k
    have j := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left hb.2 k
    have l := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left ha.2 md
    grind
  · have i := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (a:=-D) (b:=b) (c:=a) (by grind) (by grind)
    have j := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (a:=b) (b:=D) (c:=a) (by grind) (by grind)
    have l := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left ha.1 md
    grind

theorem Lim.mul_zero (h : Lim f x) (k : Lim g 0) :
    Lim (fun i => f i * g i) 0 := by
  obtain ⟨M,p,b⟩ := h.bound
  intro ε e
  have d := Erdos188.OrderFacts.rule_mul_pos e (Erdos188.OrderFacts.rule_inv_pos_iff.mpr p)
  apply (b.both (k _ d)).map
  rintro i ⟨h1,h2⟩
  have v := product_box h1 (show -(ε*M⁻¹) < g i ∧ g i < ε*M⁻¹ by grind)
  have eq : (ε*M⁻¹)*M = ε := by grind
  rw [eq] at v
  grind

theorem Lim.mul (h : Lim f x) (k : Lim g y) :
    Lim (fun i => f i * g i) (x*y) := by
  have u := h.mul_zero (show Lim (fun i => g i - y) 0 from
    (show y-y=(0:R) by grind) ▸ (k.sub (Lim.const y)))
  have v := (Lim.const y).mul_zero (show Lim (fun i => f i - x) 0 from
    (show x-x=(0:R) by grind) ▸ (h.sub (Lim.const x)))
  have s := (u.add v).add (Lim.const (x*y))
  rw [show (0:R)+0+x*y=x*y by grind] at s
  apply s.same
  intro i
  grind

theorem Lim.square (h : Lim f x) : Lim (fun i => (f i)^2) (x^2) := by
  rw [Erdos188.OrderFacts.rule_pow_two]
  apply (h.mul h).same
  intro i; grind

theorem Lim.div_zero (k : Lim g 0) {c : R} (hc : 0 < c)
    (lower : Tail fun i => c ≤ f i) :
    Lim (fun i => g i * (f i)⁻¹) 0 := by
  intro ε h
  apply ((k _ (Erdos188.OrderFacts.rule_mul_pos h hc)).both lower).map
  rintro i ⟨a,b⟩
  have fi : 0 < f i := by grind
  have k := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left b (show 0 ≤ ε by grind)
  apply And.intro
  · exact (Erdos188.OrderFacts.rule_lt_mul_inv_iff_mul_lt _ _ fi).mpr (by grind)
  · exact (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ fi).mpr (by grind)

theorem Lim.inv (h : Lim f x) (p : 0 < x) : Lim (fun i => (f i)⁻¹) x⁻¹ := by
  have l := h.above (x/2) (by grind)
  have y : Lim (fun i => x - f i) 0 := by
    simpa [show x - x = (0:R) by grind] using (Lim.const x).sub h
  have u := y.div_zero (show 0 < x/2 by grind)
    (f:=f) (l.map (fun i hi => by grind))
  have tmp := ((Lim.const x⁻¹).mul_zero u).add (Lim.const x⁻¹)
  rw [show (0:R)+x⁻¹=x⁻¹ by grind] at tmp
  apply tmp.eq
  apply l.map
  intro i hi
  have pos : 0 < f i := by grind
  grind

/-- Any positive square-root function suffices; values at nonpositive
    arguments are immaterial. -/
structure Root (R : Type) [Field R] [LT R] where
  root : R → R
  positive : ∀ a, 0 < a → 0 < root a
  square : ∀ a, 0 < a → (root a)^2 = a

theorem Lim.root (h : Lim f x) (s : Root R) (r : R) (p : 0 < r) (q : r^2 = x) :
    Lim (fun i => s.root (f i)) r := by
  have hx : 0 < x := q ▸ Erdos188.OrderFacts.rule_sq_pos (show r ≠ 0 by grind)
  have ok := h.above _ hx
  have l : Lim (fun i => f i - x) 0 := by
    simpa [show x - x = (0:R) by grind] using h.sub (Lim.const x)
  have b : Tail fun i => r ≤ s.root (f i) + r := by
    apply ok.map
    intro i hi
    have sp := s.positive _ hi
    grind
  have tmp := (l.div_zero p b).add (Lim.const r)
  rw [show (0:R)+r=r by grind] at tmp
  apply tmp.eq
  apply ok.map
  intro i hi
  have sq := s.square _ hi
  have sp := s.positive _ hi
  have n : s.root (f i) + r ≠ 0 := by grind
  grind

structure Scale (R : Type) [Field R] [LT R] where
  val : Nat → R
  pos : ∀ n, 0 < val n
  null : Lim val 0

/-- Value and first order term along the positive scale t. -/
structure Jet (t : Scale R) (f : Nat → R) (x d : R) : Prop where
  lim : Lim f x
  rate : Lim (fun i => (f i-x)*(t.val i)⁻¹) d

variable {d e : R} {t : Scale R}

omit [IsStrictOrderedRing R] in
theorem Jet.cast (a : Jet t f x d) {z p : R} (h : x = z) (k : d = p) :
    Jet t f z p := by
  subst z; subst p; exact a

theorem Jet.const (t : Scale R) (x : R) : Jet t (fun _ => x) x 0 := by
  refine ⟨Lim.const x,?_⟩
  apply (Lim.const 0).same
  intro i; grind

theorem Jet.scale (t : Scale R) : Jet t t.val 0 1 := by
  refine ⟨t.null,?_⟩
  apply (Lim.const 1).same
  intro i
  have pos := t.pos i
  grind

theorem Jet.add (a : Jet t f x d) (b : Jet t g y e) :
    Jet t (fun i => f i + g i) (x+y) (d+e) := by
  refine ⟨a.lim.add b.lim,?_⟩
  apply (a.rate.add b.rate).same
  intro i; grind

theorem Jet.sub (a : Jet t f x d) (b : Jet t g y e) :
    Jet t (fun i => f i - g i) (x-y) (d-e) := by
  refine ⟨a.lim.sub b.lim,?_⟩
  apply (a.rate.sub b.rate).same
  intro i; grind

theorem Jet.mul (a : Jet t f x d) (b : Jet t g y e) :
    Jet t (fun i => f i * g i) (x*y) (d*y+x*e) := by
  refine ⟨a.lim.mul b.lim,?_⟩
  apply ((a.rate.mul b.lim).add ((Lim.const x).mul b.rate)).same
  intro i; grind

theorem Jet.square (a : Jet t f x d) :
    Jet t (fun i => (f i)^2) (x^2) (2*x*d) := by
  refine ⟨a.lim.square,?_⟩
  have q := (a.mul a).rate
  rw [show d*x+x*d=2*x*d by grind] at q
  apply q.same
  intro i; grind

theorem Jet.inv_flat (a : Jet t f x 0) (h : 0 < x) :
    Jet t (fun i => (f i)⁻¹) x⁻¹ 0 := by
  have b := a.lim.inv h
  refine ⟨b,?_⟩
  apply (((Lim.const (-x⁻¹)).mul b).mul_zero a.rate).eq
  apply (a.lim.above _ h).map
  intro i hi
  grind

theorem Jet.root_flat (a : Jet t f x 0) (s : Root R) (r : R)
    (p : 0 < r) (q : r^2 = x) :
    Jet t (fun i => s.root (f i)) r 0 := by
  have b := a.lim.root s r p q
  have hx : 0 < x := q ▸ Erdos188.OrderFacts.rule_sq_pos (show r ≠ 0 by grind)
  have good := a.lim.above _ hx
  refine ⟨b,?_⟩
  apply (a.rate.div_zero (f:=fun i => s.root (f i)+r) p
    (good.map (fun i hi => by have := s.positive _ hi; grind))).eq
  apply good.map
  intro i hi
  have sq := s.square _ hi
  have sp := s.positive _ hi
  have n : s.root (f i) + r ≠ 0 := by grind
  grind

theorem Jet.pos (a : Jet t f x d) (h : 0 < d) : Tail fun i => x < f i := by
  apply (a.rate.above _ h).map
  intro i hi
  have p := Erdos188.OrderFacts.rule_inv_pos_iff.mpr (t.pos i)
  rcases Erdos188.OrderFacts.rule_mul_pos_iff.mp hi with u | v <;> grind

theorem Jet.neg (a : Jet t f x d) (h : d < 0) : Tail fun i => f i < x := by
  apply (a.rate.below _ h).map
  intro i hi
  have p := Erdos188.OrderFacts.rule_inv_pos_iff.mpr (t.pos i)
  by_cases e : f i < x
  · exact e
  · have z := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ f i - x by grind) (show 0 ≤ (t.val i)⁻¹ by grind)
    grind

/-- A displacement bounded by t² has zero first derivative. -/
theorem Jet.flat_of_square (t : Scale R) {x : R} {f : Nat → R}
    (h : ∀ i, x-(t.val i)^2 < f i ∧ f i < x+(t.val i)^2) :
    Jet t f x 0 := by
  constructor
  · intro ε e
    have h₂ := t.null.square
    rw [show (0:R)^2 = 0 by grind] at h₂
    apply (h₂.below _ e).map
    intro i hi
    have := h i
    grind
  · intro ε e
    apply (t.null.below _ e).map
    intro i hi
    have p := t.pos i
    have u := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right hi p
    have := h i
    constructor
    · exact (Erdos188.OrderFacts.rule_lt_mul_inv_iff_mul_lt _ _ p).mpr (by grind)
    · exact (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ p).mpr (by grind)

theorem Lim.avoid (h : Lim f x) (ne : x ≠ y) : Tail fun i => f i ≠ y := by
  rcases Std.lt_trichotomy x y with l | eq | r
  · exact (h.below _ l).map (fun i hi => by grind)
  · exact False.elim (ne eq)
  · exact (h.above _ r).map (fun i hi => by grind)

structure PointJet (t : Scale R) (Y : Nat → Pt R) (p w : Pt R) : Prop where
  fst : Jet t (fun i => (Y i).1) p.1 w.1
  snd : Jet t (fun i => (Y i).2) p.2 w.2

variable {Y : Nat → Pt R} {p w : Pt R}

theorem PointJet.avoid (j : PointJet t Y p w) (z : Pt R) (ne : z ≠ p) :
    Tail fun i => Y i ≠ z := by
  by_cases eq : p.1 = z.1
  · have snd : p.2 ≠ z.2 := fun e => ne (Prod.ext eq.symm e.symm)
    apply (j.snd.lim.avoid snd).map
    exact fun i h e => h (congrArg Prod.snd e)
  · apply (j.fst.lim.avoid eq).map
    exact fun i h e => h (congrArg Prod.fst e)

theorem PointJet.dist (j : PointJet t Y p w) (z : Pt R) :
    Jet t (fun i => sqd (Y i) z) (sqd p z)
      (2*((p.1-z.1)*w.1+(p.2-z.2)*w.2)) := by
  apply (((j.fst.sub (Jet.const t z.1)).square).add
         ((j.snd.sub (Jet.const t z.2)).square)).cast rfl
  grind



def anchor (R : Type) [Field R] (i : Nat) : Pt R := (2*(i:R),0)
def slot (r : R) (side : Bool) (j : Nat) : Pt R := (2*(j:R)+1, if side then r else -r)
def window (p v : Pt R) (j : Nat) : Pt R :=
  (p.1+(j:R)*v.1, p.2+(j:R)*v.2)

/-- Ordinary topological closure at one anchor, in box coordinates. -/
def accessible (O : Pt R → Prop) (p : Pt R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ z, O z ∧ p.1-ε < z.1 ∧ z.1 < p.1+ε ∧
                               p.2-ε < z.2 ∧ z.2 < p.2+ε

theorem open_approx (t : Scale R) {O : Pt R → Prop} (dense : accessible O p) :
    ∃ Y : Nat → Pt R, (∀ i, O (Y i)) ∧ PointJet t Y p (0,0) := by
  have sel (i) := dense _ (Erdos188.OrderFacts.rule_sq_pos
    (show t.val i ≠ 0 by have := t.pos i; grind))
  let Y := fun i => Classical.choose (sel i)
  have z (i) := Classical.choose_spec (sel i)
  exact ⟨Y,fun i => (z i).1,⟨
    Jet.flat_of_square t (fun i => ⟨(z i).2.1,(z i).2.2.1⟩),
    Jet.flat_of_square t (fun i => (z i).2.2.2)⟩⟩

/-- Exact two-anchor construction. The unit of length here is two.
    The displacement of one progression step is V. Relative to the first
    anchor a, the other center at the first pin is displaced by
    q = b-a-DV. The formula below intersects two circles of radius two. -/
def correction (e l u v : R) : Pt R :=
  ((u-e*l*v)*2⁻¹,(v+e*l*u)*2⁻¹)

def move (a v : Pt R) (d : R) : Pt R := (a.1+d*v.1, a.2+d*v.2)
def delta (a b V : Pt R) (D : R) : Pt R :=
  (b.1-a.1-D*V.1,b.2-a.2-D*V.2)
def pinBase (a : Pt R) (q : Pt R) (e l : R) : Pt R :=
  (a.1+(correction e l q.1 q.2).1,a.2+(correction e l q.1 q.2).2)

theorem circle_identity (u v e l : R) (he : e^2=1)
    (hl : l^2*(u^2+v^2)=16-(u^2+v^2)) :
    let z := correction e l u v
    z.1^2+z.2^2=4 ∧ (z.1-u)^2 + (z.2-v)^2=4 := by
  dsimp [correction]
  have zero : (2:R) ≠ 0 := by grind
  have el : e^2*l^2*(u^2+v^2) = 16-(u^2+v^2) := by rw [he]; grind
  constructor
  · calc
      _ = ((u^2+v^2) + e^2*l^2*(u^2+v^2)) * (2⁻¹)^2 := by grind
      _ = 4 := by rw [el]; grind
  · calc
      _ = ((u^2+v^2) + e^2*l^2*(u^2+v^2)) * (2⁻¹)^2 := by grind
      _ = 4 := by rw [el]; grind

def norm2 (q : Pt R) : R := q.1^2+q.2^2
def ratio (a : R) : R := 16*a⁻¹-1

theorem pin_both (a b V : Pt R) (D e : R) (s : Root R) (he : e^2=1)
    (hn : 0 < norm2 (delta a b V D)) (hp : 0 < ratio (norm2 (delta a b V D))) :
    let q := delta a b V D
    let z := pinBase a q e (s.root (ratio (norm2 q)))
    sqd z a = 4 ∧ sqd (move z V D) b = 4 := by
  let q := delta a b V D
  let l := s.root (ratio (norm2 q))
  have hl : l^2*norm2 q=16-norm2 q := by
    rw [show l^2 = ratio (norm2 q) from s.square _ hp]
    have nz : norm2 q ≠ 0 := fun eq => Std.ne_of_lt hn eq.symm
    unfold ratio
    grind
  obtain ⟨h1,h2⟩ := circle_identity q.1 q.2 e l he hl
  let z := correction e l q.1 q.2
  change z.1^2 + z.2^2 = 4 at h1
  change (z.1-q.1)^2+(z.2-q.2)^2=4 at h2
  change ((a.1+z.1)-a.1)^2+((a.2+z.2)-a.2)^2=4 ∧
    (a.1+z.1+D*V.1-b.1)^2+(a.2+z.2+D*V.2-b.2)^2=4
  have qx : q.1 = b.1-a.1-D*V.1 := rfl
  have qy : q.2 = b.2-a.2-D*V.2 := rfl
  constructor
  · grind
  · rw [show a.1+z.1+D*V.1-b.1=z.1-q.1 by grind,
        show a.2+z.2+D*V.2-b.2=z.2-q.2 by grind]
    exact h2

def step (t : Scale R) (s : Root R) (σ : R) (k : Nat) : Pt R :=
  (s.root (4-(t.val k)^2), σ*t.val k)

theorem step_data (t : Scale R) (s : Root R) (σ : R) (hs : σ^2=1) :
    PointJet t (step t s σ) (2,0) (0,σ) ∧
    Tail (fun k => norm2 (step t s σ k) = 4) := by
  have rad : Jet t (fun i => 4-(t.val i)^2) 4 0 :=
    ((Jet.const t 4).sub (Jet.scale t).square).cast (by grind) (by grind)
  constructor
  · exact ⟨rad.root_flat s 2 (by grind) (by grind),
      ((Jet.const t σ).mul (Jet.scale t)).cast (by grind) (by grind)⟩
  · apply (rad.lim.above 0 (by grind)).map
    intro k h
    have eq := s.square _ h
    dsimp [norm2,step]
    grind

theorem delta_data (m n : Nat) (σ : R)
    {a b V : Nat → Pt R}
    (ha : PointJet t a (anchor R m) (0,0))
    (hb : PointJet t b (anchor R n) (0,0))
    (hv : PointJet t V (2,0) (0,σ)) :
    let D : R := (n:R)-1-(m:R)
    PointJet t (fun i => delta (a i) (b i) (V i) D) (2,0) (0,-D*σ) := by
  dsimp only
  constructor
  · apply ((hb.fst.sub ha.fst).sub ((Jet.const t ((n:R)-1-(m:R))).mul hv.fst)).cast
    · dsimp [anchor]; grind
    · grind
  · apply ((hb.snd.sub ha.snd).sub ((Jet.const t ((n:R)-1-(m:R))).mul hv.snd)).cast
    · dsimp [anchor]; grind
    · grind

theorem norm_data (s : Root R) (r : R) (rp : 0 < r) (rs : r^2=3)
    {q : Nat → Pt R} {v : R} (hq : PointJet t q (2,0) (0,v)) :
    Jet t (fun k => s.root (ratio (norm2 (q k)))) r 0 ∧
    Tail (fun k => 0 < norm2 (q k) ∧ 0 < ratio (norm2 (q k))) := by
  have h : Jet t (fun k => norm2 (q k)) 4 0 :=
    (hq.fst.square.add hq.snd.square).cast (by grind) (by grind)
  have b : Jet t (fun k => ratio (norm2 (q k))) 3 0 :=
    (((Jet.const t 16).mul (h.inv_flat (by grind))).sub (Jet.const t 1)).cast
      (by grind) (by grind)
  exact ⟨b.root_flat s r rp rs, (h.lim.above 0 (by grind)).both (b.lim.above 0 (by grind))⟩

theorem pin_data {a q : Nat → Pt R} (m : Nat) (r e v : R)
    (ha : PointJet t a (anchor R m) (0,0))
    (hq : PointJet t q (2,0) (0,v))
    {l : Nat → R} (hl : Jet t l r 0) :
    PointJet t (fun i => pinBase (a i) (q i) e (l i))
      (2*(m:R)+1,e*r) (-e*r*v*2⁻¹,v*2⁻¹) := by
  have el := (Jet.const t e).mul hl
  constructor
  · apply (ha.fst.add ((hq.fst.sub (el.mul hq.snd)).mul (Jet.const t 2⁻¹))).cast
    · dsimp [anchor]; grind
    · grind
  · apply (ha.snd.add ((hq.snd.add (el.mul hq.fst)).mul (Jet.const t 2⁻¹))).cast
    · dsimp [anchor]; grind
    · grind

def sgn (R : Type) [Field R] (b : Bool) : R := if b then 1 else -1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sgn_sq (b : Bool) : (sgn R b)^2=1 := by
  cases b <;> dsimp [sgn] <;> grind

def tangent (r : R) (e up : Bool) (m n j : Nat) : Pt R :=
  let D := (n:R)-1-(m:R)
  let σ := sgn R up
  (sgn R e*r*D*σ*2⁻¹, σ*((j:R)-(m:R)-D*2⁻¹))

theorem test_motion (m n : Nat) (r : R) (e up : Bool)
    {Z V : Nat → Pt R}
    (hv : PointJet t V (2,0) (0,sgn R up))
    (hz : let D := (n:R)-1-(m:R)
          let v := -D*sgn R up
          PointJet t Z (2*(m:R)+1,sgn R e*r) (-sgn R e*r*v*2⁻¹,v*2⁻¹))
    (j : Nat) :
    PointJet t (fun k => move (Z k) (V k) ((j:R)-(m:R)))
      (slot r e j) (tangent r e up m n j) := by
  have u := Jet.const t ((j:R)-(m:R))
  constructor
  · apply (hz.fst.add (u.mul hv.fst)).cast
    · dsimp [slot]; grind
    · dsimp [tangent]; grind
  · apply (hz.snd.add (u.mul hv.snd)).cast
    · cases e <;> dsimp [slot,sgn] <;> grind
    · dsimp [tangent]; grind

theorem left_rate (m n j : Nat) (r : R) (e up : Bool) (rs : r^2=3)
    (h : PointJet t Y (slot r e j) (tangent r e up m n j)) :
    Jet t (fun i => sqd (Y i) (anchor R j)) 4
      (2*sgn R e*r*sgn R up*((j:R)-(m:R))) := by
  apply (h.dist (anchor R j)).cast
  · cases e <;> dsimp [slot,anchor,sqd] <;> grind
  · cases e <;> dsimp [slot,anchor,tangent,sgn] <;> grind

theorem right_rate (m n j : Nat) (r : R) (e up : Bool) (rs : r^2=3)
    (h : PointJet t Y (slot r e j) (tangent r e up m n j)) :
    Jet t (fun i => sqd (Y i) (anchor R (j+1))) 4
      (2*sgn R e*r*sgn R up*(((j+1:Nat):R)-(n:R))) := by
  apply (h.dist (anchor R (j+1))).cast
  · cases e <;> dsimp [slot,anchor,sqd] <;> rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
  · cases e <;> dsimp [slot,anchor,tangent,sgn] <;> rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind

theorem compare_root (i m : Nat) (r : R) (e up : Bool) (rp : 0 < r)
    (h : Jet t f 4 (2*sgn R e*r*sgn R up*((i:R)-(m:R)))) (ne : i ≠ m) :
    Tail fun k => onSide (f k) 4 (e == (decide (i < m) == up)) := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have less := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) i m lt
    have neg := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg rp (show (i:R)-(m:R) < 0 by grind)
    cases e <;> cases up <;> simp [onSide,lt] <;>
      first | apply h.neg; dsimp [sgn]; grind | apply h.pos; dsimp [sgn]; grind
  · have more := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) m i gt
    have pos := Erdos188.OrderFacts.rule_mul_pos rp (show 0 < (i:R)-(m:R) by grind)
    have lt : ¬ i < m := by omega
    cases e <;> cases up <;> simp [onSide,lt] <;>
      first | apply h.neg; dsimp [sgn]; grind | apply h.pos; dsimp [sgn]; grind

/-- Geometric data in coordinates where pᵢ=(2i,0). No topology instance
    is used: closure and strict separation are stated directly. -/
structure Scene (R : Type) [Field R] [LT R] where
  C : Pt R → Prop
  O : Pt R → Prop
  K : Nat → Pt R → Prop
  track : List Nat → Nat → Nat → Pt R
  root : Root R

def Scene.r (F : Scene R) := F.root.root 3

def Scene.plane (F : Scene R) : PlaneData (Pt R) R where
  d := sqd
  unit := 4
  C := F.C
  O := F.O
  K := F.K
  p := anchor R
  mirror := slot F.r
  isWindow := fun Y => ∃ a v, norm2 v = 4 ∧ Y = window a v
  track := F.track

theorem Scene.r_pos (F : Scene R) : 0 < F.r := F.root.positive 3 (by grind)
theorem Scene.r_sq (F : Scene R) : F.r^2 = 3 := F.root.square 3 (by grind)

structure GeometricCover (F : Scene R) : Prop where
  base : ∀ j < 9, F.K j (anchor R j)
  inside : ∀ j < 9, ∀ x, F.K j x → F.C x
  dense : ∀ j < 9, accessible F.O (anchor R j)
  excludes : ∀ x y, F.C x → F.O y → sqd x y ≠ 4
  noStraddle : ∀ j < 9, ∀ z x y, F.C z → F.K j x → F.K j y →
    sqd z x < 4 → 4 < sqd z y → False
  windows : ∀ a v : Pt R, norm2 v = 4 → ∃ j < 8, F.C (window a v j)

variable {F : Scene R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sqd_symm (a b : Pt R) : sqd a b = sqd b a := by
  unfold sqd
  grind

theorem GeometricCover.metric (law : GeometricCover F) : CoverLaws F.plane := by
  refine ⟨sqd_symm,law.base,law.inside,?_,law.excludes,law.noStraddle,circle_count 4,?_⟩
  · intro i _ j _ ng
    change sqd (anchor R i) (anchor R j) = 4
    rcases ng with e | e
    · subst j
      dsimp [sqd,anchor]
      rw [Erdos188.OrderFacts.rule_natCast_succ]; grind
    · subst i
      dsimp [sqd,anchor]
      rw [Erdos188.OrderFacts.rule_natCast_succ]; grind
  · rintro Y ⟨a,v,h,rfl⟩
    exact law.windows _ _ h

theorem PointJet.near (h : PointJet t Y p w) (z : Pt R) (s : Bool)
    (d : onSide (sqd p z) 4 s) :
    Tail fun k => onSide (sqd (Y k) z) 4 s := by
  cases s
  · exact (h.dist z).lim.above _ d
  · exact (h.dist z).lim.below _ d

theorem shift_tail {P : Nat → Prop} (h : Tail P) (a : Nat) :
    Tail fun i => P (i+a) := h.elim fun n p => ⟨n,fun i hi => p _ (by omega)⟩

/-- If the first root is m and the second root n, solve at time m
    and transport to every time j. Both equalities are imposed even
    if a pin would be outside the eight-slot window. -/
theorem make_test (law : GeometricCover F) (t : Scale R)
    (m : Nat) (hm : m < 9) (n : Nat) (hn : n < 9) (up e : Bool) :
    ∃ W : Nat → Nat → Pt R,
      (Tail fun i => F.plane.isWindow (W i)) ∧
      (∀ j, PointJet t (fun i => W i j) (slot F.r e j) (tangent F.r e up m n j)) ∧
      (∀ j, j=m ∨ j+1=n → Tail fun i => ∃ o, F.O o ∧ sqd (W i j) o = 4) := by
  obtain ⟨a,ao,ha⟩ := open_approx t (law.dense m hm)
  obtain ⟨b,bo,hb⟩ := open_approx t (law.dense n hn)
  let D := (n:R)-1-(m:R)
  let V := step t F.root (sgn R up)
  obtain ⟨hv,hunit⟩ := step_data t F.root _ (sgn_sq up)
  let q := fun i => delta (a i) (b i) (V i) D
  have hq : PointJet t q (2,0) (0,-D*sgn R up) := delta_data m n _ ha hb hv
  obtain ⟨hl,good⟩ := norm_data F.root F.r F.r_pos F.r_sq hq
  let Z := fun i => pinBase (a i) (q i) (sgn R e) (F.root.root (ratio (norm2 (q i))))
  have hz := pin_data m F.r (sgn R e) _ ha hq hl
  let W := fun i (j : Nat) => move (Z i) (V i) ((j:R)-(m:R))
  refine ⟨W,?_,fun j => test_motion m n F.r e up (Z:=Z) (V:=V) hv hz j,?_⟩
  · apply hunit.map
    intro i hi
    refine ⟨move (Z i) (V i) (-(m:R)),V i,hi,?_⟩
    funext j
    change move (Z i) (V i) ((j:R)-(m:R)) = window (move (Z i) (V i) (-(m:R))) (V i) j
    dsimp [move,window]
    exact Prod.ext (by grind) (by grind)
  · intro j root
    apply good.map
    intro i hi
    have pins : sqd (Z i) (a i) = 4 ∧ sqd (move (Z i) (V i) D) (b i) = 4 :=
      pin_both _ _ _ D (sgn R e) F.root (sgn_sq e) hi.1 hi.2
    rcases root with left | right
    · subst j
      refine ⟨a i,ao i,?_⟩
      have eq : W i m = Z i := by
        change move (Z i) (V i) ((m:R)-(m:R)) = Z i
        dsimp [move]
        exact Prod.ext (by grind) (by grind)
      rw [eq]; exact pins.1
    · refine ⟨b i,bo i,?_⟩
      have diff : (j:R)-(m:R) = D := by
        dsimp [D]
        rw [←right,Erdos188.OrderFacts.rule_natCast_succ]; grind
      change sqd (move (Z i) (V i) ((j:R)-(m:R))) (b i) = 4
      rw [diff]; exact pins.2

theorem probes (law : GeometricCover F) (t : Scale R) : realizable F.plane := by
  intro m hm n hn up e
  obtain ⟨W,⟨N,hwin⟩,motion,pins⟩ := make_test law t m hm n hn up e
  refine ⟨fun i => W (i+N), fun i => hwin _ (by omega), ?_, ?_, ?_, ?_⟩
  · intro j _ x s d
    exact shift_tail ((motion j).near _ _ d) N
  · intro j _ root
    exact shift_tail (pins j root) N
  · intro j _ ne
    exact shift_tail (compare_root _ _ _ _ _ F.r_pos
      (left_rate m n j F.r e up F.r_sq (motion j)) ne) N
  · intro j _ ne
    exact shift_tail (compare_root _ _ _ _ _ F.r_pos
      (right_rate m n j F.r e up F.r_sq (motion j)) ne) N

/-- The family of normalized secants at physical marks. Horizontal
    drift is common to every mark. The vertical displacement has
    the position coefficient b and step coefficient c. -/
structure ArmTraces (F : Scene R) where
  τ : List Nat → Scale R
  a : List Nat → R
  b : List Nat → R
  c : List Nat → R
  kept : ∀ T ∈ marks, ∀ i ∈ T, Tail fun k => F.K i (F.track T i k)
  jets : ∀ T ∈ marks, ∀ i ∈ T, PointJet (τ T) (F.track T i)
    (anchor R i) (a T,b T+(i:R)*c T)
  nz : ∀ T ∈ marks, ¬(a T = 0 ∧ b T = 0 ∧ c T = 0)

def ArmTraces.A (M : ArmTraces F) (T : List Nat) := M.a T+F.r*M.b T
def ArmTraces.B (M : ArmTraces F) (T : List Nat) := -M.a T+F.r*M.b T
def ArmTraces.h (M : ArmTraces F) (T : List Nat) := F.r*M.c T

theorem ArmTraces.nonzero (M : ArmTraces F) :
    ∀ T ∈ marks, ¬(M.A T = 0 ∧ M.B T = 0 ∧ M.h T = 0) := by
  rintro T ht ⟨a,b,c⟩
  unfold ArmTraces.A at a
  unfold ArmTraces.B at b
  unfold ArmTraces.h at c
  have rp := F.r_pos
  apply M.nz T ht
  have rn : F.r ≠ 0 := by grind
  have b0 := (Erdos188.OrderFacts.rule_of_mul_eq_zero (show F.r*M.b T = 0 by grind)).resolve_left rn
  exact ⟨by grind,b0,(Erdos188.OrderFacts.rule_of_mul_eq_zero c).resolve_left rn⟩

theorem trace_horizontal {i j : Nat} {a b : R}
    (pos : PointJet t Y (anchor R i) (a,b))
    (ng : i+1=j ∨ j+1=i) (right : Bool)
    (go : if right then 0 < a else a < 0) :
    Tail fun k => onSide (sqd (Y k) (anchor R j)) 4 (decide (i < j) == right) := by
  have jet := pos.dist (anchor R j)
  rcases ng with eq | eq
  · subst j
    have ev : Jet t (fun k => sqd (Y k) (anchor R (i+1))) 4 (-4*a) := by
      apply jet.cast <;> dsimp [sqd,anchor] <;> rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
    cases right <;> simp [onSide] <;> simp at go
    · exact ev.pos (by grind)
    · exact ev.neg (by grind)
  · subst i
    have ev : Jet t (fun k => sqd (Y k) (anchor R j)) 4 (4*a) := by
      apply jet.cast <;> dsimp [sqd,anchor] <;> rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
    have lt : ¬ j+1 < j := by omega
    cases right <;> simp [onSide,lt] <;> simp at go
    · exact ev.neg (by grind)
    · exact ev.pos (by grind)

theorem ArmTraces.horizontal (M : ArmTraces F) :
    HorizontalTraces F.plane (affine M.A M.B M.h) := by
  refine ⟨M.kept,fun T ht i hi z ne => (M.jets T ht i hi).avoid z ne,?_⟩
  intro T ht i hi j _ ng right go
  apply trace_horizontal (M.jets T ht i hi) ng right
  cases right <;> dsimp [affine,ArmTraces.A,ArmTraces.B] at go ⊢ <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem iter_add (a h : R) (i : Nat) : iterate (fun x => x+h) a i = a+(i:R)*h := by
  induction i with
  | zero => rw [iterate,Erdos188.OrderFacts.rule_natCast_zero]; grind
  | succ i ih => rw [iterate,ih,Erdos188.OrderFacts.rule_natCast_succ]; grind

omit [IsStrictOrderedRing R] in
theorem ArmTraces.project (M : ArmTraces F) (T : List Nat) (i : Nat) (c : Bool) :
    projected (affine M.A M.B M.h T) i c =
      sgn R c*M.a T+F.r*(M.b T+(i:R)*M.c T) := by
  cases c <;> dsimp [projected,affine,sgn,ArmTraces.A,ArmTraces.B,ArmTraces.h] <;>
    rw [iter_add] <;> grind

theorem trace_incident {i j : Nat} {a b r : R} {side c : Bool}
    (rs : r^2=3) (inc : incident side j i c)
    (pos : PointJet t Y (anchor R i) (a,b)) :
    Jet t (fun k => sqd (slot r side j) (Y k)) 4
      (-2*sgn R side*(sgn R c*a+r*b)) := by
  have h := pos.dist (slot r side j)
  have flip : (fun k => sqd (slot r side j) (Y k)) =
      (fun k => sqd (Y k) (slot r side j)) := by
    funext k; exact sqd_symm _ _
  rw [flip]
  rcases inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply h.cast <;> cases c <;> dsimp [sgn,sqd,anchor,slot] <;> grind
  · apply h.cast <;> cases side <;> dsimp [sgn,sqd,anchor,slot] <;>
      rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind

theorem ArmTraces.mirror (M : ArmTraces F) :
    MirrorTraces F.plane (geometricWitness 0 (affine M.A M.B M.h)) := by
  intro side j _ i c inc T ht hi neg sign
  have h := trace_incident F.r_sq inc (M.jets T ht i hi)
  unfold geometricWitness at sign
  rw [M.project] at sign
  change Tail fun k => onSide (sqd (slot F.r side j) (F.track T i k)) 4 (side != neg)
  cases side <;> cases neg <;> dsimp [sgn,onSide] at h sign ⊢ <;>
    first | apply h.neg; grind | apply h.pos; grind

/-- The full isolated mixed-motion obstruction in coordinates. Probe
    realization no longer needs an implicit-function theorem or an
    postulate asserting the existence of pinned trajectories. -/
theorem no_traces (law : GeometricCover F) (M : ArmTraces F) : False :=
  eight_mixed_metric F.plane M.A M.B M.h (fun _ => by grind)
    (fun _ _ _ _ => by grind) M.nonzero law.metric M.horizontal M.mirror (probes law (M.τ []))


end Coordinates
namespace Coordinates


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {f g : Nat → R} {x y : R}

/-! ## Extracting a normalized secant from a nontrivial connected arm -/

/-- Least-upper-bound property in approximation form. -/
def Complete (R : Type) [LE R] [LT R] : Prop :=
  ∀ P : R → Prop, (∃ x, P x) → (∃ M, ∀ x, P x → x ≤ M) →
    ∃ u, (∀ x, P x → x ≤ u) ∧ (∀ y, y < u → ∃ x, P x ∧ y < x)

theorem arch (complete : Complete R) (x : R) : ∃ n : Nat, x < (n:R) := by
  apply Classical.byContradiction
  intro bad
  let P := fun a : R => ∃ n : Nat, a = (n:R)
  have ub : ∀ a, P a → a ≤ x := by
    rintro _ ⟨n,rfl⟩
    have lim : ¬x < (n:R) := fun h => bad ⟨n,h⟩
    grind
  obtain ⟨u,bound,approx⟩ := complete P ⟨(0:Nat),0,rfl⟩ ⟨x,ub⟩
  obtain ⟨_,⟨n,rfl⟩,lt⟩ := approx (u-1) (by grind)
  have q := bound _ ⟨n+1,rfl⟩
  rw [Erdos188.OrderFacts.rule_natCast_succ] at q
  grind

def basicScale (complete : Complete R) : Scale R where
  val := fun i => ((i:R)+1)⁻¹
  pos := fun i => Erdos188.OrderFacts.rule_inv_pos_iff.mpr
    (by have k := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=i); grind)
  null := by
    intro ε e
    obtain ⟨n,h⟩ := arch complete ε⁻¹
    refine ⟨n,?_⟩
    intro i hi
    have q := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) n i hi
    have p : 0 < (i:R)+1 := by
      have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=i)
      grind
    have pos := Erdos188.OrderFacts.rule_inv_pos_iff.mpr p
    have w := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left
      (show ε⁻¹ < (i:R)+1 by grind) e
    have small := (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul 1 ε p).mpr (by grind)
    grind

def Later (σ : Nat → Nat) := ∀ i, i ≤ σ i

theorem Later.comp {σ τ : Nat → Nat} (a : Later σ) (b : Later τ) :
    Later (fun i => σ (τ i)) := fun i => Nat.le_trans (b i) (a (τ i))

omit [IsStrictOrderedRing R] in
theorem Lim.subseq (h : Lim f x) {σ : Nat → Nat} (w : Later σ) :
    Lim (fun i => f (σ i)) x := by
  intro ε e
  obtain ⟨n,a⟩ := h ε e
  exact ⟨n,fun i hi => a _ (Nat.le_trans hi (w i))⟩

theorem Lim.unique (h : Lim f x) (k : Lim f y) : x = y := by
  rcases Std.lt_trichotomy x y with l | eq | r
  · obtain ⟨i,hi,hj⟩ := ((h.below ((x+y)/2) (by grind)).both
      (k.above ((x+y)/2) (by grind))).pick
    grind
  · exact eq
  · obtain ⟨i,hi,hj⟩ := ((k.below ((x+y)/2) (by grind)).both
      (h.above ((x+y)/2) (by grind))).pick
    grind

theorem subsequence (complete : Complete R) (f : Nat → R)
    (bound : ∀ n, -1 ≤ f n ∧ f n ≤ 1) :
    ∃ σ : Nat → Nat, Later σ ∧ ∃ x, Lim (fun n => f (σ n)) x := by
  let P := fun y : R => ∀ n, ∃ k, n ≤ k ∧ y < f k
  have lo : P (-2) := fun n => ⟨n,Nat.le_refl _,by have := bound n; grind⟩
  have hi : ∀ x, P x → x ≤ 1 := by
    intro x h
    obtain ⟨k,_,lt⟩ := h 0
    have := bound k
    grind
  obtain ⟨u,ub,approx⟩ := complete P ⟨_,lo⟩ ⟨1,hi⟩
  let t := basicScale complete
  have choose (n : Nat) : ∃ k, n ≤ k ∧ u-t.val n < f k ∧ f k < u+t.val n := by
    have p := t.pos n
    obtain ⟨y,h,l⟩ := approx (u-t.val n) (by grind)
    have tail : ∃ M, ∀ k, M ≤ k → f k < u+t.val n := by
      apply Classical.byContradiction
      intro bad
      have up : P (u+t.val n/2) := by
        intro M
        apply Classical.byContradiction
        intro no
        apply bad
        exact ⟨M,fun k hk => by
          have ng : ¬u+t.val n/2 < f k := fun e => no ⟨k,hk,e⟩
          grind⟩
      have := ub _ up
      grind
    obtain ⟨M,last⟩ := tail
    obtain ⟨k,hk,lt⟩ := h (max M n)
    exact ⟨k,by omega,by grind,last k (by omega)⟩
  let σ := fun n => Classical.choose (choose n)
  have step (n) := Classical.choose_spec (choose n)
  refine ⟨σ,fun n => (step n).1,u,?_⟩
  intro ε e
  apply (t.null.below _ e).map
  intro n hn
  have here : u-t.val n < f (σ n) ∧ f (σ n) < u+t.val n := (step n).2
  grind

variable {z w : R} {u v : Nat → R}

def sphere (x y z w : R) := x^2+y^2+z^2+w^2 = 1

theorem sq_bound {a : R} (h : a^2 ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · apply Classical.byContradiction
    intro bad
    have n : 1 < -a := by grind
    have i := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right n (show 0 < -a by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have n : 1 < a := by grind
    have i := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right n (show 0 < a by grind)
    grind

theorem sphere_bounds (h : sphere x y z w) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1) ∧ (-1 ≤ w ∧ w ≤ 1) := by
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=x)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=y)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:=z)
  have d := Erdos188.OrderFacts.rule_sq_nonneg (a:=w)
  unfold sphere at h
  exact ⟨sq_bound (by grind),sq_bound (by grind),sq_bound (by grind),sq_bound (by grind)⟩

theorem sphere_subsequence (complete : Complete R)
    (on : ∀ n, sphere (f n) (g n) (u n) (v n)) :
    ∃ σ, Later σ ∧ ∃ a b c d, Lim (fun n => f (σ n)) a ∧ Lim (fun n => g (σ n)) b ∧
      Lim (fun n => u (σ n)) c ∧ Lim (fun n => v (σ n)) d ∧ sphere a b c d := by
  have h (n) := sphere_bounds (on n)
  obtain ⟨s,hs,a,A⟩ := subsequence complete f (fun n => (h n).1)
  obtain ⟨t,ht,b,B⟩ := subsequence complete (fun n => g (s n)) (fun n => (h _).2.1)
  obtain ⟨p,hp,c,C⟩ := subsequence complete (fun n => u (s (t n))) (fun n => (h _).2.2.1)
  obtain ⟨q,hq,d,D⟩ := subsequence complete (fun n => v (s (t (p n)))) (fun n => (h _).2.2.2)
  have i := A.subseq (ht.comp (hp.comp hq))
  have j := B.subseq (hp.comp hq)
  have k := C.subseq hq
  refine ⟨_,hs.comp (ht.comp (hp.comp hq)),a,b,c,d,i,j,k,D,?_⟩
  have hlim := ((i.square.add j.square).add k.square).add D.square
  exact hlim.unique ((Lim.const 1).same (fun n => on _))

theorem sphere_normalize (t : R) (positive : 0 < t) (h : t^2=x^2+y^2+z^2+w^2) :
    sphere (x*t⁻¹) (y*t⁻¹) (z*t⁻¹) (w*t⁻¹) := by
  unfold sphere
  calc
    _ = (x^2+y^2+z^2+w^2)*(t⁻¹)^2 := by grind
    _ = 1 := by rw [←h]; grind

theorem null_short (t : Scale R) (h : ∀ i, 0 < f i ∧ (f i)^2 < (t.val i)^2) :
    Lim f 0 := by
  intro ε e
  apply (t.null.below _ e).map
  intro i lt
  obtain ⟨p,q⟩ := h i
  have r := t.pos i
  by_cases a : t.val i < f i
  · have b := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left a p
    have c := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right a r
    grind
  · grind

theorem jet_normalize (t : Scale R) (x : R)
    (h : Lim (fun i => (f i-x)*(t.val i)⁻¹) y) : Jet t f x y := by
  refine ⟨?_,h⟩
  have r := (h.mul_zero t.null).add (Lim.const x)
  rw [show (0:R)+x=x by grind] at r
  apply r.same
  intro i
  have := t.pos i
  grind

abbrev State (R : Type) := Pt R × Pt R
def start (R : Type) [Field R] : State R := ((0,0),(2,0))
def markAt (P : State R) (j : Nat) := window P.1 P.2 j
def energy (P : State R) : R :=
  (P.1.1-0)^2 + (P.1.2-0)^2 + (P.2.1-2)^2 + (P.2.2-0)^2

structure StateLim (u : Nat → State R) (p : State R) : Prop where
  x : Lim (fun i => (u i).1.1) p.1.1
  y : Lim (fun i => (u i).1.2) p.1.2
  v : Lim (fun i => (u i).2.1) p.2.1
  w : Lim (fun i => (u i).2.2) p.2.2

def StateOpen (U : State R → Prop) :=
  ∀ p, U p → ∀ u, StateLim u p → Tail fun i => U (u i)

/-- No separation by two sequentially open sets. In real coordinates
    this is the usual connectedness definition. -/
def Joined (S : State R → Prop) :=
  ∀ U V : State R → Prop, StateOpen U → StateOpen V →
    (∀ p, S p → U p ∨ V p) → (∀ p, S p → U p → V p → False) →
    ∀ p q, S p → S q → U p → V q → False

structure GenuineArm (C : Pt R → Prop) (T : List Nat) (S : State R → Prop) : Prop where
  connected : Joined S
  through : S (start R)
  nontrivial : ∃ p, S p ∧ p ≠ start R
  unit : ∀ p, S p → norm2 p.2 = 4
  kept : ∀ p, S p → ∀ j ∈ T, C (markAt p j)

theorem point_continuity (z : Pt R) {Y : Nat → Pt R} {p : Pt R}
    (a : Lim (fun i => (Y i).1) p.1) (b : Lim (fun i => (Y i).2) p.2) :
    Lim (fun i => sqd (Y i) z) (sqd p z) :=
  (a.sub (Lim.const z.1)).square.add (b.sub (Lim.const z.2)).square

variable {S : State R → Prop} {C O : Pt R → Prop} {T : List Nat}

theorem moving_distance (j : Nat) (o : Pt R) {u : Nat → State R} {p : State R}
    (a : StateLim u p) : Lim (fun i => sqd (markAt (u i) j) o) (sqd (markAt p j) o) :=
  point_continuity o (Y:=fun i => markAt (u i) j) (p:=markAt p j)
    (a.x.add ((Lim.const (j:R)).mul a.v)) (a.y.add ((Lim.const (j:R)).mul a.w))

theorem energy_cont {u : Nat → State R} {p : State R}
    (a : StateLim u p) : Lim (fun i => energy (u i)) (energy p) :=
  (((a.x.sub (Lim.const 0)).square.add (a.y.sub (Lim.const 0)).square).add
    (a.v.sub (Lim.const 2)).square).add (a.w.sub (Lim.const 0)).square

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem start_energy : energy (start R) = 0 := by
  dsimp [energy,start]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem start_marks (i : Nat) : markAt (start R) i = anchor R i := by
  dsimp [markAt,start,window,anchor]
  exact Prod.ext (by grind) (by grind)

theorem positive_energy {p : State R} (h : p ≠ start R) :
    0 < energy p := by
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1.1-0)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1.2-0)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.1-2)
  have d := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.2-0)
  apply Classical.byContradiction
  intro bad
  unfold energy at bad
  have x : p.1.1 - 0 = 0 := by
    apply Classical.byContradiction; intro e; have := Erdos188.OrderFacts.rule_sq_pos e; grind
  have y : p.1.2 - 0 = 0 := by
    apply Classical.byContradiction; intro e; have := Erdos188.OrderFacts.rule_sq_pos e; grind
  have z : p.2.1 - 2 = 0 := by
    apply Classical.byContradiction; intro e; have := Erdos188.OrderFacts.rule_sq_pos e; grind
  have w : p.2.2 - 0 = 0 := by
    apply Classical.byContradiction; intro e; have := Erdos188.OrderFacts.rule_sq_pos e; grind
  apply h
  dsimp [start]
  exact Prod.ext (Prod.ext (by grind) (by grind)) (Prod.ext (by grind) (by grind))

theorem GenuineArm.arbitrarily_close (arm : GenuineArm C T S) (ε : R) (pe : 0 < ε) :
    ∃ p, S p ∧ 0 < energy p ∧ energy p < ε := by
  obtain ⟨q,sq,ne⟩ := arm.nontrivial
  by_cases lt : energy q < ε
  · exact ⟨q,sq,positive_energy ne,lt⟩
  apply Classical.byContradiction
  intro bad
  let U := fun p : State R => energy p < ε
  let V := fun p : State R => 0 < energy p
  have a : StateOpen U := fun _ h _ c => (energy_cont c).below _ h
  have b : StateOpen V := fun _ h _ c => (energy_cont c).above _ h
  exact arm.connected U V a b
    (fun p _ => by unfold U V; grind)
    (fun p sp h k => bad ⟨p,sp,k,h⟩)
    _ _ arm.through sq (by unfold U; rw [start_energy]; exact pe) (positive_energy ne)

/-- Equal side of every open-anchor circle. This equivalence relation
    suffices in place of constructing connected components of C. -/
def cell (C O : Pt R → Prop) (j : Nat) (z : Pt R) :=
  C z ∧ ∀ o, O o → (sqd z o < 4 ↔ sqd (anchor R j) o < 4)

/-- Core closed-envelope inputs used by the local argument. No
    non-straddling, pinning, arm velocity or circle-bound inputs. -/
structure Envelope (C O : Pt R → Prop) : Prop where
  dense : ∀ z, C z → accessible O z
  excludes : ∀ z o, C z → O o → sqd z o ≠ 4
  cover : ∀ a v : Pt R, norm2 v = 4 → ∃ j < 8, C (window a v j)

theorem no_straddle (complete : Complete R) (env : Envelope C O)
    (j : Nat) (z a b : Pt R)
    (cz : C z) (ca : cell C O j a) (cb : cell C O j b)
    (u : sqd z a < 4) (v : 4 < sqd z b) : False := by
  obtain ⟨Y,h,p⟩ := open_approx (basicScale complete) (env.dense _ cz)
  obtain ⟨k,v1,v2⟩ := (((p.dist a).lim.below _ u).both ((p.dist b).lim.above _ v)).pick
  rw [sqd_symm] at v1 v2
  have z1 := (ca.2 _ (h k)).mp v1
  have z2 := (cb.2 _ (h k)).mpr z1
  exact Std.lt_irrefl (Std.lt_trans v2 z2)

theorem GenuineArm.to_cell (env : Envelope C O) (arm : GenuineArm C T S)
    {p : State R} (hp : S p) {j : Nat} (hj : j ∈ T) :
    cell C O j (markAt p j) := by
  refine ⟨arm.kept _ hp j hj,?_⟩
  intro o ho
  let U := fun p : State R => sqd (markAt p j) o < 4
  let V := fun p : State R => 4 < sqd (markAt p j) o
  have a : StateOpen U := fun _ h _ c => (moving_distance j o c).below _ h
  have b : StateOpen V := fun _ h _ c => (moving_distance j o c).above _ h
  have split (p) (h : S p) : U p ∨ V p := by
    have ne := env.excludes _ _ (arm.kept p h j hj) ho
    unfold U V
    grind
  have sep := arm.connected U V a b split
    (fun _ _ l r => Std.lt_irrefl (Std.lt_trans l r))
  rw [← start_marks j]
  constructor
  · intro l
    exact (split _ arm.through).resolve_right (sep _ _ hp arm.through l)
  · intro l
    exact (split _ hp).resolve_right (sep _ _ arm.through hp l)

structure Motion (R : Type) [Field R] [LT R] where
  scale : Scale R
  state : Nat → State R
  a : R
  b : R
  c : R

structure Secant (S : State R → Prop) (M : Motion R) : Prop where
  member : ∀ k, S (M.state k)
  base : PointJet M.scale (fun n => (M.state n).1) (0,0) (M.a,M.b)
  step : PointJet M.scale (fun n => (M.state n).2) (2,0) (0,M.c)
  nz : ¬(M.a = 0 ∧ M.b = 0 ∧ M.c = 0)

theorem Secant.mark {M : Motion R} (s : Secant S M) (i : Nat) :
    PointJet M.scale (fun k => markAt (M.state k) i) (anchor R i)
      (M.a,M.b+(i:R)*M.c) := by
  have k := Jet.const M.scale (i:R)
  constructor
  · apply (s.base.fst.add (k.mul s.step.fst)).cast <;> dsimp [anchor] <;> grind
  · apply (s.base.snd.add (k.mul s.step.snd)).cast <;> dsimp [anchor] <;> grind

theorem step_derivative_zero {t : Scale R} {V : Nat → Pt R} {c d : R}
    (a : PointJet t V (2,0) (c,d)) (h : ∀ i, norm2 (V i) = 4) : c = 0 := by
  have p : Jet t (fun i => norm2 (V i)) 4 (4*c) :=
    (a.fst.square.add a.snd.square).cast (by grind) (by grind)
  rcases Std.lt_trichotomy (4*c) 0 with l | e | r
  · obtain ⟨i,hi⟩ := (p.neg l).pick
    have := h i
    grind
  · grind
  · obtain ⟨i,hi⟩ := (p.pos r).pick
    have := h i
    grind

theorem extract_secant (complete : Complete R) (s : Root R) (arm : GenuineArm C T S) :
    ∃ M, Secant S M := by
  let t := basicScale complete
  have close (n) := arm.arbitrarily_close _
    (Erdos188.OrderFacts.rule_sq_pos (show t.val n ≠ 0 by have := t.pos n; grind))
  let P := fun n => Classical.choose (close n)
  have hp (n) : S (P n) ∧ 0 < energy (P n) ∧ energy (P n) < (t.val n)^2 :=
    Classical.choose_spec (close n)
  let r := fun n => s.root (energy (P n))
  have rp (n) : 0 < r n := s.positive _ (hp n).2.1
  have rs (n) : (r n)^2 = energy (P n) := s.square _ (hp n).2.1
  have rn : Lim r 0 := by
    apply null_short t
    intro i
    exact ⟨rp i,by rw [rs]; exact (hp i).2.2⟩
  have sn (n) : sphere (((P n).1.1-0)*(r n)⁻¹) (((P n).1.2-0)*(r n)⁻¹)
      (((P n).2.1-2)*(r n)⁻¹) (((P n).2.2-0)*(r n)⁻¹) :=
    sphere_normalize _ (rp n) (rs n)
  obtain ⟨σ,hσ,a,b,d,c,A,B,D,E,unit⟩ := sphere_subsequence complete sn
  let scale : Scale R := ⟨fun n => r (σ n),fun n => rp _,rn.subseq hσ⟩
  let Q := fun n => P (σ n)
  have base : PointJet scale (fun n => (Q n).1) (0,0) (a,b) :=
    ⟨jet_normalize scale _ A, jet_normalize scale _ B⟩
  have step : PointJet scale (fun n => (Q n).2) (2,0) (d,c) :=
    ⟨jet_normalize scale _ D, jet_normalize scale _ E⟩
  have hz : d = 0 := step_derivative_zero step (fun n => arm.unit _ (hp _).1)
  subst d
  refine ⟨⟨scale,Q,a,b,c⟩,fun n => (hp _).1,base,step,?_⟩
  change ¬(a=0 ∧ b=0 ∧ c=0)
  unfold sphere at unit
  grind

/-- The positive square-root interface used in the coordinate formulas
    follows from completeness, rather than being an additional assumption. -/
theorem sqrt_exists (complete : Complete R) (x : R) (p : 0 < x) :
    ∃ a : R, 0 < a ∧ a^2=x := by
  let P := fun a : R => 0 < a ∧ a^2 ≤ x
  have nonempty : ∃ a, P a := by
    by_cases one : 1 ≤ x
    · exact ⟨1,by unfold P; grind⟩
    · have w := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left (show x < 1 by grind) p
      exact ⟨x,by unfold P; grind⟩
  have bounded : ∀ a, P a → a ≤ x+1 := by
    rintro a ⟨ap,b⟩
    by_cases h : a < 1
    · grind
    · have z := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left
        (show 1 ≤ a by grind) (show 0 ≤ a by grind)
      grind
  obtain ⟨u,ub,approx⟩ := complete P nonempty ⟨_,bounded⟩
  obtain ⟨y,hy⟩ := nonempty
  have up : 0 < u := by have := hy.1; have := ub _ hy; grind
  refine ⟨u,up,?_⟩
  let t := basicScale complete
  rcases Std.lt_trichotomy (u^2) x with l | eq | r
  · have h : Lim (fun n => (u+t.val n)^2) (u^2) := by
      simpa [show u+(0:R)=u by grind] using ((Lim.const u).add t.null).square
    obtain ⟨n,b⟩ := (h.below _ l).pick
    have a := t.pos n
    have w := ub (u+t.val n) ⟨by grind,by grind⟩
    grind
  · exact eq
  · have h : Lim (fun n => (u-t.val n)^2) (u^2) := by
      simpa [show u-(0:R)=u by grind] using ((Lim.const u).sub t.null).square
    obtain ⟨n,b,c⟩ := ((h.above _ r).both (t.null.below _ up)).pick
    obtain ⟨v,⟨vp,vs⟩,lt⟩ := approx (u-t.val n) (by have := t.pos n; grind)
    have b₁ := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left lt (show 0 < u-t.val n by grind)
    have b₂ := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right lt vp
    grind

theorem root_exists (complete : Complete R) : Nonempty (Root R) := by
  have choose (x : R) : ∃ a, 0 < x → 0 < a ∧ a^2=x := by
    by_cases p : 0 < x
    · obtain ⟨a,h⟩ := sqrt_exists complete x p
      exact ⟨a,fun _ => h⟩
    · exact ⟨0,fun e => False.elim (p e)⟩
  exact ⟨⟨fun x => Classical.choose (choose x),
    fun x h => (Classical.choose_spec (choose x) h).1,
    fun x h => (Classical.choose_spec (choose x) h).2⟩⟩

theorem each_mark (j : Nat) (hj : j < 9) : ∃ T ∈ marks, j ∈ T := by
  have test : (List.range 9).all (fun j => marks.any (fun T => T.contains j)) = true := by decide
  have ok := List.all_eq_true.mp test j (List.mem_range.mpr hj)
  simpa [List.any_eq_true] using ok

/-- Every connected arm supplies its own normalized first-order data.
    The retained marks belonging to different arms lie in common cells
    constructed using only the open-anchor cuts. -/
theorem no_connected_mixed_arms (complete : Complete R)
    (env : Envelope C O)
    (arms : ∀ T ∈ marks, ∃ S, GenuineArm C T S) : False := by
  obtain ⟨root⟩ := root_exists complete
  have marksC (j : Nat) (hj : j < 9) : C (anchor R j) := by
    obtain ⟨T,ht,hj⟩ := each_mark j hj
    obtain ⟨S,arm⟩ := arms T ht
    rw [←start_marks]
    exact arm.kept _ arm.through _ hj
  have choose (T : List Nat) :
      ∃ M : Motion R, T ∈ marks → ∃ S, GenuineArm C T S ∧ Secant S M := by
    by_cases h : T ∈ marks
    · obtain ⟨S,arm⟩ := arms T h
      obtain ⟨M,sec⟩ := extract_secant complete root arm
      exact ⟨M,fun _ => ⟨S,arm,sec⟩⟩
    · exact ⟨⟨basicScale complete,fun _ => start R,0,0,0⟩,fun e => False.elim (h e)⟩
  let M := fun T => Classical.choose (choose T)
  have good T (h : T ∈ marks) : ∃ S, GenuineArm C T S ∧ Secant S (M T) :=
    Classical.choose_spec (choose T) h
  let F : Scene R :=
    ⟨C,O,cell C O,fun T i k => markAt ((M T).state k) i,root⟩
  have law : GeometricCover F :=
    ⟨fun j hj => ⟨marksC j hj,fun _ _ => Iff.rfl⟩,fun _ _ _ h => h.1,
      fun j hj => env.dense _ (marksC j hj),env.excludes,
      fun j _ => no_straddle complete env j,env.cover⟩
  apply no_traces law
  refine ⟨fun T => (M T).scale, fun T => (M T).a, fun T => (M T).b, fun T => (M T).c,
    ?_,?_,?_⟩
  · intro T ht i hi
    obtain ⟨_,arm,sec⟩ := good T ht
    exact ⟨0,fun k _ => arm.to_cell env (sec.member k) hi⟩
  · intro T ht i _
    obtain ⟨_,_,sec⟩ := good T ht
    exact sec.mark i
  · intro T ht
    obtain ⟨_,_,sec⟩ := good T ht
    exact sec.nz


end Coordinates
namespace Coordinates


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ## Removing the coordinate normalization

The map below sends the unit direction v to (2,0) and origin p to
(0,0), so that the preceding result applies verbatim. The final
theorem uses actual unit length and arbitrary base configuration. -/

def rotate (v z : Pt R) : Pt R :=
  (2*(v.1*z.1+v.2*z.2),2*(v.1*z.2-v.2*z.1))

def normalPoint (P : State R) (z : Pt R) : Pt R :=
  rotate P.2 (z.1-P.1.1,z.2-P.1.2)

def normalState (P Q : State R) : State R :=
  (normalPoint P Q.1, rotate P.2 Q.2)

def imageOf {A B : Type} (f : A → B) (S : A → Prop) (z : B) : Prop := ∃ a, S a ∧ f a = z

variable {P Q : State R} {a v : Pt R} {C O : Pt R → Prop} {T : List Nat}

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem rotate_norm (v z : Pt R) : norm2 (rotate v z) = 4*norm2 v*norm2 z := by
  dsimp [rotate,norm2]; grind

theorem normal_dist (u : norm2 P.2 = 1) (a b : Pt R) :
    sqd (normalPoint P a) (normalPoint P b) = 4*sqd a b := by
  calc
    _ = 4*norm2 P.2*sqd a b := by dsimp [sqd,normalPoint,rotate,norm2]; grind
    _ = _ := by rw [u]; grind

theorem mark_normal (P Q : State R) (i : Nat) :
    normalPoint P (markAt Q i) = markAt (normalState P Q) i := by
  dsimp [normalPoint,normalState,markAt,window,rotate]
  exact Prod.ext (by grind) (by grind)

theorem normal_start (u : norm2 P.2 = 1) : normalState P P = start R := by
  dsimp [normalState,normalPoint,start,rotate]
  unfold norm2 at u
  exact Prod.ext (Prod.ext (by grind) (by grind)) (Prod.ext (by grind) (by grind))

end Algebra

def unrotate (v z : Pt R) : Pt R :=
  ((v.1*z.1-v.2*z.2)*2⁻¹,(v.1*z.2+v.2*z.1)*2⁻¹)

def unnormal (P : State R) (z : Pt R) : Pt R :=
  (P.1.1+(unrotate P.2 z).1,P.1.2+(unrotate P.2 z).2)

theorem encode_decode (u : norm2 v = 1) (z : Pt R) : rotate v (unrotate v z) = z := by
  unfold norm2 at u
  dsimp [rotate,unrotate]
  exact Prod.ext (by grind) (by grind)

theorem decode_encode (u : norm2 v = 1) (z : Pt R) : unrotate v (rotate v z) = z := by
  unfold norm2 at u
  dsimp [rotate,unrotate]
  exact Prod.ext (by grind) (by grind)

theorem normal_surj (u : norm2 P.2 = 1) (z : Pt R) : normalPoint P (unnormal P z) = z := by
  have eq : ((unnormal P z).1-P.1.1,(unnormal P z).2-P.1.2) = unrotate P.2 z := by
    dsimp [unnormal]; exact Prod.ext (by grind) (by grind)
  rw [normalPoint,eq,encode_decode u]

theorem normal_inj (u : norm2 P.2 = 1) (e : normalState P Q = start R) : Q = P := by
  have ed : rotate P.2 (Q.1.1-P.1.1,Q.1.2-P.1.2) = rotate P.2 (P.1.1-P.1.1,P.1.2-P.1.2) :=
    congrArg Prod.fst (e.trans (normal_start u).symm)
  have ev : rotate P.2 Q.2 = rotate P.2 P.2 := congrArg Prod.snd (e.trans (normal_start u).symm)
  have a := congrArg (unrotate P.2) ed
  have b := congrArg (unrotate P.2) ev
  rw [decode_encode u,decode_encode u] at a b
  exact Prod.ext (Prod.ext (by grind) (by grind)) b

theorem continuous_rotate (v : Pt R) {z : Nat → Pt R}
    (hx : Lim (fun i => (z i).1) a.1) (hy : Lim (fun i => (z i).2) a.2) :
    Lim (fun i => (rotate v (z i)).1) (rotate v a).1 ∧
    Lim (fun i => (rotate v (z i)).2) (rotate v a).2 :=
  ⟨(Lim.const 2).mul (((Lim.const v.1).mul hx).add ((Lim.const v.2).mul hy)),
   (Lim.const 2).mul (((Lim.const v.1).mul hy).sub ((Lim.const v.2).mul hx))⟩

theorem continuous_normal (P : State R) {z : Nat → Pt R}
    (hx : Lim (fun i => (z i).1) a.1) (hy : Lim (fun i => (z i).2) a.2) :
    Lim (fun i => (normalPoint P (z i)).1) (normalPoint P a).1 ∧
    Lim (fun i => (normalPoint P (z i)).2) (normalPoint P a).2 :=
  continuous_rotate P.2 (a:=(a.1-P.1.1,a.2-P.1.2))
    (z:=fun i => ((z i).1-P.1.1,(z i).2-P.1.2))
    (hx.sub (Lim.const P.1.1)) (hy.sub (Lim.const P.1.2))

theorem continuous_state (P : State R) {seq : Nat → State R} (h : StateLim seq Q) :
    StateLim (fun i => normalState P (seq i)) (normalState P Q) := by
  have x := continuous_normal P (a:=Q.1) (z:=fun i => (seq i).1) h.x h.y
  have y := continuous_rotate P.2 (a:=Q.2) (z:=fun i => (seq i).2) h.v h.w
  exact ⟨x.1,x.2,y.1,y.2⟩

theorem connected_image {S : State R → Prop} (h : Joined S) (P : State R) :
    Joined (imageOf (normalState P) S) := by
  rintro U V hu hv both none _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ u v
  exact h (fun z => U (normalState P z)) (fun z => V (normalState P z))
    (fun _ h _ c => hu _ h _ (continuous_state P c))
    (fun _ h _ c => hv _ h _ (continuous_state P c))
    (fun z hz => both _ ⟨z,hz,rfl⟩) (fun z hz => none _ ⟨z,hz,rfl⟩) _ _ hp hq u v

theorem normal_accessible (complete : Complete R) (P : State R) (h : accessible O a) :
    accessible (imageOf (normalPoint P) O) (normalPoint P a) := by
  obtain ⟨Y,o,seq⟩ := open_approx (basicScale complete) h
  have q := continuous_normal P (a:=a) (z:=Y) seq.fst.lim seq.snd.lim
  intro ε e
  obtain ⟨i,⟨p,u⟩,t⟩ := ((q.1 ε e).both (q.2 ε e)).pick
  exact ⟨_,⟨Y i,o i,rfl⟩,p,u,t⟩

/-- Original scale, with no position or orientation fixed. -/
structure UnitEnvelope (C O : Pt R → Prop) : Prop where
  dense : ∀ z, C z → accessible O z
  excludes : ∀ z o, C z → O o → sqd z o ≠ 1
  cover : ∀ a v : Pt R, norm2 v = 1 → ∃ j < 8, C (window a v j)

structure UnitArm (C : Pt R → Prop) (P : State R) (T : List Nat)
    (S : State R → Prop) : Prop where
  connected : Joined S
  through : S P
  nontrivial : ∃ p, S p ∧ p ≠ P
  unit : ∀ p, S p → norm2 p.2 = 1
  kept : ∀ p, S p → ∀ j ∈ T, C (markAt p j)

theorem normal_envelope (complete : Complete R) (h : UnitEnvelope C O) (u : norm2 P.2=1) :
    Envelope (imageOf (normalPoint P) C) (imageOf (normalPoint P) O) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact normal_accessible complete P (h.dense _ hz)
  · rintro _ _ ⟨z,hz,rfl⟩ ⟨o,ho,rfl⟩ e
    rw [normal_dist u] at e
    exact h.excludes z o hz ho (by grind)
  · intro x v hv
    have d : norm2 (unrotate P.2 v) = 1 := by
      have eq := rotate_norm P.2 (unrotate P.2 v)
      rw [encode_decode u,u,hv] at eq
      grind
    obtain ⟨j,hj,hc⟩ := h.cover (unnormal P x) _ d
    refine ⟨j,hj,_,hc,?_⟩
    change normalPoint P (markAt (unnormal P x, unrotate P.2 v) j) = _
    rw [mark_normal]
    change window (normalPoint P (unnormal P x)) (rotate P.2 (unrotate P.2 v)) j = _
    rw [normal_surj u,encode_decode u]

theorem normal_arm {S : State R → Prop} (arm : UnitArm C P T S) :
    GenuineArm (imageOf (normalPoint P) C) T (imageOf (normalState P) S) := by
  have u := arm.unit _ arm.through
  refine ⟨connected_image arm.connected _,⟨P,arm.through,normal_start u⟩,?_,?_,?_⟩
  · obtain ⟨q,m,ne⟩ := arm.nontrivial
    exact ⟨_,⟨q,m,rfl⟩,fun eq => ne (normal_inj u eq)⟩
  · rintro _ ⟨q,m,rfl⟩
    change norm2 (rotate P.2 q.2) = 4
    rw [rotate_norm,u,arm.unit _ m]; grind
  · rintro _ ⟨q,m,rfl⟩ j hj
    exact ⟨_,arm.kept _ m _ hj,mark_normal P q j⟩

/-- Local §7 obstruction, now with the original unit of length. -/
theorem no_unit_mixed_arms (complete : Complete R) (h : UnitEnvelope C O)
    (arms : ∀ T ∈ marks, ∃ S, UnitArm C P T S) : False := by
  obtain ⟨T,ht,_⟩ := each_mark 0 (by decide)
  obtain ⟨S,a⟩ := arms _ ht
  apply no_connected_mixed_arms complete (normal_envelope complete h (a.unit _ a.through))
  intro U hu
  obtain ⟨_,arm⟩ := arms U hu
  exact ⟨_,normal_arm arm⟩



end Coordinates
end Erdos188.Mixed
