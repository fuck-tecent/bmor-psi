import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Finite-state recognition of the ordinary/carryless equality from the OEIS notes.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic

def bitNat : Bool → Nat
  | false => 0
  | true => 1

def bitMask (b : Bool) (x : Nat) : Nat :=
  match b with
  | false => 0
  | true => x

def bitOfNat (n : Nat) : Bool :=
  decide (n % 2 = 1)

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bs => bitNat b + 2 * bitsValue bs

def ordinaryBits (k : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => bitNat b * k + 2 * ordinaryBits k bs

def carrylessBits (m : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.xor (bitMask b m) (Nat.shiftLeft (carrylessBits m bs) 1)

def bitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else bitOfNat n :: bitsAux fuel (n / 2)

def bitsOf (n : Nat) : List Bool :=
  bitsAux (n + 1) n

def carrylessMul (m i : Nat) : Nat :=
  carrylessBits m (bitsOf i)

def S (k m i : Nat) : Prop :=
  k * i = carrylessMul m i

def step (k m : Nat) (p : Nat × Nat) (b : Bool) : Option (Nat × Nat) :=
  let u := p.1 + bitNat b * k
  let v := Nat.xor p.2 (bitMask b m)
  if u % 2 = v % 2 then some (u / 2, v / 2) else none

def scan (k m : Nat) : List Bool → Nat × Nat → Bool
  | [], p => decide (p.1 = p.2)
  | b :: bs, p =>
    let u := p.1 + bitNat b * k
    let v := Nat.xor p.2 (bitMask b m)
    if u % 2 = v % 2 then scan k m bs (u / 2, v / 2) else false

theorem bitNat_bitOfNat (n : Nat) : bitNat (bitOfNat n) = n % 2 := by
  unfold bitOfNat
  by_cases h : n % 2 = 1
  · simp [h, bitNat]
  · have h0 : n % 2 = 0 := by omega
    simp [h, h0, bitNat]

theorem bitsValue_bitsAux (fuel n : Nat) (h : n ≤ fuel) :
    bitsValue (bitsAux fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [bitsAux, bitsValue]
    | succ n =>
      have htail : (n + 1) / 2 ≤ fuel := by omega
      have hrec : bitsValue (bitsAux fuel ((n + 1) / 2)) = (n + 1) / 2 :=
        ih ((n + 1) / 2) htail
      simp [bitsAux, bitsValue, hrec, bitNat_bitOfNat]
      try omega

theorem bitsValue_bitsOf (n : Nat) : bitsValue (bitsOf n) = n := by
  dsimp [bitsOf]
  apply bitsValue_bitsAux
  omega

theorem ordinaryBits_eq_mul (k : Nat) (bs : List Bool) :
    ordinaryBits k bs = k * bitsValue bs := by
  induction bs with
  | nil =>
    simp [ordinaryBits, bitsValue]
  | cons b bs ih =>
    cases b <;> simp [ordinaryBits, bitsValue, bitNat, ih] <;> ring

theorem xor_shift_one_mod (v b : Nat) :
    (Nat.xor v (Nat.shiftLeft b 1)) % 2 = v % 2 := by
  change (v ^^^ (b <<< 1)) % 2 = v % 2
  rw [Nat.xor_mod_two_eq, Nat.shiftLeft_eq, pow_one]
  omega

theorem xor_shift_one_div (v b : Nat) :
    (Nat.xor v (Nat.shiftLeft b 1)) / 2 = Nat.xor (v / 2) b := by
  change (v ^^^ (b <<< 1)) / 2 = (v / 2) ^^^ b
  rw [Nat.xor_div_two, Nat.shiftLeft_eq, pow_one, Nat.mul_div_cancel _ (by decide)]
  all_goals rfl

theorem add_two_eq_xor_shift_iff (u v a b : Nat) :
    u + 2 * a = Nat.xor v (Nat.shiftLeft b 1) ↔
      u % 2 = v % 2 ∧ u / 2 + a = Nat.xor (v / 2) b := by
  have hmod := xor_shift_one_mod v b
  have hdiv := xor_shift_one_div v b
  rw [← hmod, ← hdiv]
  omega

theorem scan_eq_true_iff (k m : Nat) (bs : List Bool) (c d : Nat) :
    scan k m bs (c, d) = true ↔
      c + ordinaryBits k bs = Nat.xor d (carrylessBits m bs) := by
  induction bs generalizing c d with
  | nil =>
    simp [scan, ordinaryBits, carrylessBits]
  | cons b bs ih =>
    let u := c + bitNat b * k
    let v := Nat.xor d (bitMask b m)
    have hres :
        c + ordinaryBits k (b :: bs) = Nat.xor d (carrylessBits m (b :: bs)) ↔
          u + 2 * ordinaryBits k bs =
            Nat.xor v (Nat.shiftLeft (carrylessBits m bs) 1) := by
      have hleft :
          c + ordinaryBits k (b :: bs) = u + 2 * ordinaryBits k bs := by
        dsimp [ordinaryBits, u]
        omega
      have hright :
          Nat.xor d (carrylessBits m (b :: bs)) =
            Nat.xor v (Nat.shiftLeft (carrylessBits m bs) 1) := by
        dsimp [carrylessBits, v]
        rw [← Nat.xor_assoc]
      rw [hleft, hright]
    change (if u % 2 = v % 2 then
        scan k m bs (u / 2, v / 2) else false) = true ↔
      c + ordinaryBits k (b :: bs) = Nat.xor d (carrylessBits m (b :: bs))
    rw [hres, add_two_eq_xor_shift_iff]
    by_cases h : u % 2 = v % 2
    · simp [h, ih]
    · simp [h]

theorem scan_start_iff (k m : Nat) (bs : List Bool) :
    scan k m bs (0, 0) = true ↔ k * bitsValue bs = carrylessBits m bs := by
  rw [scan_eq_true_iff]
  simp [ordinaryBits_eq_mul]

theorem S_iff_scan (k m i : Nat) :
    S k m i ↔ scan k m (bitsOf i) (0, 0) = true := by
  unfold S carrylessMul
  rw [scan_start_iff, bitsValue_bitsOf]

theorem S_zero (k m : Nat) : S k m 0 := by
  simp [S, carrylessMul, bitsOf, bitsAux, carrylessBits]

theorem scan_nil_start (k m : Nat) : scan k m [] (0, 0) = true := by
  simp [scan]

theorem bitsValue_append_false (bs : List Bool) :
    bitsValue (bs ++ [false]) = bitsValue bs := by
  induction bs with
  | nil =>
    simp [bitsValue, bitNat]
  | cons b bs ih =>
    simp [bitsValue, ih]

theorem carrylessBits_append_false (m : Nat) (bs : List Bool) :
    carrylessBits m (bs ++ [false]) = carrylessBits m bs := by
  induction bs with
  | nil =>
    simp [carrylessBits, bitMask]
  | cons b bs ih =>
    simp [carrylessBits, ih]

theorem scan_append_false_iff (k m : Nat) (bs : List Bool) (c d : Nat) :
    scan k m (bs ++ [false]) (c, d) = true ↔ scan k m bs (c, d) = true := by
  simp only [scan_eq_true_iff]
  simp [ordinaryBits_eq_mul, bitsValue_append_false, carrylessBits_append_false]

theorem step_values_bound (k m w c d : Nat) (hc : c ≤ k) (hd : d < 2 ^ w)
    (hm : m < 2 ^ w) (b : Bool) :
    (c + bitNat b * k) / 2 ≤ k ∧
      (Nat.xor d (bitMask b m)) / 2 < 2 ^ w := by
  constructor
  · cases b <;> simp [bitNat] <;> omega
  · have hmask : bitMask b m < 2 ^ w := by
      cases b with
      | false => exact pow_pos (by decide) _
      | true => exact hm
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.xor_lt_two_pow hd hmask)

abbrev BoundedState (k w : Nat) := Fin (k + 1) × Fin (2 ^ w)

theorem boundedState_finite (k w : Nat) : Finite (BoundedState k w) := by
  unfold BoundedState
  infer_instance

def stepBounded (k m w : Nat) (hm : m < 2 ^ w)
    (q : BoundedState k w) (b : Bool) : Option (BoundedState k w) :=
  let u := q.1.val + bitNat b * k
  let v := Nat.xor q.2.val (bitMask b m)
  if h : u % 2 = v % 2 then
    have hq1 : q.1.val < k + 1 := q.1.isLt
    have hq2 : q.2.val < 2 ^ w := q.2.isLt
    have hb := step_values_bound k m w q.1.val q.2.val (by omega) hq2 hm b
    have hb1 := hb.1
    have hb2 := hb.2
    have hc : u / 2 < k + 1 := by omega
    have hd : v / 2 < 2 ^ w := by omega
    some (⟨u / 2, hc⟩, ⟨v / 2, hd⟩)
  else
    none

def stepBoundedTotal (k m w : Nat) (hm : m < 2 ^ w)
    (q : Option (BoundedState k w)) (b : Bool) : Option (BoundedState k w) :=
  match q with
  | none => none
  | some q => stepBounded k m w hm q b

theorem transitionState_finite (k w : Nat) :
    Finite (Option (BoundedState k w)) := by
  unfold BoundedState
  infer_instance


def sAutomaton (k m w : Nat) (hm : m < 2 ^ w) :
    DFA Bool (Option (BoundedState k w)) where
  step := stepBoundedTotal k m w hm
  start := some (⟨0, Nat.zero_lt_succ k⟩, ⟨0, pow_pos (by decide : 0 < (2 : ℕ)) w⟩)
  accept := {q | ∃ p : BoundedState k w, q = some p ∧ p.1.val = p.2.val}

private def scanFromOption (k m w : Nat) (word : List Bool) :
    Option (BoundedState k w) → Bool
  | none => false
  | some p => scan k m word (p.1.val, p.2.val)

private theorem acceptsFrom_eq_scan (k m w : Nat) (hm : m < 2 ^ w)
    (word : List Bool) (q : Option (BoundedState k w)) :
    word ∈ (sAutomaton k m w hm).acceptsFrom q ↔ scanFromOption k m w word q = true := by
  induction word generalizing q with
  | nil =>
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil]
    cases q with
    | none => simp [sAutomaton, scanFromOption]
    | some p =>
      rcases p with ⟨a, b⟩
      simp [sAutomaton, scanFromOption, scan]
  | cons b word ih =>
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, ← DFA.mem_acceptsFrom, ih]
    cases q with
    | none => rfl
    | some p =>
      change scanFromOption k m w word (stepBounded k m w hm p b) = true ↔
        scan k m (b :: word) (p.1.val, p.2.val) = true
      by_cases h : (p.1.val + bitNat b * k) % 2 =
          (Nat.xor p.2.val (bitMask b m)) % 2
      · simp only [stepBounded, scan, dif_pos h, if_pos h, scanFromOption]
      · simp only [stepBounded, scan, dif_neg h, if_neg h, scanFromOption]


theorem sAutomaton_accepts (k m w : Nat) (hm : m < 2 ^ w) (word : List Bool) :
    word ∈ (sAutomaton k m w hm).accepts ↔
      k * bitsValue word = carrylessBits m word := by
  unfold DFA.accepts
  rw [acceptsFrom_eq_scan]
  exact scan_start_iff k m word

theorem sAutomaton_accepts_nat (k m w : Nat) (hm : m < 2 ^ w) (i : Nat) :
    bitsOf i ∈ (sAutomaton k m w hm).accepts ↔ S k m i := by
  rw [sAutomaton_accepts, bitsValue_bitsOf]
  rfl

end Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic
