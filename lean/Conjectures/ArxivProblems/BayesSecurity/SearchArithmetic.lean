import Conjectures.ArxivProblems.BayesSecurity.SearchMachine

/- Adapted for Goldbach from Open Math Agents PR 35515 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace BayesSearch

open Turing Computability ComplexityTheory StateTransition BitstringEncoding
open Arxiv.BayesGames

namespace OMA.Helpers

/- ### Binary `ℕ` Encoding Lemmas and Primitives -/

theorem bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

theorem encodeNat_zero : encodeNat 0 = [] := rfl

theorem encodeNat_bit1 (n : ℕ) : encodeNat (2 * n + 1) = true :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit1 p : ℕ) : Num) = Num.pos (PosNum.bit1 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit1)
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    subst hn; rfl
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n + 1 = (PosNum.bit1 p : ℕ) := by
      rw [hn]; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]

theorem encodeNat_bit0 {n : ℕ} (hn : n ≠ 0) : encodeNat (2 * n) = false :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit0 p : ℕ) : Num) = Num.pos (PosNum.bit0 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit0)
  cases h : (n : Num) with
  | zero =>
    exfalso; apply hn
    have := congrArg (fun m : Num => (m : ℕ)) h
    simpa [Num.to_of_nat] using this
  | pos p =>
    have hn' : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n = (PosNum.bit0 p : ℕ) := by
      rw [hn']; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]

theorem encodeNat_pos {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) := by
  have hdiv := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hq : n / 2 ≠ 0 := by omega
    have hEq : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hEq]
    rw [encodeNat_bit0 hq, h0]; rfl
  · have hEq : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hEq]
    rw [encodeNat_bit1, h1]; rfl

theorem encodeNat_div2 (n : ℕ) : encodeNat (n / 2) = (encodeNat n).tail := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [encodeNat_pos hn]; rfl

theorem encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    rw [encodeNat_pos hn] at h; cases h
  · intro h; subst h; rfl

theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n.size := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length = p.natSize := by
    intro p; induction p <;> simp_all [encodePosNum, PosNum.natSize]
  have hnum : ∀ m : Num, (encodeNum m).length = m.natSize := by
    intro m; cases m with
    | zero => rfl
    | pos p => exact hpos p
  calc (encodeNat n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]

theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]; exact Nat.lt_size_self n

theorem length_encodeNat_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [length_encodeNat]; exact Nat.size_le.mpr h

theorem isPolyTime_natIsZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 2) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto fun _ => 1))
          (.push Stk4.s0 (fun _ => true) .halt)
    | ⟨1, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.goto fun _ => 1)
          (.push Stk4.s0 (fun _ => false) .halt)
  refine mkBoolPolyTime (fun n : ℕ => decide (n = 0)) 0 none prog
    (Polynomial.X + 2) (fun n => ?_)
  cases hn : bitEncode n with
  | nil =>
    have hz : n = 0 := (encodeNat_eq_nil_iff n).mp hn
    subst hz
    refine ⟨1, by simp, ?_⟩
    rw [iter_step]; simp [prog]; rfl
  | cons b l =>
    have hnz : n ≠ 0 := by intro hz; subst hz; exact List.cons_ne_nil b l hn.symm
    have h0 : (flip bind (TM2.step prog))^[1]
        (some ⟨some 0, none, mk4 (b :: l) [] [] []⟩) =
        some ⟨some 1, none, mk4 l [] [] []⟩ := by
      rw [iter_step]; simp [prog]
    have h1 : ∀ (r : List Bool) (o : Option Bool),
        (flip bind (TM2.step prog))^[r.length + 1]
          (some ⟨some 1, o, mk4 r [] [] []⟩) =
        some ⟨none, none, mk4 [false] [] [] []⟩ := by
      intro r; induction r with
      | nil =>
        intro o; rw [List.length_nil, iter_step]; simp [prog]
      | cons _ r ih =>
        intro o; rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog])
        exact ih _
    have hdec : decide (n = 0) = false := decide_eq_false hnz
    rw [hdec]
    refine ⟨(l.length + 1) + 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_cons]; omega
    · exact iter_trans h0 (h1 l none)

theorem isPolyTime_natLsb : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 3) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) (.goto fun _ => 1))
          (.load (fun _ => none) (.goto fun _ => 2))
    | ⟨1, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.goto fun _ => 1)
          (.push Stk4.s0 (fun _ => true) .halt)
    | ⟨2, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.goto fun _ => 2)
          (.push Stk4.s0 (fun _ => false) .halt)
  refine mkBoolPolyTime (fun n : ℕ => decide (n % 2 = 1)) 0 none prog
    (Polynomial.X + 2) (fun n => ?_)
  have hdrain : ∀ (idx : Fin 3) (res : Bool),
      prog idx = (.pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.goto fun _ => idx)
          (.push Stk4.s0 (fun _ => res) .halt)) →
      ∀ (r : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[r.length + 1]
        (some ⟨some idx, o, mk4 r [] [] []⟩) =
      some ⟨none, none, mk4 [res] [] [] []⟩ := by
    intro idx res hidx r
    induction r with
    | nil =>
      intro o; rw [List.length_nil, iter_step]; simp [hidx]
    | cons _ r ih =>
      intro o; rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [hidx])
      exact ih _
  by_cases hn : n = 0
  · subst hn
    have h0 : (flip bind (TM2.step prog))^[1]
        (some ⟨some 0, none, mk4 [] [] [] []⟩) =
        some ⟨some 2, none, mk4 [] [] [] []⟩ := by
      rw [iter_step]; simp [prog]
    refine ⟨(0 + 1) + 1, by simp, ?_⟩
    exact iter_trans h0 (hdrain 2 false rfl [] none)
  · have hpos := encodeNat_pos hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hbit : bitEncode n = false :: encodeNat (n / 2) := by
        rw [bitEncode_nat_eq, hpos, h0]; rfl
      have hs0 : (flip bind (TM2.step prog))^[1]
          (some ⟨some 0, none, mk4 (bitEncode n) [] [] []⟩) =
          some ⟨some 2, none, mk4 (encodeNat (n / 2)) [] [] []⟩ := by
        rw [hbit, iter_step]; simp [prog]
      have hdec : decide (n % 2 = 1) = false := by rw [h0]; rfl
      rw [hdec]
      refine ⟨((encodeNat (n / 2)).length + 1) + 1, ?_,
        iter_trans hs0 (hdrain 2 false rfl (encodeNat (n / 2)) none)⟩
      rw [hbit]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_cons]; omega
    · have hbit : bitEncode n = true :: encodeNat (n / 2) := by
        rw [bitEncode_nat_eq, hpos, h1]; rfl
      have hs0 : (flip bind (TM2.step prog))^[1]
          (some ⟨some 0, none, mk4 (bitEncode n) [] [] []⟩) =
          some ⟨some 1, none, mk4 (encodeNat (n / 2)) [] [] []⟩ := by
        rw [hbit, iter_step]; simp [prog]
      have hdec : decide (n % 2 = 1) = true := by rw [h1]; rfl
      rw [hdec]
      refine ⟨((encodeNat (n / 2)).length + 1) + 1, ?_,
        iter_trans hs0 (hdrain 1 true rfl (encodeNat (n / 2)) none)⟩
      rw [hbit]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        List.length_cons]; omega

theorem isPolyTime_natDiv2 : IsPolyTime (fun n : ℕ => n / 2) := by
  let prog : Unit → TM2.Stmt (fun _ : Stk4 => Bool) Unit Unit
    | () => .pop Stk4.s0 (fun _ _ => ()) .halt
  refine mkBoolPolyTime (fun n : ℕ => n / 2) () () prog 1 (fun n => ?_)
  refine ⟨1, by simp, ?_⟩
  rw [iter_step]; simp [prog, bitEncode_nat_eq, encodeNat_div2]

theorem isPolyTime_natMul2Add :
    IsPolyTime (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 3) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ o => o) <|
            .push Stk4.s1 (fun v => v.getD false) (.goto fun _ => 0))
          (.load (fun _ => none) (.goto fun _ => 1))
    | ⟨1, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .push Stk4.s2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2))
    | ⟨2, _⟩ => .pop Stk4.s1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => 2))
          (.pop Stk4.s2 (fun _ o => o) <|
            .branch (fun v => v == some true)
              (.push Stk4.s0 (fun _ => true) (.load (fun _ => none) .halt))
              (.peek Stk4.s0 (fun _ o => o) <|
                .branch (fun v => v.isSome)
                  (.push Stk4.s0 (fun _ => false) (.load (fun _ => none) .halt))
                  (.load (fun _ => none) .halt)))
  refine mkBoolPolyTime (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0)
    0 none prog (2 * Polynomial.X + 4) (fun ⟨n, b⟩ => ?_)
  have h1 := undelim_s0_s1_goto (m := prog) (lUnd := 0) (lNext := 1) rfl
    (bitEncode n) [b] [] [] [] none
  simp only [List.append_nil] at h1
  have h2 : (flip bind (TM2.step prog))^[1]
      (some ⟨some 1, none, mk4 [b] (bitEncode n).reverse [] []⟩) =
      some ⟨some 2, none, mk4 [] (bitEncode n).reverse [b] []⟩ := by
    rw [iter_step]; simp [prog]
  have hrev : ∀ (l a : List Bool) (o : Option Bool),
      ∃ o', (flip bind (TM2.step prog))^[l.length]
        (some ⟨some 2, o, mk4 a l [b] []⟩) =
      some ⟨some 2, o', mk4 (l.reverse ++ a) [] [b] []⟩ := by
    intro l; induction l with
    | nil => intro a o; exact ⟨o, by simp⟩
    | cons x l ih =>
      intro a o
      obtain ⟨o', ho'⟩ := ih (x :: a) (some x)
      refine ⟨o', ?_⟩
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog])
      simpa using ho'
  obtain ⟨o', h3⟩ := hrev (bitEncode n).reverse [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
  have h4 : (flip bind (TM2.step prog))^[1]
      (some ⟨some 2, o', mk4 (bitEncode n) [] [b] []⟩) =
      some ⟨none, none, mk4 (bitEncode (2 * n + if b then 1 else 0)) [] [] []⟩ := by
    rw [iter_step]
    cases b with
    | true =>
      simp [prog, bitEncode_nat_eq, encodeNat_bit1]
    | false =>
      by_cases hn : n = 0
      · subst hn
        simp [prog, bitEncode_nat_eq, encodeNat_zero]
      · have hne : bitEncode n ≠ [] := by
          intro h; exact hn ((encodeNat_eq_nil_iff n).mp h)
        cases hbn : bitEncode n with
        | nil => exact absurd hbn hne
        | cons d ds =>
          have hbe : bitEncode (2 * n + 0) = false :: d :: ds := by
            change encodeNat (2 * n) = _
            rw [encodeNat_bit0 hn]; exact congrArg (false :: ·) hbn
          simp only [Bool.false_eq_true, ↓reduceIte, hbe]
          simp [prog]
  refine ⟨_, ?_, iter_trans (iter_trans (iter_trans h1 h2) h3) h4⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 2 * (delimit (bitEncode n) ++ [b]).length + 4
  rw [List.length_append, length_delimit, List.length_singleton]; omega

/- ### Binary Addition (`natAdd`) -/

def addBits (c : Bool) : List Bool → List Bool → List Bool
  | [], [] => if c then [true] else []
  | x :: xs, [] => (xor x c) :: addBits (x && c) xs []
  | [], y :: ys => (xor y c) :: addBits (y && c) [] ys
  | x :: xs, y :: ys =>
      (xor (xor x y) c) :: addBits ((x && y) || (x && c) || (y && c)) xs ys

theorem addBits_encodeNat : ∀ (n : ℕ) (a b : ℕ) (c : Bool), a + b ≤ n →
    addBits c (encodeNat a) (encodeNat b) = encodeNat (a + b + c.toNat)
  | 0, a, b, c, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    cases c <;> simp [addBits, encodeNat_zero]; rfl
  | n + 1, a, b, c, hab => by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha; subst hb; cases c <;> simp [addBits, encodeNat_zero]; rfl
      · subst ha
        rw [encodeNat_zero, encodeNat_pos hb, addBits]
        have hpos : 0 + b + c.toNat ≠ 0 := by omega
        rw [encodeNat_pos hpos]
        have hih := addBits_encodeNat n 0 (b / 2) (decide (b % 2 = 1) && c) (by omega)
        rw [encodeNat_zero] at hih
        rw [hih]
        congr 1
        · cases c <;> rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] <;> omega
        · congr 1
          cases c <;> rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] <;> omega
    · by_cases hb : b = 0
      · subst hb
        rw [encodeNat_zero, encodeNat_pos ha, addBits]
        have hpos : a + 0 + c.toNat ≠ 0 := by omega
        rw [encodeNat_pos hpos]
        have hih := addBits_encodeNat n (a / 2) 0 (decide (a % 2 = 1) && c) (by omega)
        rw [encodeNat_zero] at hih
        rw [hih]
        congr 1
        · cases c <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega
        · congr 1
          cases c <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega
      · rw [encodeNat_pos ha, encodeNat_pos hb, addBits]
        have hpos : a + b + c.toNat ≠ 0 := by omega
        rw [encodeNat_pos hpos]
        have hih := addBits_encodeNat n (a / 2) (b / 2)
          ((decide (a % 2 = 1) && decide (b % 2 = 1)) ||
           (decide (a % 2 = 1) && c) || (decide (b % 2 = 1) && c)) (by omega)
        rw [hih]
        congr 1
        · cases c <;> rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h1, h2] <;> omega
        · congr 1
          cases c <;> rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h1, h2] <;> omega

theorem length_addBits_le (c : Bool) : ∀ (xs ys : List Bool),
    (addBits c xs ys).length ≤ max xs.length ys.length + 1
  | [], [] => by cases c <;> simp [addBits]
  | x :: xs, [] => by
    simp only [addBits, List.length_cons, List.length_nil]
    have := length_addBits_le (x && c) xs []; simp at this; omega
  | [], y :: ys => by
    simp only [addBits, List.length_cons, List.length_nil]
    have := length_addBits_le (y && c) [] ys; simp at this; omega
  | x :: xs, y :: ys => by
    simp only [addBits, List.length_cons]
    have := length_addBits_le ((x && y) || (x && c) || (y && c)) xs ys; omega

abbrev AddVar : Type := Bool × Option Bool × Option Bool

theorem isPolyTime_natAdd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 4) AddVar
    | ⟨0, _⟩ => .pop Stk4.s0 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1 == some true)
          (.pop Stk4.s0 (fun v o => (v.1, o, v.2.2)) <|
            .push Stk4.s1 (fun v => v.2.1.getD false) (.goto fun _ => 0))
          (.load (fun _ => (false, none, none)) (.goto fun _ => 1))
    | ⟨1, _⟩ => .pop Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push Stk4.s2 (fun v => v.2.1.getD false) (.goto fun _ => 1))
          (.load (fun _ => (false, none, none)) (.goto fun _ => 2))
    | ⟨2, _⟩ => .pop Stk4.s2 (fun v o => (v.1, o, v.2.2)) <|
        .pop Stk4.s0 (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.1.isSome || v.2.2.isSome)
          (.push Stk4.s1
            (fun v => xor (xor (v.2.1.getD false) (v.2.2.getD false)) v.1) <|
            .load (fun v =>
              let ba := v.2.1.getD false
              let bb := v.2.2.getD false
              ((ba && bb) || (ba && v.1) || (bb && v.1), none, none))
            (.goto fun _ => 2))
          (.branch (fun v => v.1)
            (.push Stk4.s1 (fun _ => true)
              (.load (fun _ => (false, none, none)) (.goto fun _ => 3)))
            (.load (fun _ => (false, none, none)) (.goto fun _ => 3)))
    | ⟨3, _⟩ => .pop Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push Stk4.s0 (fun v => v.2.1.getD false) (.goto fun _ => 3))
          (.load (fun _ => (false, none, none)) .halt)
  refine mkBoolPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
    0 (false, none, none) prog (4 * Polynomial.X + 6) (fun ⟨a, b⟩ => ?_)
  have h1 : ∀ (u rest s1 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[u.length + 1]
        (some ⟨some 0, (false, o, none), mk4 (delimit u ++ rest) s1 [] []⟩) =
      some ⟨some 1, (false, none, none), mk4 rest (u.reverse ++ s1) [] []⟩ := by
    intro u; induction u with
    | nil =>
      intro rest s1 o
      rw [List.length_nil, iter_step]; simp [delimit, prog]
    | cons x u ih =>
      intro rest s1 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, prog]); rw [ih rest (x :: s1) (some x)]
      simp
  have h2 : ∀ (s1 s0 s2 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[s1.length + 1]
        (some ⟨some 1, (false, o, none), mk4 s0 s1 s2 []⟩) =
      some ⟨some 2, (false, none, none), mk4 s0 [] (s1.reverse ++ s2) []⟩ := by
    intro s1; induction s1 with
    | nil =>
      intro s0 s2 o
      rw [List.length_nil, iter_step]; simp [prog]
    | cons x s1 ih =>
      intro s0 s2 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog]); rw [ih s0 (x :: s2) (some x)]
      simp
  have h3 : ∀ (k : ℕ) (xs ys acc : List Bool) (c : Bool), xs.length + ys.length ≤ k →
      ∃ t ≤ max xs.length ys.length + 1,
      (flip bind (TM2.step prog))^[t]
        (some ⟨some 2, (c, none, none), mk4 ys acc xs []⟩) =
      some ⟨some 3, (false, none, none), mk4 [] ((addBits c xs ys).reverse ++ acc) [] []⟩ := by
    intro k; induction k with
    | zero =>
      intro xs ys acc c hxy
      cases xs <;> cases ys <;> (simp at hxy)
      refine ⟨1, by simp, ?_⟩
      cases c <;>
        (rw [iter_step]; simp [prog]; simp [addBits])
    | succ k ih =>
      intro xs ys acc c hxy
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          refine ⟨1, by simp, ?_⟩
          cases c <;>
            (rw [iter_step]; simp [prog]; simp [addBits])
        | cons y ys =>
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (c, none, none), mk4 (y :: ys) acc [] []⟩) =
              some ⟨some 2, (y && c, none, none), mk4 ys (xor y c :: acc) [] []⟩ := by
            rw [iter_step]; simp [prog]
          obtain ⟨t, htle, ht⟩ := ih [] ys (xor y c :: acc) (y && c) (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          have htr := iter_trans hstep ht
          simpa [addBits] using htr
      | cons x xs =>
        cases ys with
        | nil =>
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (c, none, none), mk4 [] acc (x :: xs) []⟩) =
              some ⟨some 2, (x && c, none, none), mk4 [] (xor x c :: acc) xs []⟩ := by
            rw [iter_step]; simp [prog]
          obtain ⟨t, htle, ht⟩ := ih xs [] (xor x c :: acc) (x && c) (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          have htr := iter_trans hstep ht
          simpa [addBits] using htr
        | cons y ys =>
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (c, none, none), mk4 (y :: ys) acc (x :: xs) []⟩) =
              some ⟨some 2, ((x && y) || (x && c) || (y && c), none, none),
                mk4 ys (xor (xor x y) c :: acc) xs []⟩ := by
            rw [iter_step]; simp [prog]
          obtain ⟨t, htle, ht⟩ := ih xs ys (xor (xor x y) c :: acc)
            ((x && y) || (x && c) || (y && c)) (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          have htr := iter_trans hstep ht
          simpa [addBits] using htr
  have h4 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[s1.length + 1]
        (some ⟨some 3, (false, o, none), mk4 s0 s1 [] []⟩) =
      some ⟨none, (false, none, none), mk4 (s1.reverse ++ s0) [] [] []⟩ := by
    intro s1; induction s1 with
    | nil =>
      intro s0 o
      rw [List.length_nil, iter_step]; simp [prog]
    | cons x s1 ih =>
      intro s0 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog]); rw [ih (x :: s0) (some x)]
      simp
  have hp1 := h1 (bitEncode a) (bitEncode b) [] none
  simp only [List.append_nil] at hp1
  have hp2 := h2 (bitEncode a).reverse (bitEncode b) [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hp2
  obtain ⟨t3, ht3le, hp3⟩ := h3 ((bitEncode a).length + (bitEncode b).length)
    (bitEncode a) (bitEncode b) [] false le_rfl
  simp only [List.append_nil] at hp3
  have hp4 := h4 (addBits false (bitEncode a) (bitEncode b)).reverse [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hp4
  have hsum : addBits false (bitEncode a) (bitEncode b) = bitEncode (a + b) := by
    simpa [bitEncode_nat_eq] using addBits_encodeNat (a + b) a b false le_rfl
  rw [hsum] at hp3 hp4
  have hlen : (bitEncode (a + b)).length ≤ max (bitEncode a).length (bitEncode b).length + 1 := by
    rw [← hsum]; exact length_addBits_le false (bitEncode a) (bitEncode b)
  refine ⟨_, ?_, iter_trans (iter_trans (iter_trans hp1 hp2) hp3) hp4⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 4 * (delimit (bitEncode a) ++ bitEncode b).length + 6
  rw [List.length_append, length_delimit]; omega

/- ### Binary Subtraction and Comparison (`natSubCmp`) -/

def trimLeadFalse : List Bool → List Bool
  | false :: l => trimLeadFalse l
  | l => l

def subBits (bw : Bool) : List Bool → List Bool → Bool × List Bool
  | [], [] => (bw, [])
  | x :: xs, [] =>
      let res := subBits (!x && bw) xs []
      (res.1, xor x bw :: res.2)
  | [], y :: ys =>
      let res := subBits (y || bw) [] ys
      (res.1, xor y bw :: res.2)
  | x :: xs, y :: ys =>
      let nbw := (!x && y) || (!x && bw) || (y && bw)
      let res := subBits nbw xs ys
      (res.1, xor (xor x y) bw :: res.2)

theorem trimLeadFalse_reverse_append_false (l : List Bool) :
    trimLeadFalse (false :: l) = trimLeadFalse l := rfl

theorem trimLeadFalse_reverse_cons_true (l : List Bool) :
    trimLeadFalse (true :: l) = true :: l := rfl

theorem trimLeadFalse_append_of_eq (l : List Bool) (b : Bool) :
    trimLeadFalse (l ++ [b]) =
      if trimLeadFalse l = [] then (if b then [true] else []) else trimLeadFalse l ++ [b] := by
  induction l with
  | nil => cases b <;> rfl
  | cons x l ih =>
    cases x with
    | false => exact ih
    | true => simp [trimLeadFalse]

theorem subBits_encodeNat : ∀ (n : ℕ) (a b : ℕ) (bw : Bool), a + b ≤ n →
    (subBits bw (encodeNat a) (encodeNat b)).1 = decide (a < b + bw.toNat) ∧
    (b + bw.toNat ≤ a →
      (trimLeadFalse (subBits bw (encodeNat a) (encodeNat b)).2.reverse).reverse =
        encodeNat (a - (b + bw.toNat)))
  | 0, a, b, bw, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    cases bw <;> simp [subBits, encodeNat_zero, trimLeadFalse]
  | n + 1, a, b, bw, hab => by
    have hstep_combine : ∀ (d : Bool) (nbw : Bool) (a' b' : ℕ)
        (hr1 : (subBits nbw (encodeNat a') (encodeNat b')).1 = decide (a' < b' + nbw.toNat))
        (hr2 : b' + nbw.toNat ≤ a' →
          (trimLeadFalse (subBits nbw (encodeNat a') (encodeNat b')).2.reverse).reverse =
            encodeNat (a' - (b' + nbw.toNat)))
        (hcmp : decide (a' < b' + nbw.toNat) = decide (a < b + bw.toNat))
        (hdiv : b + bw.toNat ≤ a → (a - (b + bw.toNat)) / 2 = a' - (b' + nbw.toNat) ∧
          b' + nbw.toNat ≤ a' ∧ decide ((a - (b + bw.toNat)) % 2 = 1) = d),
        (subBits nbw (encodeNat a') (encodeNat b')).1 = decide (a < b + bw.toNat) ∧
        (b + bw.toNat ≤ a →
          (trimLeadFalse (d :: (subBits nbw (encodeNat a') (encodeNat b')).2).reverse).reverse =
            encodeNat (a - (b + bw.toNat))) := by
      intro d nbw a' b' hr1 hr2 hcmp hdiv
      refine ⟨hr1.trans hcmp, fun hle => ?_⟩
      obtain ⟨hq, hle', hd⟩ := hdiv hle
      have hih_eq := hr2 hle'
      rw [List.reverse_cons, trimLeadFalse_append_of_eq]
      by_cases hq0 : a' - (b' + nbw.toNat) = 0
      · have htr : trimLeadFalse (subBits nbw (encodeNat a') (encodeNat b')).2.reverse = [] := by
          have := congrArg List.reverse hih_eq
          rw [List.reverse_reverse, hq0, encodeNat_zero] at this
          simpa using this
        rw [htr, ite_eq_left rfl]
        cases d with
        | false =>
          have hmod : (a - (b + bw.toNat)) % 2 ≠ 1 := by
            intro h; rw [h] at hd; cases hd
          have hdiff0 : a - (b + bw.toNat) = 0 := by omega
          rw [hdiff0]; rfl
        | true =>
          have hmod : (a - (b + bw.toNat)) % 2 = 1 := by
            by_contra h
            have hf : decide ((a - (b + bw.toNat)) % 2 = 1) = false := decide_eq_false h
            rw [hf] at hd; cases hd
          have hdiff1 : a - (b + bw.toNat) = 1 := by omega
          rw [hdiff1]; rfl
      · have hne : trimLeadFalse (subBits nbw (encodeNat a') (encodeNat b')).2.reverse ≠ [] := by
          intro h
          rw [h, List.reverse_nil] at hih_eq
          exact hq0 ((encodeNat_eq_nil_iff _).mp hih_eq.symm)
        rw [ite_eq_right hne, List.reverse_append, List.reverse_singleton, List.singleton_append, hih_eq]
        have hpos : a - (b + bw.toNat) ≠ 0 := by omega
        rw [encodeNat_pos hpos, hq, hd]
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha; subst hb; cases bw <;> simp [subBits, encodeNat_zero, trimLeadFalse]
      · subst ha
        rw [encodeNat_zero, encodeNat_pos hb, subBits]
        have ⟨hr1, hr2⟩ := subBits_encodeNat n 0 (b / 2) (decide (b % 2 = 1) || bw) (by omega)
        rw [encodeNat_zero] at hr1 hr2
        exact hstep_combine _ _ 0 (b / 2) hr1 hr2
          (by cases bw <;> rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] <;> omega)
          (fun hle => by omega)
    · by_cases hb : b = 0
      · subst hb
        rw [encodeNat_zero, encodeNat_pos ha, subBits]
        have ⟨hr1, hr2⟩ := subBits_encodeNat n (a / 2) 0 (!decide (a % 2 = 1) && bw) (by omega)
        rw [encodeNat_zero] at hr1 hr2
        exact hstep_combine _ _ (a / 2) 0 hr1 hr2
          (by cases bw <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega)
          (fun hle => by
            cases bw <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega)
      · rw [encodeNat_pos ha, encodeNat_pos hb, subBits]
        let nbw := (!decide (a % 2 = 1) && decide (b % 2 = 1)) ||
          (!decide (a % 2 = 1) && bw) || (decide (b % 2 = 1) && bw)
        have ⟨hr1, hr2⟩ := subBits_encodeNat n (a / 2) (b / 2) nbw (by omega)
        exact hstep_combine _ nbw (a / 2) (b / 2) hr1 hr2
          (by cases bw <;> rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [nbw, h1, h2] <;> omega)
          (fun hle => by
            cases bw <;> rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
              rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
              simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at hle ⊢ <;>
              refine ⟨by simp [nbw, h1, h2]; omega, by simp [nbw, h1, h2]; omega, ?_⟩ <;>
              simp [h1, h2] <;> omega)

theorem length_subBits_le (bw : Bool) : ∀ (xs ys : List Bool),
    (subBits bw xs ys).2.length ≤ max xs.length ys.length
  | [], [] => by simp [subBits]
  | x :: xs, [] => by
    simp only [subBits, List.length_cons, List.length_nil]
    have := length_subBits_le (!x && bw) xs []; simp at this; omega
  | [], y :: ys => by
    simp only [subBits, List.length_cons, List.length_nil]
    have := length_subBits_le (y || bw) [] ys; simp at this; omega
  | x :: xs, y :: ys => by
    simp only [subBits, List.length_cons]
    have := length_subBits_le ((!x && y) || (!x && bw) || (y && bw)) xs ys; omega

theorem length_trimLeadFalse_le : ∀ l : List Bool, (trimLeadFalse l).length ≤ l.length
  | [] => le_rfl
  | false :: l => by simp [trimLeadFalse]; have := length_trimLeadFalse_le l; omega
  | true :: l => le_rfl

theorem isPolyTime_natSubCmp :
    IsPolyTime (fun p : ℕ × ℕ => (decide (p.2 ≤ p.1), p.1 - p.2)) := by
  let prog : Fin 6 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 6) AddVar
    | ⟨0, _⟩ => .pop Stk4.s0 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1 == some true)
          (.pop Stk4.s0 (fun v o => (v.1, o, v.2.2)) <|
            .push Stk4.s1 (fun v => v.2.1.getD false) (.goto fun _ => 0))
          (.load (fun _ => (false, none, none)) (.goto fun _ => 1))
    | ⟨1, _⟩ => .pop Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push Stk4.s2 (fun v => v.2.1.getD false) (.goto fun _ => 1))
          (.load (fun _ => (false, none, none)) (.goto fun _ => 2))
    | ⟨2, _⟩ => .pop Stk4.s2 (fun v o => (v.1, o, v.2.2)) <|
        .pop Stk4.s0 (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.1.isSome || v.2.2.isSome)
          (.push Stk4.s1
            (fun v => xor (xor (v.2.1.getD false) (v.2.2.getD false)) v.1) <|
            .load (fun v =>
              let ba := v.2.1.getD false
              let bb := v.2.2.getD false
              ((!ba && bb) || (!ba && v.1) || (bb && v.1), none, none))
            (.goto fun _ => 2))
          (.branch (fun v => v.1)
            (.load (fun _ => (false, none, none)) (.goto fun _ => 3))
            (.load (fun _ => (false, none, none)) (.goto fun _ => 4)))
    | ⟨3, _⟩ => .pop Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.goto fun _ => 3)
          (.push Stk4.s0 (fun _ => false) <|
            .push Stk4.s0 (fun _ => false) <|
            .push Stk4.s0 (fun _ => true)
            (.load (fun _ => (false, none, none)) .halt))
    | ⟨4, _⟩ => .peek Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1 == some false)
          (.pop Stk4.s1 (fun _ _ => (false, none, none)) (.goto fun _ => 4))
          (.load (fun _ => (false, none, none)) (.goto fun _ => 5))
    | ⟨5, _⟩ => .pop Stk4.s1 (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push Stk4.s0 (fun v => v.2.1.getD false) (.goto fun _ => 5))
          (.push Stk4.s0 (fun _ => false) <|
            .push Stk4.s0 (fun _ => true) <|
            .push Stk4.s0 (fun _ => true)
            (.load (fun _ => (false, none, none)) .halt))
  refine mkBoolPolyTime (fun p : ℕ × ℕ => (decide (p.2 ≤ p.1), p.1 - p.2))
    0 (false, none, none) prog (6 * Polynomial.X + 8) (fun ⟨a, b⟩ => ?_)
  have h1 : ∀ (u rest s1 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[u.length + 1]
        (some ⟨some 0, (false, o, none), mk4 (delimit u ++ rest) s1 [] []⟩) =
      some ⟨some 1, (false, none, none), mk4 rest (u.reverse ++ s1) [] []⟩ := by
    intro u; induction u with
    | nil =>
      intro rest s1 o
      rw [List.length_nil, iter_step]; simp [delimit, prog]
    | cons x u ih =>
      intro rest s1 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, prog]); rw [ih rest (x :: s1) (some x)]
      simp
  have h2 : ∀ (s1 s0 s2 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[s1.length + 1]
        (some ⟨some 1, (false, o, none), mk4 s0 s1 s2 []⟩) =
      some ⟨some 2, (false, none, none), mk4 s0 [] (s1.reverse ++ s2) []⟩ := by
    intro s1; induction s1 with
    | nil =>
      intro s0 s2 o
      rw [List.length_nil, iter_step]; simp [prog]
    | cons x s1 ih =>
      intro s0 s2 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog]); rw [ih s0 (x :: s2) (some x)]
      simp
  have h3 : ∀ (k : ℕ) (xs ys acc : List Bool) (bw : Bool), xs.length + ys.length ≤ k →
      ∃ t ≤ max xs.length ys.length + 1,
      (flip bind (TM2.step prog))^[t]
        (some ⟨some 2, (bw, none, none), mk4 ys acc xs []⟩) =
      some ⟨some (if (subBits bw xs ys).1 then 3 else 4),
        (false, none, none), mk4 [] ((subBits bw xs ys).2.reverse ++ acc) [] []⟩ := by
    intro k; induction k with
    | zero =>
      intro xs ys acc bw hxy
      cases xs <;> cases ys <;> (simp at hxy)
      refine ⟨1, by simp, ?_⟩
      cases bw <;> (rw [iter_step]; simp [prog]; simp [subBits])
    | succ k ih =>
      intro xs ys acc bw hxy
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          refine ⟨1, by simp, ?_⟩
          cases bw <;> (rw [iter_step]; simp [prog]; simp [subBits])
        | cons y ys =>
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (bw, none, none), mk4 (y :: ys) acc [] []⟩) =
              some ⟨some 2, (y || bw, none, none), mk4 ys (xor y bw :: acc) [] []⟩ := by
            rw [iter_step]; cases y <;> cases bw <;> simp [prog]
          obtain ⟨t, htle, ht⟩ := ih [] ys (xor y bw :: acc) (y || bw) (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          simpa [subBits] using iter_trans hstep ht
      | cons x xs =>
        cases ys with
        | nil =>
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (bw, none, none), mk4 [] acc (x :: xs) []⟩) =
              some ⟨some 2, (!x && bw, none, none), mk4 [] (xor x bw :: acc) xs []⟩ := by
            rw [iter_step]; simp [prog]
          obtain ⟨t, htle, ht⟩ := ih xs [] (xor x bw :: acc) (!x && bw) (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          simpa [subBits] using iter_trans hstep ht
        | cons y ys =>
          let nbw := (!x && y) || (!x && bw) || (y && bw)
          have hstep : (flip bind (TM2.step prog))^[1]
              (some ⟨some 2, (bw, none, none), mk4 (y :: ys) acc (x :: xs) []⟩) =
              some ⟨some 2, (nbw, none, none),
                mk4 ys (xor (xor x y) bw :: acc) xs []⟩ := by
            rw [iter_step]; simp [prog]; rfl
          obtain ⟨t, htle, ht⟩ := ih xs ys (xor (xor x y) bw :: acc) nbw
            (by simp at hxy ⊢; omega)
          refine ⟨t + 1, by simp at htle ⊢; omega, ?_⟩
          simpa [subBits, nbw] using iter_trans hstep ht
  have hdrain3 : ∀ (s1 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[s1.length + 1]
        (some ⟨some 3, (false, o, none), mk4 [] s1 [] []⟩) =
      some ⟨none, (false, none, none), mk4 [true, false, false] [] [] []⟩ := by
    intro s1; induction s1 with
    | nil =>
      intro o; rw [List.length_nil, iter_step]; simp [prog]
    | cons _ s1 ih =>
      intro o; rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog])
      exact ih _
  have htrim4 : ∀ (s1 : List Bool),
      ∃ t ≤ s1.length + 1,
      (flip bind (TM2.step prog))^[t]
        (some ⟨some 4, (false, none, none), mk4 [] s1 [] []⟩) =
      some ⟨some 5, (false, none, none), mk4 [] (trimLeadFalse s1) [] []⟩ := by
    intro s1; induction s1 with
    | nil =>
      refine ⟨1, le_rfl, ?_⟩
      rw [iter_step]; simp [prog]; rfl
    | cons b s1 ih =>
      cases b with
      | false =>
        have hs : (flip bind (TM2.step prog))^[1]
            (some ⟨some 4, (false, none, none), mk4 [] (false :: s1) [] []⟩) =
            some ⟨some 4, (false, none, none), mk4 [] s1 [] []⟩ := by
          rw [iter_step]; simp [prog]
        obtain ⟨t, htle, ht⟩ := ih
        exact ⟨t + 1, by simp; omega, iter_trans hs ht⟩
      | true =>
        refine ⟨1, by simp, ?_⟩
        rw [iter_step]; simp [prog]; rfl
  have hrev5 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[s1.length + 1]
        (some ⟨some 5, (false, o, none), mk4 s0 s1 [] []⟩) =
      some ⟨none, (false, none, none), mk4 (true :: true :: false :: (s1.reverse ++ s0)) [] [] []⟩ := by
    intro s1; induction s1 with
    | nil =>
      intro s0 o; rw [List.length_nil, iter_step]; simp [prog]
    | cons x s1 ih =>
      intro s0 o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog]); rw [ih (x :: s0) (some x)]
      simp
  have hp1 := h1 (bitEncode a) (bitEncode b) [] none
  simp only [List.append_nil] at hp1
  have hp2 := h2 (bitEncode a).reverse (bitEncode b) [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hp2
  obtain ⟨t3, ht3le, hp3⟩ := h3 ((bitEncode a).length + (bitEncode b).length)
    (bitEncode a) (bitEncode b) [] false le_rfl
  simp only [List.append_nil] at hp3
  have ⟨hcmp, hdiff⟩ := subBits_encodeNat (a + b) a b false le_rfl
  simp only [Bool.toNat_false, Nat.add_zero] at hcmp hdiff
  have hsublen := length_subBits_le false (bitEncode a) (bitEncode b)
  by_cases hle : b ≤ a
  · have hbw : (subBits false (bitEncode a) (bitEncode b)).1 = false := by
      change (subBits false (encodeNat a) (encodeNat b)).1 = false
      rw [hcmp]; exact decide_eq_false (by omega)
    rw [hbw, ite_eq_right Bool.false_ne_true] at hp3
    obtain ⟨t4, ht4le, hp4⟩ := htrim4 (subBits false (bitEncode a) (bitEncode b)).2.reverse
    have hp5 := hrev5 (trimLeadFalse (subBits false (bitEncode a) (bitEncode b)).2.reverse) [] none
    simp only [List.append_nil] at hp5
    have hres_enc : bitEncode (decide (b ≤ a), a - b) =
        true :: true :: false ::
          (trimLeadFalse (subBits false (bitEncode a) (bitEncode b)).2.reverse).reverse := by
      rw [decide_eq_true hle]
      change true :: true :: false :: encodeNat (a - b) = _
      rw [← hdiff hle]; rfl
    rw [hres_enc]
    have htlen : (trimLeadFalse (subBits false (bitEncode a) (bitEncode b)).2.reverse).length ≤
        max (bitEncode a).length (bitEncode b).length := by
      have := length_trimLeadFalse_le (subBits false (bitEncode a) (bitEncode b)).2.reverse
      rw [List.length_reverse] at this; omega
    refine ⟨_, ?_, iter_trans (iter_trans (iter_trans (iter_trans hp1 hp2) hp3) hp4) hp5⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 6 * (delimit (bitEncode a) ++ bitEncode b).length + 8
    rw [List.length_reverse] at ht4le; rw [List.length_append, length_delimit]; omega
  · have hbw : (subBits false (bitEncode a) (bitEncode b)).1 = true := by
      change (subBits false (encodeNat a) (encodeNat b)).1 = true
      rw [hcmp]; exact decide_eq_true (by omega)
    rw [hbw, ite_eq_left rfl] at hp3
    have hp4 := hdrain3 (subBits false (bitEncode a) (bitEncode b)).2.reverse none
    have hres_enc : bitEncode (decide (b ≤ a), a - b) = [true, false, false] := by
      rw [decide_eq_false hle, Nat.sub_eq_zero_of_le (by omega)]; rfl
    rw [hres_enc]
    refine ⟨_, ?_, iter_trans (iter_trans (iter_trans hp1 hp2) hp3) hp4⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 6 * (delimit (bitEncode a) ++ bitEncode b).length + 8
    rw [List.length_append, length_delimit, List.length_reverse]; omega

theorem isPolyTime_natLe : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  have hswap : IsPolyTime (fun p : ℕ × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  exact isPolyTime_seq (isPolyTime_seq hswap isPolyTime_natSubCmp) isPolyTime_fst

theorem isPolyTime_natSub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) :=
  isPolyTime_seq isPolyTime_natSubCmp isPolyTime_snd

theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) :=
  isPolyTime_listAppend

theorem bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

theorem bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

theorem lt_two_pow_bitEncode_nat (n : ℕ) : n < 2 ^ (bitEncode n).length :=
  lt_two_pow_length_encodeNat n

theorem isPolyTime_boolOr : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h : (fun p : Bool × Bool => p.1 || p.2) = fun p => if p.1 then true else p.2 := by
    funext ⟨a, b⟩; cases a <;> rfl
  rw [h]
  exact isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd

theorem isPolyTime_unarySucc : IsPolyTime (fun u : List Bool => false :: u) := by
  simpa [id] using isPolyTime_seq (isPolyTime_pair (isPolyTime_const [false]) isPolyTime_id) isPolyTime_unaryAdd

/- ### Unary Multiplication and Polynomial Unary Evaluation -/

def unaryMulStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1, p.1 ++ p.2)

theorem unaryMulStep_iter (k : ℕ) (v acc : List Bool) :
    (unaryMulStep^[k] (v, acc)).1 = v ∧
    (unaryMulStep^[k] (v, acc)).2.length = k * v.length + acc.length := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [unaryMulStep]
    obtain ⟨h1, h2⟩ := ih (v ++ acc)
    refine ⟨h1, ?_⟩
    rw [h2, List.length_append, Nat.succ_mul]; omega

theorem unaryMulStep_replicate (k m : ℕ) :
    (unaryMulStep^[k] (List.replicate m false, [])).2 = List.replicate (k * m) false := by
  suffices h : ∀ a, (unaryMulStep^[k] (List.replicate m false, List.replicate a false)).2 =
      List.replicate (k * m + a) false by
    simpa using h 0
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [Function.iterate_succ_apply]
    show (unaryMulStep^[k] (List.replicate m false, List.replicate m false ++ List.replicate a false)).2 = _
    rw [← List.replicate_add, ih (m + a)]
    congr 1; rw [Nat.succ_mul]; omega

theorem isPolyTime_uRepeat :
    IsPolyTime (fun p : List Bool × List Bool => (unaryMulStep^[p.1.length] (p.2, [])).2) := by
  have hstep : IsPolyTime unaryMulStep :=
    isPolyTime_pair isPolyTime_fst isPolyTime_unaryAdd
  have hiter : IsPolyTime (fun q : List Bool × (List Bool × List Bool) =>
      unaryMulStep^[q.1.length] q.2) := by
    refine isPolyTime_iter unaryMulStep hstep (3 * Polynomial.X * Polynomial.X + 4 * Polynomial.X + 4)
      (fun u ⟨v, acc⟩ k hk => ?_)
    obtain ⟨h1, h2⟩ := unaryMulStep_iter k v acc
    rw [bitEncode_pair_len, h1, bitEncode_listBool_length, bitEncode_listBool_length, h2]
    set L := (bitEncode (u, (v, acc))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (3 * v.length) + 1 + 3 * acc.length) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length,
        bitEncode_listBool_length, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hkv : k * v.length ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
    have h3L : 3 * L * L = 3 * (L * L) := by ring
    omega
  exact isPolyTime_seq
    (isPolyTime_seq (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const [])))
      hiter)
    isPolyTime_snd

def natDouble (n : ℕ) : ℕ := 2 * n

theorem isPolyTime_natDouble : IsPolyTime natDouble := by
  have h : natDouble = fun n => 2 * n + if false then 1 else 0 := by funext n; rfl
  rw [h]
  simpa [id] using isPolyTime_seq (isPolyTime_pair isPolyTime_id (isPolyTime_const false)) isPolyTime_natMul2Add

theorem natDouble_iter (k n : ℕ) : natDouble^[k] n = n * 2 ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, natDouble, pow_succ]; ring

theorem isPolyTime_shiftLeft :
    IsPolyTime (fun p : List Bool × ℕ => p.2 * 2 ^ p.1.length) := by
  have hfn : (fun p : List Bool × ℕ => p.2 * 2 ^ p.1.length) =
      fun p : List Bool × ℕ => natDouble^[p.1.length] p.2 := by
    funext ⟨u, n⟩; exact (natDouble_iter u.length n).symm
  rw [hfn]
  refine isPolyTime_iter natDouble isPolyTime_natDouble (2 * Polynomial.X + 2) (fun u n k hk => ?_)
  rw [natDouble_iter]
  have hlt : n * 2 ^ k < 2 ^ ((bitEncode n).length + k) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_two_pow_length_encodeNat n) (by positivity)
  have hlen : (bitEncode (n * 2 ^ k)).length ≤ (bitEncode n).length + k :=
    length_encodeNat_le hlt
  have hL : (bitEncode (u, n)).length = 2 * (3 * u.length) + 1 + (bitEncode n).length := by
    rw [bitEncode_pair_len, bitEncode_listBool_length]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

theorem isPolyTime_pow2 : IsPolyTime (fun u : List Bool => 2 ^ u.length) := by
  have h : (fun u : List Bool => 2 ^ u.length) = fun u => 1 * 2 ^ u.length := by
    funext u; simp
  rw [h]
  simpa [id] using isPolyTime_seq (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_shiftLeft

/- ### Binary Multiplication (`natMul`) -/

def mulStep (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1 / 2, 2 * s.2.1, if decide (s.1 % 2 = 1) then s.2.2 + s.2.1 else s.2.2)

theorem mulStep_iter (k a b acc : ℕ) :
    (mulStep^[k] (a, (b, acc))).1 = a / 2 ^ k ∧
    (mulStep^[k] (a, (b, acc))).2.1 = b * 2 ^ k ∧
    (mulStep^[k] (a, (b, acc))).2.2 + (a / 2 ^ k) * (b * 2 ^ k) = acc + a * b := by
  induction k generalizing a b acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    let acc' := if decide (a % 2 = 1) then acc + b else acc
    have hstep : mulStep (a, (b, acc)) = (a / 2, (2 * b, acc')) := rfl
    rw [hstep]
    obtain ⟨h1, h2, h3⟩ := ih (a / 2) (2 * b) acc'
    have hdiv : a / 2 / 2 ^ k = a / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hmul : 2 * b * 2 ^ k = b * 2 ^ (k + 1) := by rw [pow_succ]; ring
    refine ⟨by rw [h1, hdiv], by rw [h2, hmul], ?_⟩
    rw [← hdiv, ← hmul, h3]
    rcases Nat.mod_two_eq_zero_or_one a with hm | hm
    · have ha : a = 2 * (a / 2) := by omega
      have hdec : decide (a % 2 = 1) = false := by rw [hm]; rfl
      simp only [acc', hdec, Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [ha]
      ring
    · have ha : a = 2 * (a / 2) + 1 := by omega
      have hdec : decide (a % 2 = 1) = true := by rw [hm]; rfl
      simp only [acc', hdec, ↓reduceIte]
      conv_rhs => rw [ha]
      ring

theorem isPolyTime_natMul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hstep : IsPolyTime mulStep := by
    have ha : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => s.1 / 2) :=
      isPolyTime_seq isPolyTime_fst isPolyTime_natDiv2
    have hb : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => 2 * s.2.1) :=
      isPolyTime_seq (isPolyTime_seq isPolyTime_snd isPolyTime_fst) isPolyTime_natDouble
    have hc : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => decide (s.1 % 2 = 1)) :=
      isPolyTime_seq isPolyTime_fst isPolyTime_natLsb
    have hadd : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => s.2.2 + s.2.1) :=
      isPolyTime_seq (isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_snd)
        (isPolyTime_seq isPolyTime_snd isPolyTime_fst)) isPolyTime_natAdd
    have hacc : IsPolyTime (fun s : ℕ × (ℕ × ℕ) =>
        if decide (s.1 % 2 = 1) then s.2.2 + s.2.1 else s.2.2) :=
      isPolyTime_ite hc hadd (isPolyTime_seq isPolyTime_snd isPolyTime_snd)
    exact isPolyTime_pair ha (isPolyTime_pair hb hacc)
  have hiter : IsPolyTime (fun q : List Bool × (ℕ × (ℕ × ℕ)) => mulStep^[q.1.length] q.2) := by
    refine isPolyTime_iter mulStep hstep (10 * Polynomial.X + 10) (fun u ⟨a, b, acc⟩ k hk => ?_)
    obtain ⟨h1, h2, h3⟩ := mulStep_iter k a b acc
    set st := mulStep^[k] (a, (b, acc))
    have ha_le : (bitEncode st.1).length ≤ (bitEncode a).length := by
      rw [h1]
      exact length_encodeNat_le (lt_of_le_of_lt (Nat.div_le_self a _) (lt_two_pow_length_encodeNat a))
    have hb_le : (bitEncode st.2.1).length ≤ (bitEncode b).length + k := by
      rw [h2]
      exact length_encodeNat_le (by
        rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt_two_pow_length_encodeNat b) (by positivity))
    have hacc_le : (bitEncode st.2.2).length ≤
        (bitEncode acc).length + (bitEncode a).length + (bitEncode b).length + 1 := by
      have hlt_ab : a * b < 2 ^ ((bitEncode a).length + (bitEncode b).length) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' (lt_two_pow_length_encodeNat a) (lt_two_pow_length_encodeNat b)
      have hlt_acc : acc < 2 ^ (bitEncode acc).length := lt_two_pow_length_encodeNat acc
      have hlt_sum : st.2.2 < 2 ^ ((bitEncode acc).length + (bitEncode a).length + (bitEncode b).length + 1) := by
        have hsum_le : st.2.2 ≤ acc + a * b := by omega
        have hp1 : 2 ^ (bitEncode acc).length ≤
            2 ^ ((bitEncode acc).length + (bitEncode a).length + (bitEncode b).length) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : 2 ^ ((bitEncode a).length + (bitEncode b).length) ≤
            2 ^ ((bitEncode acc).length + (bitEncode a).length + (bitEncode b).length) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ]; omega
      exact length_encodeNat_le hlt_sum
    have hL : (bitEncode (u, (a, (b, acc)))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode a).length + 1 +
          (2 * (bitEncode b).length + 1 + (bitEncode acc).length)) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len, bitEncode_pair_len]
    change (bitEncode st).length ≤ _
    rw [hst_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hfn : (fun p : ℕ × ℕ => p.1 * p.2) =
      fun p => (mulStep^[(List.replicate (bitEncode p.1).length false).length] (p.1, (p.2, 0))).2.2 := by
    funext ⟨a, b⟩
    rw [List.length_replicate]
    obtain ⟨_, _, h3⟩ := mulStep_iter (bitEncode a).length a b 0
    rw [Nat.div_eq_of_lt (lt_two_pow_bitEncode_nat a)] at h3
    dsimp only; omega
  rw [hfn]
  have hprep : IsPolyTime (fun p : ℕ × ℕ =>
      (List.replicate (bitEncode p.1).length false, (p.1, (p.2, 0)))) :=
    isPolyTime_pair (isPolyTime_seq isPolyTime_fst isPolyTime_unaryLen)
      (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)))
  simpa using isPolyTime_seq (isPolyTime_seq hprep hiter) (isPolyTime_seq isPolyTime_snd isPolyTime_snd)

/- ### Binary Restoring Shift-Subtract Division (`natDivMod`) -/

def divStep (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  if decide (s.2.2 ≤ s.1) then
    (s.1 - s.2.2, (2 * s.2.1 + 1, s.2.2 / 2))
  else
    (s.1, (2 * s.2.1, s.2.2 / 2))

theorem divStep_bound (k rem quot cur : ℕ) :
    (divStep^[k] (rem, (quot, cur))).1 ≤ rem ∧
    (divStep^[k] (rem, (quot, cur))).2.2 ≤ cur ∧
    (bitEncode (divStep^[k] (rem, (quot, cur))).2.1).length ≤ (bitEncode quot).length + k := by
  induction k generalizing rem quot cur with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hle : cur ≤ rem
    · have hst : divStep (rem, (quot, cur)) = (rem - cur, (2 * quot + 1, cur / 2)) := by
        simp [divStep, hle]
      rw [hst]
      obtain ⟨h1, h2, h3⟩ := ih (rem - cur) (2 * quot + 1) (cur / 2)
      have hqlen : (bitEncode (2 * quot + 1)).length ≤ (bitEncode quot).length + 1 := by
        change (encodeNat (2 * quot + 1)).length ≤ (encodeNat quot).length + 1
        rw [encodeNat_bit1, List.length_cons]
      refine ⟨by omega, le_trans h2 (Nat.div_le_self cur 2), by omega⟩
    · have hst : divStep (rem, (quot, cur)) = (rem, (2 * quot, cur / 2)) := by
        simp [divStep, hle]
      rw [hst]
      obtain ⟨h1, h2, h3⟩ := ih rem (2 * quot) (cur / 2)
      have hqlen : (bitEncode (2 * quot)).length ≤ (bitEncode quot).length + 1 := by
        by_cases hq : quot = 0
        · subst hq; simp [bitEncode_nat_eq, encodeNat_zero]
        · change (encodeNat (2 * quot)).length ≤ (encodeNat quot).length + 1
          rw [encodeNat_bit0 hq, List.length_cons]
      refine ⟨h1, le_trans h2 (Nat.div_le_self cur 2), by omega⟩

theorem divStep_inv (a b n : ℕ) (hb : 0 < b) (ha : a < 2 ^ n) :
    ∀ k ≤ n + 1,
      let st := divStep^[k] (a, (0, b * 2 ^ n))
      a = st.2.1 * (b * 2 ^ (n + 1 - k)) + st.1 ∧
      st.1 < b * 2 ^ (n + 1 - k) ∧
      (k ≤ n → st.2.2 = b * 2 ^ (n - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, zero_mul, zero_add, true_and]
    have h1 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ (n + 1) ≤ b * 2 ^ (n + 1) := Nat.le_mul_of_pos_left _ hb
    exact ⟨by omega, fun _ => trivial⟩
  | succ k ih =>
    intro hk
    obtain ⟨heq, hlt, hcur⟩ := ih (by omega)
    have hkn : k ≤ n := by omega
    have hc : (divStep^[k] (a, (0, b * 2 ^ n))).2.2 = b * 2 ^ (n - k) := hcur hkn
    set st := divStep^[k] (a, (0, b * 2 ^ n))
    have hpow_split : b * 2 ^ (n + 1 - k) = 2 * (b * 2 ^ (n - k)) := by
      have hexp : n + 1 - k = (n - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hnext_exp : n + 1 - (k + 1) = n - k := by omega
    have hdiv2 : (b * 2 ^ (n - k)) / 2 = if k + 1 ≤ n then b * 2 ^ (n - (k + 1)) else b / 2 := by
      split_ifs with hle
      · have hexp : n - k = (n - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ, show b * (2 ^ (n - (k + 1)) * 2) = (b * 2 ^ (n - (k + 1))) * 2 by ring,
          Nat.mul_div_cancel _ (by omega)]
      · have heq0 : n - k = 0 := by omega
        rw [heq0, pow_zero, mul_one]
    rw [Function.iterate_succ_apply']
    change let st' := divStep st; _
    by_cases hcmp : st.2.2 ≤ st.1
    · have hst' : divStep st = (st.1 - st.2.2, (2 * st.2.1 + 1, st.2.2 / 2)) := by
        simp [divStep, hcmp]
      dsimp only
      rw [hc] at hcmp
      rw [hst', hnext_exp, hc]
      refine ⟨?_, ?_, fun hle => by rw [hdiv2, ite_eq_left hle]⟩
      · rw [heq, hpow_split]
        have : st.1 = (st.1 - b * 2 ^ (n - k)) + b * 2 ^ (n - k) := by omega
        linarith
      · rw [hpow_split] at hlt; omega
    · have hst' : divStep st = (st.1, (2 * st.2.1, st.2.2 / 2)) := by
        simp [divStep, hcmp]
      dsimp only
      rw [hc] at hcmp
      rw [hst', hnext_exp, hc]
      refine ⟨?_, by omega, fun hle => by rw [hdiv2, ite_eq_left hle]⟩
      · rw [heq, hpow_split]; ring

def natDivMod (p : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p.2 = 0) then (0, p.1) else (p.1 / p.2, p.1 % p.2)

theorem isPolyTime_natDivMod : IsPolyTime natDivMod := by
  have hstep : IsPolyTime divStep := by
    have hcmp : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => decide (s.2.2 ≤ s.1)) :=
      isPolyTime_seq (isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_snd) isPolyTime_fst)
        isPolyTime_natLe
    have hrem1 : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => s.1 - s.2.2) :=
      isPolyTime_seq (isPolyTime_pair isPolyTime_fst (isPolyTime_seq isPolyTime_snd isPolyTime_snd))
        isPolyTime_natSub
    have hq1 : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => 2 * s.2.1 + 1) := by
      have h : (fun s : ℕ × (ℕ × ℕ) => 2 * s.2.1 + 1) =
          fun s => 2 * s.2.1 + if true then 1 else 0 := rfl
      rw [h]
      simpa using isPolyTime_seq
        (isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_fst) (isPolyTime_const true))
        isPolyTime_natMul2Add
    have hq0 : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => 2 * s.2.1) :=
      isPolyTime_seq (isPolyTime_seq isPolyTime_snd isPolyTime_fst) isPolyTime_natDouble
    have hc2 : IsPolyTime (fun s : ℕ × (ℕ × ℕ) => s.2.2 / 2) :=
      isPolyTime_seq (isPolyTime_seq isPolyTime_snd isPolyTime_snd) isPolyTime_natDiv2
    exact isPolyTime_ite hcmp
      (isPolyTime_pair hrem1 (isPolyTime_pair hq1 hc2))
      (isPolyTime_pair isPolyTime_fst (isPolyTime_pair hq0 hc2))
  have hiter : IsPolyTime (fun q : List Bool × (ℕ × (ℕ × ℕ)) => divStep^[q.1.length] q.2) := by
    refine isPolyTime_iter divStep hstep (6 * Polynomial.X + 8) (fun u ⟨rem, quot, cur⟩ k hk => ?_)
    obtain ⟨h1, h2, h3⟩ := divStep_bound k rem quot cur
    set st := divStep^[k] (rem, (quot, cur))
    have hrem_len : (bitEncode st.1).length ≤ (bitEncode rem).length :=
      length_encodeNat_le (lt_of_le_of_lt h1 (lt_two_pow_length_encodeNat rem))
    have hcur_len : (bitEncode st.2.2).length ≤ (bitEncode cur).length :=
      length_encodeNat_le (lt_of_le_of_lt h2 (lt_two_pow_length_encodeNat cur))
    have hL : (bitEncode (u, (rem, (quot, cur)))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode rem).length + 1 +
          (2 * (bitEncode quot).length + 1 + (bitEncode cur).length)) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len, bitEncode_pair_len]
    change (bitEncode st).length ≤ _
    rw [hst_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  let runDiv : ℕ × ℕ → ℕ × ℕ := fun p =>
    let u := List.replicate (bitEncode p.1).length false
    let st := divStep^[(false :: u).length] (p.1, (0, p.2 * 2 ^ u.length))
    (st.2.1, st.1)
  have hrunDiv : IsPolyTime runDiv := by
    have hu : IsPolyTime (fun p : ℕ × ℕ => List.replicate (bitEncode p.1).length false) :=
      isPolyTime_seq isPolyTime_fst isPolyTime_unaryLen
    have hcnt : IsPolyTime (fun p : ℕ × ℕ => false :: List.replicate (bitEncode p.1).length false) :=
      isPolyTime_seq hu isPolyTime_unarySucc
    have hcur : IsPolyTime (fun p : ℕ × ℕ => p.2 * 2 ^ (List.replicate (bitEncode p.1).length false).length) :=
      isPolyTime_seq (isPolyTime_pair hu isPolyTime_snd) isPolyTime_shiftLeft
    have hinit : IsPolyTime (fun p : ℕ × ℕ =>
        (false :: List.replicate (bitEncode p.1).length false,
          (p.1, (0, p.2 * 2 ^ (List.replicate (bitEncode p.1).length false).length)))) :=
      isPolyTime_pair hcnt (isPolyTime_pair isPolyTime_fst (isPolyTime_pair (isPolyTime_const 0) hcur))
    exact isPolyTime_seq (isPolyTime_seq hinit hiter)
      (isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_fst) isPolyTime_fst)
  have heq : natDivMod = fun p => if decide (p.2 = 0) then (0, p.1) else runDiv p := by
    funext ⟨a, b⟩
    by_cases hb : b = 0
    · simp [natDivMod, hb]
    · simp only [natDivMod, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [runDiv]
      rw [List.length_cons, List.length_replicate]
      obtain ⟨heq_a, hlt_r, _⟩ := divStep_inv a b (bitEncode a).length (Nat.pos_of_ne_zero hb)
        (lt_two_pow_length_encodeNat a) ((bitEncode a).length + 1) le_rfl
      simp only [Nat.sub_self, pow_zero, mul_one] at heq_a hlt_r
      have hdiv_eq : a / b = (divStep^[(bitEncode a).length + 1] (a, (0, b * 2 ^ (bitEncode a).length))).2.1 := by
        conv_lhs => rw [heq_a]
        rw [mul_comm _ b, Nat.mul_add_div (Nat.pos_of_ne_zero hb), Nat.div_eq_of_lt hlt_r, add_zero]
      have hmod_eq : a % b = (divStep^[(bitEncode a).length + 1] (a, (0, b * 2 ^ (bitEncode a).length))).1 := by
        conv_lhs => rw [heq_a]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_r]
      exact Prod.ext hdiv_eq hmod_eq
  rw [heq]
  exact isPolyTime_ite (isPolyTime_seq isPolyTime_snd isPolyTime_natIsZero)
    (isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst) hrunDiv

/- ## Section 4: Generic List Combinators & Exact LP Feasibility Checker -/

theorem isPolyTime_output_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x : α, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨Tf⟩ := hf
  obtain ⟨B, hB⟩ : ∃ B, ∀ l, pushes (Tf.tm.m l) ≤ B := by
    let _ := Tf.tm.ΛFin
    exact ⟨∑ l, pushes (Tf.tm.m l), fun l =>
      Finset.single_le_sum (f := fun l => pushes (Tf.tm.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)⟩
  refine ⟨Polynomial.X + (B : Polynomial ℕ) * Tf.time, fun x => ?_⟩
  obtain ⟨⟨t, ht⟩, htle⟩ := Tf.outputsFun x
  have h1 : (bitEncode (f x)).length ≤
      ((initList Tf.tm ((bitEncode x).map Tf.inputAlphabet.symm)).stk Tf.tm.k₁).length + B * t := by
    have hrun := len_run Tf.tm.m B hB Tf.tm.k₁ t _ _ ht
    rw [halt_k1, List.length_map] at hrun
    exact hrun
  have h2 : ((initList Tf.tm ((bitEncode x).map Tf.inputAlphabet.symm)).stk Tf.tm.k₁).length ≤
      (bitEncode x).length := by
    have hi := init_len Tf.tm ((bitEncode x).map Tf.inputAlphabet.symm) Tf.tm.k₁
    rwa [List.length_map] at hi
  have htle' : t ≤ Tf.time.eval (bitEncode x).length := htle
  have hBt : B * t ≤ B * Tf.time.eval (bitEncode x).length := Nat.mul_le_mul_left B htle'
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_natCast, Nat.cast_id]
  omega

theorem isPolyTime_ofSameEncode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (hf : ∀ x, bitEncode (f x) = bitEncode x) : IsPolyTime f := by
  let prog : Unit → TM2.Stmt (fun _ : Stk4 => Bool) Unit Unit := fun _ => .halt
  refine mkBoolPolyTime f () () prog 1 (fun x => ⟨1, by simp, ?_⟩)
  rw [iter_step, hf]; rfl

theorem isPolyTime_boolAnd : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h : (fun p : Bool × Bool => p.1 && p.2) = fun p => if p.1 then p.2 else false := by
    funext ⟨a, b⟩; cases a <;> rfl
  rw [h]
  exact isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)

theorem isPolyTime_boolNot : IsPolyTime (fun b : Bool => !b) := by
  have h : (fun b : Bool => !b) = fun b => if b then false else true := by
    funext b; cases b <;> rfl
  rw [h]
  exact isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)

theorem isPolyTime_natEq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h : (fun p : ℕ × ℕ => decide (p.1 = p.2)) =
      fun p => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1) := by
    funext ⟨a, b⟩; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp_all <;> omega
  rw [h]
  exact isPolyTime_seq
    (isPolyTime_pair isPolyTime_natLe
      (isPolyTime_seq (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_natLe))
    isPolyTime_boolAnd

theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h : (fun p : ℕ × ℕ => decide (p.1 < p.2)) = fun p => !decide (p.2 ≤ p.1) := by
    funext ⟨a, b⟩; by_cases h1 : b ≤ a
    · simp [h1]
    · simp [h1]; omega
  rw [h]
  exact isPolyTime_seq
    (isPolyTime_seq (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_natLe)
    isPolyTime_boolNot

theorem isPolyTime_natMin : IsPolyTime (fun p : ℕ × ℕ => min p.1 p.2) := by
  have h : (fun p : ℕ × ℕ => min p.1 p.2) = fun p => if decide (p.1 ≤ p.2) then p.1 else p.2 := by
    funext ⟨a, b⟩; by_cases h1 : a ≤ b
    · simp [h1]
    · simp [h1]; omega
  rw [h]
  exact isPolyTime_ite isPolyTime_natLe isPolyTime_fst isPolyTime_snd

theorem isPolyTime_natDiv : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  have h : (fun p : ℕ × ℕ => p.1 / p.2) = fun p => (natDivMod p).1 := by
    funext ⟨a, b⟩; by_cases hb : b = 0 <;> simp [natDivMod, hb]
  rw [h]
  exact isPolyTime_seq isPolyTime_natDivMod isPolyTime_fst

/- ### Ergonomic `IsPolyTime` Combinators -/

theorem pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).1) := isPolyTime_seq hf isPolyTime_fst

theorem pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).2) := isPolyTime_seq hf isPolyTime_snd

theorem pt_add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x + g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natAdd

theorem pt_sub {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x - g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natSub

theorem pt_mul {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x * g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natMul

theorem pt_div {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x / g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natDiv

theorem pt_min {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => min (f x) (g x)) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natMin

theorem pt_le {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => decide (f x ≤ g x)) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natLe

theorem pt_lt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => decide (f x < g x)) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natLt

theorem pt_eq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => decide (f x = g x)) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_natEq

theorem pt_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_boolAnd

theorem pt_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x || g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_boolOr

theorem pt_not {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun x => !f x) :=
  isPolyTime_seq hf isPolyTime_boolNot

/- ### Generic List Encoding & Primitives -/

theorem bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

theorem bitEncode_list_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem bitEncode_list_cons_len {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  rw [bitEncode_list_cons, List.length_append, length_delimit]

theorem bitEncode_list_append_len {α : Type} [BitstringEncoding α] (u v : List α) :
    (bitEncode (u ++ v)).length = (bitEncode u).length + (bitEncode v).length := by
  rw [bitEncode_list_append, List.length_append]

theorem bitEncode_list_reverse_len {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l.reverse).length = (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, bitEncode_list_append_len, ih, bitEncode_list_cons_len,
      bitEncode_list_cons_len, bitEncode_list_nil, List.length_nil]
    omega

theorem list_len_le_bitEncode {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.length_cons, bitEncode_list_cons_len]; omega

theorem bitEncode_mem_le {α : Type} [BitstringEncoding α] {a : α} {l : List α}
    (h : a ∈ l) : (bitEncode a).length ≤ (bitEncode l).length := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    rw [bitEncode_list_cons_len]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

theorem isPolyTime_listCons {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  isPolyTime_ofSameEncode _ (fun _ => rfl)

theorem pt_cons {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} {g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x :: g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_listCons

theorem pt_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_seq (isPolyTime_pair hf hg) isPolyTime_listAppend

def listUncons {α : Type} (d : α) : List α → Bool × (α × List α)
  | [] => (false, (d, []))
  | a :: t => (true, (a, t))

theorem isPolyTime_listUncons {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (listUncons d) := by
  let prog : Unit → TM2.Stmt (fun _ : Stk4 => Bool) Unit (Option Bool) := fun _ =>
    .peek Stk4.s0 (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push Stk4.s0 (fun _ => false) <|
          .push Stk4.s0 (fun _ => true) <|
          .push Stk4.s0 (fun _ => true) <|
          .load (fun _ => none) .halt)
        (pushListStmt (bitEncode (false, (d, ([] : List α)))).reverse
          (.load (fun _ => none) .halt))
  refine mkBoolPolyTime (listUncons d) () none prog 1 (fun l => ?_)
  refine ⟨1, by simp, ?_⟩
  cases l with
  | nil =>
    rw [iter_step]
    change some (TM2.stepAux (prog ()) none (mk4 [] [] [] [])) = _
    simp [prog, listUncons, stepAux_pushListStmt]
  | cons a t =>
    have hne : bitEncode (a :: t) ≠ [] := by
      rw [bitEncode_list_cons]
      cases bitEncode a <;> simp [delimit]
    cases henc : bitEncode (a :: t) with
    | nil => exact absurd henc hne
    | cons b bs =>
      have hout : bitEncode (listUncons d (a :: t)) = true :: true :: false :: b :: bs := by
        change true :: true :: false :: (delimit (bitEncode a) ++ bitEncode t) = _
        exact congrArg (fun r => true :: true :: false :: r) henc
      rw [hout, iter_step]
      simp [prog]

theorem isPolyTime_listTail {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun l : List α => l.tail) := by
  have h : (fun l : List α => l.tail) = fun l => (listUncons d l).2.2 := by
    funext l; cases l <;> rfl
  rw [h]
  exact pt_snd (pt_snd (isPolyTime_listUncons d))

/- ### Derived List Combinators: `listRev`, `listToUnary`, `listLen`, `listReplicate`, `listMap`, `zipMapD` -/

def revStep {α : Type} (d : α) (p : List α × List α) : List α × List α :=
  let u := listUncons d p.1
  if u.1 then (u.2.2, u.2.1 :: p.2) else p

theorem revStep_len_eq {α : Type} [BitstringEncoding α] (d : α) (k : ℕ) (xs acc : List α) :
    (bitEncode ((revStep d)^[k] (xs, acc)).1).length +
      (bitEncode ((revStep d)^[k] (xs, acc)).2).length =
      (bitEncode xs).length + (bitEncode acc).length := by
  induction k generalizing xs acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [revStep, listUncons] using ih [] acc
    | cons a t =>
      simp only [revStep, listUncons, ↓reduceIte]
      rw [ih t (a :: acc), bitEncode_list_cons_len, bitEncode_list_cons_len]; omega

theorem revStep_eq {α : Type} (d : α) : ∀ (k : ℕ) (xs acc : List α),
    xs.length ≤ k → ((revStep d)^[k] (xs, acc)).2 = xs.reverse ++ acc
  | k, [], acc, _ => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa [revStep, listUncons] using ih
  | 0, _ :: _, _, h => by simp at h
  | k + 1, a :: t, acc, h => by
    rw [Function.iterate_succ_apply]
    simp only [revStep, listUncons, ↓reduceIte]
    rw [revStep_eq d k t (a :: acc) (by simp at h; omega), List.reverse_cons, List.append_assoc]
    rfl

theorem isPolyTime_listRev {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun l : List α => l.reverse) := by
  have hstep : IsPolyTime (revStep d) := by
    have hu : IsPolyTime (fun p : List α × List α => listUncons d p.1) :=
      isPolyTime_seq isPolyTime_fst (isPolyTime_listUncons d)
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_pair (pt_snd (pt_snd hu)) (pt_cons (pt_fst (pt_snd hu)) isPolyTime_snd))
      isPolyTime_id
  have hiter : IsPolyTime (fun q : List Bool × (List α × List α) => (revStep d)^[q.1.length] q.2) := by
    refine isPolyTime_iter (revStep d) hstep (4 * Polynomial.X + 4) (fun u ⟨xs, acc⟩ k _ => ?_)
    have heq := revStep_len_eq d k xs acc
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hfn : (fun l : List α => l.reverse) =
      fun l => ((revStep d)^[(List.replicate (bitEncode l).length false).length] (l, [])).2 := by
    funext l
    rw [List.length_replicate, revStep_eq d (bitEncode l).length l [] (list_len_le_bitEncode l),
      List.append_nil]
  rw [hfn]
  have hprep : IsPolyTime (fun l : List α =>
      (List.replicate (bitEncode l).length false, (l, ([] : List α)))) :=
    isPolyTime_pair isPolyTime_unaryLen (isPolyTime_pair isPolyTime_id (isPolyTime_const []))
  exact pt_snd (isPolyTime_seq hprep hiter)

def toUnaryStep {α : Type} (d : α) (p : List α × List Bool) : List α × List Bool :=
  let u := listUncons d p.1
  if u.1 then (u.2.2, false :: p.2) else p

theorem toUnaryStep_spec {α : Type} [BitstringEncoding α] (d : α) :
    ∀ (k : ℕ) (xs : List α) (acc : List Bool),
      (bitEncode ((toUnaryStep d)^[k] (xs, acc)).1).length ≤ (bitEncode xs).length ∧
      ((toUnaryStep d)^[k] (xs, acc)).2.length ≤ acc.length + k ∧
      (xs.length ≤ k → ((toUnaryStep d)^[k] (xs, acc)).2 = List.replicate xs.length false ++ acc)
  | 0, xs, acc => by
    refine ⟨le_rfl, by simp, fun h => ?_⟩
    cases xs with
    | nil => simp
    | cons _ _ => simp at h
  | k + 1, xs, acc => by
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      simp only [toUnaryStep, listUncons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := toUnaryStep_spec d k [] acc
      exact ⟨h1, by omega, fun _ => h3 (Nat.zero_le _)⟩
    | cons a t =>
      simp only [toUnaryStep, listUncons, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := toUnaryStep_spec d k t (false :: acc)
      refine ⟨le_trans h1 (by rw [bitEncode_list_cons_len]; omega),
        by simp at h2; omega, fun hk => ?_⟩
      rw [h3 (by simp at hk; omega), List.length_cons, List.replicate_succ']
      simp [List.append_assoc]

theorem isPolyTime_listToUnary {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun l : List α => List.replicate l.length false) := by
  have hstep : IsPolyTime (toUnaryStep d) := by
    have hu : IsPolyTime (fun p : List α × List Bool => listUncons d p.1) :=
      isPolyTime_seq isPolyTime_fst (isPolyTime_listUncons d)
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_pair (pt_snd (pt_snd hu)) (isPolyTime_seq isPolyTime_snd isPolyTime_unarySucc))
      isPolyTime_id
  have hiter : IsPolyTime (fun q : List Bool × (List α × List Bool) =>
      (toUnaryStep d)^[q.1.length] q.2) := by
    refine isPolyTime_iter (toUnaryStep d) hstep (4 * Polynomial.X + 4) (fun u ⟨xs, acc⟩ k hk => ?_)
    obtain ⟨h1, h2, _⟩ := toUnaryStep_spec d k xs acc
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_listBool_length, bitEncode_listBool_length, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hfn : (fun l : List α => List.replicate l.length false) =
      fun l => ((toUnaryStep d)^[(List.replicate (bitEncode l).length false).length] (l, [])).2 := by
    funext l
    rw [List.length_replicate,
      (toUnaryStep_spec d (bitEncode l).length l []).2.2 (list_len_le_bitEncode l),
      List.append_nil]
  rw [hfn]
  have hprep : IsPolyTime (fun l : List α =>
      (List.replicate (bitEncode l).length false, (l, ([] : List Bool)))) :=
    isPolyTime_pair isPolyTime_unaryLen (isPolyTime_pair isPolyTime_id (isPolyTime_const []))
  exact pt_snd (isPolyTime_seq hprep hiter)

def lenStep {α : Type} (d : α) (p : List α × ℕ) : List α × ℕ :=
  let u := listUncons d p.1
  if u.1 then (u.2.2, p.2 + 1) else p

theorem lenStep_spec {α : Type} [BitstringEncoding α] (d : α) :
    ∀ (k : ℕ) (xs : List α) (n : ℕ),
      (bitEncode ((lenStep d)^[k] (xs, n)).1).length ≤ (bitEncode xs).length ∧
      ((lenStep d)^[k] (xs, n)).2 ≤ n + k ∧
      (xs.length ≤ k → ((lenStep d)^[k] (xs, n)).2 = xs.length + n)
  | 0, xs, n => by
    refine ⟨le_rfl, by simp, fun h => ?_⟩
    cases xs with
    | nil => simp
    | cons _ _ => simp at h
  | k + 1, xs, n => by
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      simp only [lenStep, listUncons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := lenStep_spec d k [] n
      exact ⟨h1, by omega, fun _ => h3 (Nat.zero_le _)⟩
    | cons a t =>
      simp only [lenStep, listUncons, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := lenStep_spec d k t (n + 1)
      refine ⟨le_trans h1 (by rw [bitEncode_list_cons_len]; omega), by omega, fun hk => ?_⟩
      rw [h3 (by simp at hk; omega), List.length_cons]; omega

theorem isPolyTime_listLen {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun l : List α => l.length) := by
  have hstep : IsPolyTime (lenStep d) := by
    have hu : IsPolyTime (fun p : List α × ℕ => listUncons d p.1) :=
      isPolyTime_seq isPolyTime_fst (isPolyTime_listUncons d)
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_pair (pt_snd (pt_snd hu)) (pt_add isPolyTime_snd (isPolyTime_const 1)))
      isPolyTime_id
  have hiter : IsPolyTime (fun q : List Bool × (List α × ℕ) => (lenStep d)^[q.1.length] q.2) := by
    refine isPolyTime_iter (lenStep d) hstep (4 * Polynomial.X + 6) (fun u ⟨xs, n⟩ k hk => ?_)
    obtain ⟨h1, h2, _⟩ := lenStep_spec d k xs n
    have hn_len : (bitEncode ((lenStep d)^[k] (xs, n)).2).length ≤ (bitEncode n).length + k + 1 := by
      have hlt_n : n < 2 ^ (bitEncode n).length := lt_two_pow_bitEncode_nat n
      have hlt_k : k < 2 ^ k := Nat.lt_two_pow_self
      have hlt : ((lenStep d)^[k] (xs, n)).2 < 2 ^ ((bitEncode n).length + k + 1) := by
        have hp1 : 2 ^ (bitEncode n).length ≤ 2 ^ ((bitEncode n).length + k) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : 2 ^ k ≤ 2 ^ ((bitEncode n).length + k) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ]; omega
      exact length_encodeNat_le hlt
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hfn : (fun l : List α => l.length) =
      fun l => ((lenStep d)^[(List.replicate (bitEncode l).length false).length] (l, 0)).2 := by
    funext l
    rw [List.length_replicate,
      (lenStep_spec d (bitEncode l).length l 0).2.2 (list_len_le_bitEncode l), add_zero]
  rw [hfn]
  have hprep : IsPolyTime (fun l : List α =>
      (List.replicate (bitEncode l).length false, (l, (0 : ℕ)))) :=
    isPolyTime_pair isPolyTime_unaryLen (isPolyTime_pair isPolyTime_id (isPolyTime_const 0))
  exact pt_snd (isPolyTime_seq hprep hiter)

def repStep {α : Type} (p : α × List α) : α × List α := (p.1, p.1 :: p.2)

theorem repStep_iter {α : Type} (k : ℕ) (x : α) (acc : List α) :
    repStep^[k] (x, acc) = (x, List.replicate k x ++ acc) := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change repStep^[k] (x, x :: acc) = _
    rw [ih (x :: acc), List.replicate_succ']
    simp [List.append_assoc]

theorem bitEncode_replicate_len {α : Type} [BitstringEncoding α] (k : ℕ) (x : α) :
    (bitEncode (List.replicate k x)).length = k * (2 * (bitEncode x).length + 1) := by
  induction k with
  | zero => simp [bitEncode_list_nil]
  | succ k ih =>
    rw [List.replicate_succ, bitEncode_list_cons_len, ih]; ring

theorem isPolyTime_listReplicate {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List Bool × α => List.replicate p.1.length p.2) := by
  have hstep : IsPolyTime (repStep (α := α)) :=
    isPolyTime_pair isPolyTime_fst isPolyTime_listCons
  have hiter : IsPolyTime (fun q : List Bool × (α × List α) => repStep^[q.1.length] q.2) := by
    refine isPolyTime_iter repStep hstep (2 * Polynomial.X * Polynomial.X + 4 * Polynomial.X + 4)
      (fun u ⟨x, acc⟩ k hk => ?_)
    rw [repStep_iter, bitEncode_pair_len, bitEncode_list_append_len, bitEncode_replicate_len]
    set L := (bitEncode (u, (x, acc))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (bitEncode x).length + 1 + (bitEncode acc).length) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hmul : k * (2 * (bitEncode x).length + 1) ≤ L * L :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h2L : 2 * L * L = 2 * (L * L) := by ring
    omega
  have hfn : (fun p : List Bool × α => List.replicate p.1.length p.2) =
      fun p => (repStep^[p.1.length] (p.2, [])).2 := by
    funext ⟨u, x⟩; rw [repStep_iter, List.append_nil]
  rw [hfn]
  have hprep : IsPolyTime (fun p : List Bool × α => (p.1, (p.2, ([] : List α)))) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  exact pt_snd (isPolyTime_seq hprep hiter)

def mapStep {α β γ : Type} (da : α) (f : γ × α → β)
    (st : γ × (List α × List β)) : γ × (List α × List β) :=
  let u := listUncons da st.2.1
  if u.1 then (st.1, (u.2.2, f (st.1, u.2.1) :: st.2.2)) else st

theorem mapStep_spec {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (da : α) (f : γ × α → β) (M : ℕ) :
    ∀ (k : ℕ) (c : γ) (xs : List α) (acc : List β),
      (∀ a ∈ xs, (bitEncode (f (c, a))).length ≤ M) →
      ((mapStep da f)^[k] (c, (xs, acc))).1 = c ∧
      (bitEncode ((mapStep da f)^[k] (c, (xs, acc))).2.1).length ≤ (bitEncode xs).length ∧
      (bitEncode ((mapStep da f)^[k] (c, (xs, acc))).2.2).length ≤
        (bitEncode acc).length + k * (2 * M + 1) ∧
      (xs.length ≤ k →
        ((mapStep da f)^[k] (c, (xs, acc))).2.2 = (xs.map (fun a => f (c, a))).reverse ++ acc)
  | 0, c, xs, acc, _ => by
    refine ⟨rfl, le_rfl, by simp, fun h => ?_⟩
    cases xs with
    | nil => simp
    | cons _ _ => simp at h
  | k + 1, c, xs, acc, hM => by
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      simp only [mapStep, listUncons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := mapStep_spec da f M k c [] acc (by simp)
      refine ⟨h1, h2, ?_, fun _ => h4 (Nat.zero_le _)⟩
      rw [Nat.succ_mul]; omega
    | cons a t =>
      simp only [mapStep, listUncons, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := mapStep_spec da f M k c t (f (c, a) :: acc)
        (fun x hx => hM x (List.mem_cons_of_mem a hx))
      have hfa : (bitEncode (f (c, a))).length ≤ M := hM a (List.mem_cons_self ..)
      rw [bitEncode_list_cons_len] at h3
      refine ⟨h1, le_trans h2 (by rw [bitEncode_list_cons_len]; omega), ?_, fun hk => ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [h4 (by simp at hk; omega), List.map_cons, List.reverse_cons, List.append_assoc]; rfl

theorem isPolyTime_listMap {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (da : α) (db : β) (f : γ × α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : γ × List α => p.2.map (fun a => f (p.1, a))) := by
  obtain ⟨Pf, hPf⟩ := isPolyTime_output_bound hf
  have hstep : IsPolyTime (mapStep da f) := by
    have hu : IsPolyTime (fun st : γ × (List α × List β) => listUncons da st.2.1) :=
      isPolyTime_seq (pt_fst isPolyTime_snd) (isPolyTime_listUncons da)
    have hfa : IsPolyTime (fun st : γ × (List α × List β) => f (st.1, (listUncons da st.2.1).2.1)) :=
      isPolyTime_seq (isPolyTime_pair isPolyTime_fst (pt_fst (pt_snd hu))) hf
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_pair isPolyTime_fst
        (isPolyTime_pair (pt_snd (pt_snd hu)) (pt_cons hfa (pt_snd isPolyTime_snd))))
      isPolyTime_id
  have hiter : IsPolyTime (fun q : List Bool × (γ × (List α × List β)) =>
      (mapStep da f)^[q.1.length] q.2) := by
    refine isPolyTime_iter (mapStep da f) hstep
      (4 * Polynomial.X + 4 + Polynomial.X * (2 * Pf + 1))
      (fun u ⟨c, xs, acc⟩ k hk => ?_)
    set L := (bitEncode (u, (c, (xs, acc)))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (bitEncode c).length + 1 +
        (2 * (bitEncode xs).length + 1 + (bitEncode acc).length)) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hM : ∀ a ∈ xs, (bitEncode (f (c, a))).length ≤ Pf.eval L := fun a ha => by
      have ha_le := bitEncode_mem_le ha
      have hca : (bitEncode (c, a)).length ≤ L := by rw [bitEncode_pair_len]; omega
      exact le_trans (hPf (c, a)) (poly_mono Pf hca)
    set st := (mapStep da f)^[k] (c, (xs, acc))
    obtain ⟨h1, h2, h3, _⟩ := mapStep_spec da f (Pf.eval L) k c xs acc hM
    have h1' : st.1 = c := h1
    have h2' : (bitEncode st.2.1).length ≤ (bitEncode xs).length := h2
    have h3' : (bitEncode st.2.2).length ≤ (bitEncode acc).length + k * (2 * Pf.eval L + 1) := h3
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2]
    change (bitEncode st).length ≤ _
    rw [hst_len, h1']
    have hk_le : k * (2 * Pf.eval L + 1) ≤ L * (2 * Pf.eval L + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega
  have hfn : (fun p : γ × List α => p.2.map (fun a => f (p.1, a))) =
      fun p => (((mapStep da f)^[(List.replicate (bitEncode p.2).length false).length]
        (p.1, (p.2, ([] : List β)))).2.2).reverse := by
    funext ⟨c, xs⟩
    rw [List.length_replicate]
    set M := Pf.eval (2 * (bitEncode c).length + 1 + (bitEncode xs).length)
    have hM : ∀ a ∈ xs, (bitEncode (f (c, a))).length ≤ M := fun a ha => by
      have ha_le := bitEncode_mem_le ha
      exact le_trans (hPf (c, a)) (poly_mono Pf (by rw [bitEncode_pair_len]; omega))
    have h4 := (mapStep_spec da f M (bitEncode xs).length c xs [] hM).2.2.2
      (list_len_le_bitEncode xs)
    rw [h4, List.append_nil, List.reverse_reverse]
  rw [hfn]
  have hprep : IsPolyTime (fun p : γ × List α =>
      (List.replicate (bitEncode p.2).length false, (p.1, (p.2, ([] : List β))))) :=
    isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_unaryLen)
      (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const [])))
  exact isPolyTime_seq (pt_snd (pt_snd (isPolyTime_seq hprep hiter))) (isPolyTime_listRev db)

def zipMapD {α β γ : Type} (db : β) (f : α × β → γ) : List α → List β → List γ
  | [], _ => []
  | a :: as, [] => f (a, db) :: zipMapD db f as []
  | a :: as, b :: bs => f (a, b) :: zipMapD db f as bs

theorem zipMapD_length {α β γ : Type} (db : β) (f : α × β → γ) :
    ∀ (xs : List α) (ys : List β), (zipMapD db f xs ys).length = xs.length
  | [], _ => rfl
  | _ :: as, [] => by simp [zipMapD, zipMapD_length db f as []]
  | _ :: as, _ :: bs => by simp [zipMapD, zipMapD_length db f as bs]

theorem zipMapD_getElem? {α β γ : Type} (db : β) (f : α × β → γ) :
    ∀ (xs : List α) (ys : List β) (i : ℕ),
      (zipMapD db f xs ys)[i]? = xs[i]?.map (fun a => f (a, ys[i]?.getD db))
  | [], _, _ => by simp [zipMapD]
  | a :: as, [], 0 => by simp [zipMapD]
  | a :: as, [], i + 1 => by simp [zipMapD, zipMapD_getElem? db f as [] i]
  | a :: as, b :: bs, 0 => by simp [zipMapD]
  | a :: as, b :: bs, i + 1 => by simp [zipMapD, zipMapD_getElem? db f as bs i]

def zipStep {α β γ : Type} (da : α) (db : β) (f : α × β → γ)
    (st : List α × (List β × List γ)) : List α × (List β × List γ) :=
  let ua := listUncons da st.1
  let ub := listUncons db st.2.1
  if ua.1 then (ua.2.2, (ub.2.2, f (ua.2.1, ub.2.1) :: st.2.2)) else st

theorem zipStep_spec {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (da : α) (db : β) (f : α × β → γ) (M : ℕ) :
    ∀ (k : ℕ) (xs : List α) (ys : List β) (acc : List γ),
      (∀ a ∈ xs, (∀ b ∈ ys, (bitEncode (f (a, b))).length ≤ M) ∧
        (bitEncode (f (a, db))).length ≤ M) →
      (bitEncode ((zipStep da db f)^[k] (xs, (ys, acc))).1).length ≤ (bitEncode xs).length ∧
      (bitEncode ((zipStep da db f)^[k] (xs, (ys, acc))).2.1).length ≤ (bitEncode ys).length ∧
      (bitEncode ((zipStep da db f)^[k] (xs, (ys, acc))).2.2).length ≤
        (bitEncode acc).length + k * (2 * M + 1) ∧
      (xs.length ≤ k →
        ((zipStep da db f)^[k] (xs, (ys, acc))).2.2 = (zipMapD db f xs ys).reverse ++ acc)
  | 0, xs, ys, acc, _ => by
    refine ⟨le_rfl, le_rfl, by simp, fun h => ?_⟩
    cases xs with
    | nil => simp [zipMapD]
    | cons _ _ => simp at h
  | k + 1, xs, ys, acc, hM => by
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      simp only [zipStep, listUncons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := zipStep_spec da db f M k [] ys acc (by simp)
      refine ⟨h1, h2, ?_, fun _ => h4 (Nat.zero_le _)⟩
      rw [Nat.succ_mul]; omega
    | cons a as =>
      cases ys with
      | nil =>
        simp only [zipStep, listUncons, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := zipStep_spec da db f M k as [] (f (a, db) :: acc)
          (fun x hx => hM x (List.mem_cons_of_mem a hx))
        have hfa : (bitEncode (f (a, db))).length ≤ M := (hM a (List.mem_cons_self ..)).2
        rw [bitEncode_list_cons_len] at h3
        refine ⟨le_trans h1 (by rw [bitEncode_list_cons_len]; omega), h2, ?_, fun hk => ?_⟩
        · rw [Nat.succ_mul]; omega
        · rw [h4 (by simp at hk; omega), zipMapD, List.reverse_cons, List.append_assoc]; rfl
      | cons b bs =>
        simp only [zipStep, listUncons, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := zipStep_spec da db f M k as bs (f (a, b) :: acc)
          (fun x hx => ⟨fun y hy => (hM x (List.mem_cons_of_mem a hx)).1 y (List.mem_cons_of_mem b hy),
            (hM x (List.mem_cons_of_mem a hx)).2⟩)
        have hfa : (bitEncode (f (a, b))).length ≤ M :=
          (hM a (List.mem_cons_self ..)).1 b (List.mem_cons_self ..)
        rw [bitEncode_list_cons_len] at h3
        refine ⟨le_trans h1 (by rw [bitEncode_list_cons_len]; omega),
          le_trans h2 (by rw [bitEncode_list_cons_len]; omega), ?_, fun hk => ?_⟩
        · rw [Nat.succ_mul]; omega
        · rw [h4 (by simp at hk; omega), zipMapD, List.reverse_cons, List.append_assoc]; rfl

theorem isPolyTime_zipMapD {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (da : α) (db : β) (dc : γ) (f : α × β → γ) (hf : IsPolyTime f) :
    IsPolyTime (fun p : List α × List β => zipMapD db f p.1 p.2) := by
  obtain ⟨Pf, hPf⟩ := isPolyTime_output_bound hf
  have hstep : IsPolyTime (zipStep da db f) := by
    have hua : IsPolyTime (fun st : List α × (List β × List γ) => listUncons da st.1) :=
      isPolyTime_seq isPolyTime_fst (isPolyTime_listUncons da)
    have hub : IsPolyTime (fun st : List α × (List β × List γ) => listUncons db st.2.1) :=
      isPolyTime_seq (pt_fst isPolyTime_snd) (isPolyTime_listUncons db)
    have hfab : IsPolyTime (fun st : List α × (List β × List γ) =>
        f ((listUncons da st.1).2.1, (listUncons db st.2.1).2.1)) :=
      isPolyTime_seq (isPolyTime_pair (pt_fst (pt_snd hua)) (pt_fst (pt_snd hub))) hf
    exact isPolyTime_ite (pt_fst hua)
      (isPolyTime_pair (pt_snd (pt_snd hua))
        (isPolyTime_pair (pt_snd (pt_snd hub)) (pt_cons hfab (pt_snd isPolyTime_snd))))
      isPolyTime_id
  let Cdb : ℕ := (bitEncode db).length
  have hiter : IsPolyTime (fun q : List Bool × (List α × (List β × List γ)) =>
      (zipStep da db f)^[q.1.length] q.2) := by
    refine isPolyTime_iter (zipStep da db f) hstep
      (4 * Polynomial.X + 4 + Polynomial.X * (2 * Pf.comp (Polynomial.X + (Cdb : Polynomial ℕ)) + 1))
      (fun u ⟨xs, ys, acc⟩ k hk => ?_)
    set L := (bitEncode (u, (xs, (ys, acc)))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (bitEncode xs).length + 1 +
        (2 * (bitEncode ys).length + 1 + (bitEncode acc).length)) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hM : ∀ a ∈ xs, (∀ b ∈ ys, (bitEncode (f (a, b))).length ≤ Pf.eval (L + Cdb)) ∧
        (bitEncode (f (a, db))).length ≤ Pf.eval (L + Cdb) := fun a ha => by
      have ha_le := bitEncode_mem_le ha
      refine ⟨fun b hb => ?_, ?_⟩
      · have hb_le := bitEncode_mem_le hb
        have hab : (bitEncode (a, b)).length ≤ L + Cdb := by rw [bitEncode_pair_len]; omega
        exact le_trans (hPf (a, b)) (poly_mono Pf hab)
      · have hab : (bitEncode (a, db)).length ≤ L + Cdb := by rw [bitEncode_pair_len]; omega
        exact le_trans (hPf (a, db)) (poly_mono Pf hab)
    set st := (zipStep da db f)^[k] (xs, (ys, acc))
    obtain ⟨h1, h2, h3, _⟩ := zipStep_spec da db f (Pf.eval (L + Cdb)) k xs ys acc hM
    have h1' : (bitEncode st.1).length ≤ (bitEncode xs).length := h1
    have h2' : (bitEncode st.2.1).length ≤ (bitEncode ys).length := h2
    have h3' : (bitEncode st.2.2).length ≤ (bitEncode acc).length + k * (2 * Pf.eval (L + Cdb) + 1) := h3
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2]
    change (bitEncode st).length ≤ _
    rw [hst_len]
    have hk_le : k * (2 * Pf.eval (L + Cdb) + 1) ≤ L * (2 * Pf.eval (L + Cdb) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp,
      Polynomial.eval_natCast, Nat.cast_id]
    omega
  have hfn : (fun p : List α × List β => zipMapD db f p.1 p.2) =
      fun p => (((zipStep da db f)^[(List.replicate (bitEncode p.1).length false).length]
        (p.1, (p.2, ([] : List γ)))).2.2).reverse := by
    funext ⟨xs, ys⟩
    rw [List.length_replicate]
    set M := Pf.eval ((bitEncode xs).length * 2 + 1 + (bitEncode ys).length + Cdb)
    have hM : ∀ a ∈ xs, (∀ b ∈ ys, (bitEncode (f (a, b))).length ≤ M) ∧
        (bitEncode (f (a, db))).length ≤ M := fun a ha => by
      have ha_le := bitEncode_mem_le ha
      refine ⟨fun b hb => ?_, ?_⟩
      · have hb_le := bitEncode_mem_le hb
        exact le_trans (hPf (a, b)) (poly_mono Pf (by rw [bitEncode_pair_len]; omega))
      · exact le_trans (hPf (a, db)) (poly_mono Pf (by rw [bitEncode_pair_len]; omega))
    have h4 := (zipStep_spec da db f M (bitEncode xs).length xs ys [] hM).2.2.2
      (list_len_le_bitEncode xs)
    rw [h4, List.append_nil, List.reverse_reverse]
  rw [hfn]
  have hprep : IsPolyTime (fun p : List α × List β =>
      (List.replicate (bitEncode p.1).length false, (p.1, (p.2, ([] : List γ))))) :=
    isPolyTime_pair (isPolyTime_seq isPolyTime_fst isPolyTime_unaryLen)
      (isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const [])))
  exact isPolyTime_seq (pt_snd (pt_snd (isPolyTime_seq hprep hiter))) (isPolyTime_listRev dc)

end OMA.Helpers

end BayesSearch
