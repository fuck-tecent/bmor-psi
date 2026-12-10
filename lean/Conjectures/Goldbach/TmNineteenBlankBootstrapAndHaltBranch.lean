import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.SplitIfs

namespace GoldbachTmNineteenBootstrapAux

private def gb19 (s : Fin 19) :
    Option (Bool × Bool × Fin 19) × Option (Bool × Bool × Fin 19) :=
  if s.1 = 0 then (some (true, false, (10 : Fin 19)), some (true, false, (0 : Fin 19)))
  else if s.1 = 1 then (some (false, true, (12 : Fin 19)), some (false, false, (1 : Fin 19)))
  else if s.1 = 2 then (none, some (true, true, (3 : Fin 19)))
  else if s.1 = 3 then (some (false, true, (14 : Fin 19)), some (false, false, (4 : Fin 19)))
  else if s.1 = 4 then (some (true, false, (18 : Fin 19)), some (true, false, (13 : Fin 19)))
  else if s.1 = 5 then (some (true, true, (12 : Fin 19)), some (false, false, (5 : Fin 19)))
  else if s.1 = 6 then (some (true, true, (6 : Fin 19)), some (false, true, (7 : Fin 19)))
  else if s.1 = 7 then (some (true, true, (8 : Fin 19)), some (true, true, (7 : Fin 19)))
  else if s.1 = 8 then (some (false, false, (0 : Fin 19)), some (false, false, (11 : Fin 19)))
  else if s.1 = 9 then (some (true, false, (16 : Fin 19)), some (true, true, (2 : Fin 19)))
  else if s.1 = 10 then (some (true, true, (15 : Fin 19)), some (true, true, (9 : Fin 19)))
  else if s.1 = 11 then (some (true, false, (5 : Fin 19)), some (true, false, (11 : Fin 19)))
  else if s.1 = 12 then (some (false, true, (6 : Fin 19)), some (true, false, (1 : Fin 19)))
  else if s.1 = 13 then (some (false, false, (1 : Fin 19)), some (false, false, (13 : Fin 19)))
  else if s.1 = 14 then (some (false, true, (4 : Fin 19)), some (false, true, (9 : Fin 19)))
  else if s.1 = 15 then (some (false, true, (17 : Fin 19)), some (true, true, (15 : Fin 19)))
  else if s.1 = 16 then (some (false, true, (3 : Fin 19)), some (false, false, (10 : Fin 19)))
  else if s.1 = 17 then (some (false, false, (9 : Fin 19)), some (true, false, (4 : Fin 19)))
  else if s.1 = 18 then (some (true, false, (8 : Fin 19)), some (false, false, (16 : Fin 19)))
  else (none, none)

private def listGetD : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listGetD bs n

private def evalZip (l : List Bool) (c : Bool) (r : List Bool) (i : ℤ) : Bool :=
  if i = 0 then c
  else if 0 < i then listGetD r (i - 1).toNat
  else listGetD l (-i - 1).toNat

private def stepZip (st : Fin 19 × List Bool × Bool × List Bool) :
    Option (Fin 19 × List Bool × Bool × List Bool) :=
  let (s, l, c, r) := st
  let row := gb19 s
  (if c then row.2 else row.1).map fun (bit, right, q) =>
    if right then
      (q, bit :: l, r.headD false, r.tail)
    else
      (q, l.tail, l.headD false, bit :: r)

private def runZip (st : Fin 19 × List Bool × Bool × List Bool) :
    ℕ → Option (Fin 19 × List Bool × Bool × List Bool)
  | 0 => some st
  | t + 1 => (runZip st t).bind stepZip

private lemma listGetD_headD (xs : List Bool) : listGetD xs 0 = xs.headD false := by
  cases xs <;> rfl

private lemma listGetD_tail (xs : List Bool) (n : ℕ) :
    listGetD xs.tail n = listGetD xs (n + 1) := by
  cases xs <;> rfl

private lemma evalZip_step_right (l : List Bool) (c : Bool) (r : List Bool) (bit : Bool) (i : ℤ) :
    (if i + 1 = 0 then bit else evalZip l c r (i + 1)) =
      evalZip (bit :: l) (r.headD false) r.tail i := by
  unfold evalZip
  by_cases hi0 : i = 0
  · subst hi0
    simp [listGetD_headD]
  · by_cases hipos : 0 < i
    · have h1 : i + 1 ≠ 0 := by omega
      have h2 : 0 < i + 1 := by omega
      simp [hi0, hipos, h1, h2, listGetD_tail]
      congr 1
      omega
    · by_cases him1 : i + 1 = 0
      · have hnat : (-i - 1).toNat = 0 := by omega
        simp [hi0, hipos, him1, hnat, listGetD]
      · have hnotpos : ¬ (0 < i + 1) := by omega
        have hnat : (-i - 1).toNat = (-(i + 1) - 1).toNat + 1 := by omega
        simp [hi0, hipos, him1, hnotpos, hnat, listGetD]

private lemma evalZip_step_left (l : List Bool) (c : Bool) (r : List Bool) (bit : Bool) (i : ℤ) :
    (if i + -1 = 0 then bit else evalZip l c r (i + -1)) =
      evalZip l.tail (l.headD false) (bit :: r) i := by
  unfold evalZip
  by_cases hi0 : i = 0
  · subst hi0
    simp [listGetD_headD]
  · by_cases hipos : 0 < i
    · by_cases hi1 : i + -1 = 0
      · have hnat : (i - 1).toNat = 0 := by omega
        simp [hi0, hipos, hi1, hnat, listGetD]
      · have hpos2 : 0 < i + -1 := by omega
        have hnat : (i - 1).toNat = (i + -1 - 1).toNat + 1 := by omega
        simp [hi0, hipos, hi1, hpos2, hnat, listGetD]
    · have h1 : i + -1 ≠ 0 := by omega
      have hnotpos : ¬ (0 < i + -1) := by omega
      have hnat : (-(i + -1) - 1).toNat = (-i - 1).toNat + 1 := by omega
      simp [hi0, hipos, h1, hnotpos, hnat, listGetD_tail]

private def stepGB19 (c : Fin 19 × (ℤ → Bool)) : Option (Fin 19 × (ℤ → Bool)) :=
  let row := gb19 c.1
  (if c.2 0 then row.2 else row.1).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

private def runGB19 (c : Fin 19 × (ℤ → Bool)) (t : ℕ) : Option (Fin 19 × (ℤ → Bool)) :=
  Nat.rec (motive := fun _ => Option (Fin 19 × (ℤ → Bool))) (some c)
    (fun _ previous => previous.bind stepGB19) t

private lemma stepGB19_evalZip (st : Fin 19 × List Bool × Bool × List Bool) :
    stepGB19 (st.1, evalZip st.2.1 st.2.2.1 st.2.2.2) =
      (stepZip st).map (fun st' => (st'.1, evalZip st'.2.1 st'.2.2.1 st'.2.2.2)) := by
  rcases st with ⟨s, l, c, r⟩
  simp only [stepGB19, stepZip]
  have hc0 : evalZip l c r 0 = c := by simp [evalZip]
  rw [hc0]
  cases h : (if c then (gb19 s).2 else (gb19 s).1) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨bit, right, q⟩
    cases right with
    | true =>
      simp only [Option.map_some, ↓reduceIte]
      congr 1
      congr 1
      funext i
      exact evalZip_step_right l c r bit i
    | false =>
      simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
      congr 1
      congr 1
      funext i
      exact evalZip_step_left l c r bit i

private lemma runGB19_evalZip (st : Fin 19 × List Bool × Bool × List Bool) (t : ℕ) :
    runGB19 (st.1, evalZip st.2.1 st.2.2.1 st.2.2.2) t =
      (runZip st t).map (fun st' => (st'.1, evalZip st'.2.1 st'.2.2.1 st'.2.2.2)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (runGB19 (st.1, evalZip st.2.1 st.2.2.1 st.2.2.2) t).bind stepGB19 =
      ((runZip st t).bind stepZip).map (fun st' => (st'.1, evalZip st'.2.1 st'.2.2.1 st'.2.2.2))
    rw [ih]
    cases runZip st t with
    | none => rfl
    | some st' =>
      simp only [Option.map_some, Option.bind_some]
      exact stepGB19_evalZip st'

private lemma runZip_42 :
    runZip ((0 : Fin 19), [], false, []) 42 =
      some ((16 : Fin 19), [false], true, [true, true, false, true, true, true]) := rfl

private lemma evalZip_blank : evalZip [] false [] = fun _ : ℤ => false := by
  funext i
  unfold evalZip
  split_ifs <;> rfl

private lemma evalZip_pair22 :
    evalZip [false] true [true, true, false, true, true, true] =
      fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (2 : ℤ)) ∨ ((2 : ℤ) + 2 ≤ i ∧ i ≤ (2 : ℤ) + (2 : ℤ) + 2)) := by
  funext i
  unfold evalZip
  by_cases hneg : i < 0
  · have h1 : i ≠ 0 := by omega
    have h2 : ¬ (0 < i) := by omega
    have hfalse : ¬ ((0 ≤ i ∧ i ≤ (2 : ℤ)) ∨ ((2 : ℤ) + 2 ≤ i ∧ i ≤ (2 : ℤ) + (2 : ℤ) + 2)) := by
      omega
    simp only [h1, h2, ↓reduceIte, hfalse, decide_false]
    cases h : (-i - 1).toNat with
    | zero => rfl
    | succ n =>
      cases n <;> rfl
  · by_cases hbig : 7 ≤ i
    · have h1 : i ≠ 0 := by omega
      have h2 : 0 < i := by omega
      have hfalse : ¬ ((0 ≤ i ∧ i ≤ (2 : ℤ)) ∨ ((2 : ℤ) + 2 ≤ i ∧ i ≤ (2 : ℤ) + (2 : ℤ) + 2)) := by
        omega
      simp only [h1, h2, ↓reduceIte, hfalse, decide_false]
      have hge6 : 6 ≤ (i - 1).toNat := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge6
      rw [hk]
      rfl
    · have hrange : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma stepGB19_eq {s s' : Fin 19} {f f' : ℤ → Bool} {cur bit right : Bool}
    (hcur : f 0 = cur)
    (hmv : (if cur then (gb19 s).2 else (gb19 s).1) = some (bit, right, s'))
    (htape : ∀ i : ℤ,
      (if i + (if right then (1 : ℤ) else -1) = 0 then bit
       else f (i + (if right then (1 : ℤ) else -1))) = f' i) :
    stepGB19 (s, f) = some (s', f') := by
  simp only [stepGB19, hcur, hmv, Option.map_some]
  congr 1
  congr 1
  funext i
  exact htape i

private lemma run_halt_10 (q : ℕ) (hq : 2 ≤ q) :
    runGB19 ((16 : Fin 19), fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (1 : ℤ)) ∨
      ((1 : ℤ) + 2 ≤ i ∧ i ≤ (1 : ℤ) + (q : ℤ) + 2))) 10 =
      some ((2 : Fin 19), fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ ((q + 1 : ℕ) : ℤ)))) := by
  set Q : ℤ := (q : ℤ)
  have hQ : 2 ≤ Q := by omega
  let f0 : ℤ → Bool := fun i => decide ((0 ≤ i ∧ i ≤ (1 : ℤ)) ∨ ((1 : ℤ) + 2 ≤ i ∧ i ≤ (1 : ℤ) + Q + 2))
  let f1 : ℤ → Bool := fun i => decide (i = 2 ∨ (4 ≤ i ∧ i ≤ Q + 4))
  let f2 : ℤ → Bool := fun i => decide (i = -1 ∨ i = 1 ∨ (3 ≤ i ∧ i ≤ Q + 3))
  let f3 : ℤ → Bool := fun i => decide (i = -2 ∨ i = 0 ∨ (2 ≤ i ∧ i ≤ Q + 2))
  let f4 : ℤ → Bool := fun i => decide (i = -1 ∨ i = 1 ∨ (3 ≤ i ∧ i ≤ Q + 3))
  let f5 : ℤ → Bool := fun i => decide ((0 ≤ i ∧ i ≤ 2) ∨ (4 ≤ i ∧ i ≤ Q + 4))
  let f6 : ℤ → Bool := fun i => decide ((2 ≤ i ∧ i ≤ 3) ∨ (5 ≤ i ∧ i ≤ Q + 5))
  let f7 : ℤ → Bool := fun i => decide ((1 ≤ i ∧ i ≤ 2) ∨ (4 ≤ i ∧ i ≤ Q + 4))
  let f8 : ℤ → Bool := fun i => decide ((0 ≤ i ∧ i ≤ 1) ∨ (3 ≤ i ∧ i ≤ Q + 3))
  let f9 : ℤ → Bool := fun i => decide (i = 0 ∨ (2 ≤ i ∧ i ≤ Q + 2))
  let f10 : ℤ → Bool := fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ ((q + 1 : ℕ) : ℤ)))
  have s1 : stepGB19 ((16 : Fin 19), f0) = some ((10 : Fin 19), f1) :=
    stepGB19_eq (cur := true) (bit := false) (right := false)
      (by simp [f0]) rfl
      (fun i => by
        simp only [f0, f1, Bool.false_eq_true, ↓reduceIte]
        by_cases hi : i + -1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s2 : stepGB19 ((10 : Fin 19), f1) = some ((15 : Fin 19), f2) :=
    stepGB19_eq (cur := false) (bit := true) (right := true)
      (by simp only [f1, decide_eq_false_iff_not]; omega) rfl
      (fun i => by
        simp only [f1, f2, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s3 : stepGB19 ((15 : Fin 19), f2) = some ((17 : Fin 19), f3) :=
    stepGB19_eq (cur := false) (bit := false) (right := true)
      (by simp only [f2, decide_eq_false_iff_not]; omega) rfl
      (fun i => by
        simp only [f2, f3, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s4 : stepGB19 ((17 : Fin 19), f3) = some ((4 : Fin 19), f4) :=
    stepGB19_eq (cur := true) (bit := true) (right := false)
      (by simp [f3]) rfl
      (fun i => by
        simp only [f3, f4, Bool.false_eq_true, ↓reduceIte]
        by_cases hi : i + -1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide, false_or, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · left; omega
            · right; right; omega
          · rintro (h | h | ⟨h1, h2⟩)
            · left; omega
            · omega
            · right; omega)
  have s5 : stepGB19 ((4 : Fin 19), f4) = some ((18 : Fin 19), f5) :=
    stepGB19_eq (cur := false) (bit := true) (right := false)
      (by simp only [f4, decide_eq_false_iff_not]; omega) rfl
      (fun i => by
        simp only [f4, f5, Bool.false_eq_true, ↓reduceIte]
        by_cases hi : i + -1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s6 : stepGB19 ((18 : Fin 19), f5) = some ((16 : Fin 19), f6) :=
    stepGB19_eq (cur := true) (bit := false) (right := false)
      (by simp [f5]) rfl
      (fun i => by
        simp only [f5, f6, Bool.false_eq_true, ↓reduceIte]
        by_cases hi : i + -1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s7 : stepGB19 ((16 : Fin 19), f6) = some ((3 : Fin 19), f7) :=
    stepGB19_eq (cur := false) (bit := false) (right := true)
      (by simp only [f6, decide_eq_false_iff_not]; omega) rfl
      (fun i => by
        simp only [f6, f7, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s8 : stepGB19 ((3 : Fin 19), f7) = some ((14 : Fin 19), f8) :=
    stepGB19_eq (cur := false) (bit := false) (right := true)
      (by simp only [f7, decide_eq_false_iff_not]; omega) rfl
      (fun i => by
        simp only [f7, f8, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s9 : stepGB19 ((14 : Fin 19), f8) = some ((9 : Fin 19), f9) :=
    stepGB19_eq (cur := true) (bit := false) (right := true)
      (by simp [f8]) rfl
      (fun i => by
        simp only [f8, f9, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide]; constructor <;> (intro _; omega))
  have s10 : stepGB19 ((9 : Fin 19), f9) = some ((2 : Fin 19), f10) :=
    stepGB19_eq (cur := true) (bit := true) (right := true)
      (by simp [f9]) rfl
      (fun i => by
        simp only [f9, f10, ↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
        · simp only [hi, ↓reduceIte, decide_eq_decide, false_or, or_false]
          constructor
          · rintro ⟨h1, h2⟩
            right; omega
          · rintro (h | ⟨h1, h2⟩)
            · omega
            · omega)
  show ((((((((((some ((16 : Fin 19), f0)).bind stepGB19).bind stepGB19).bind stepGB19).bind
    stepGB19).bind stepGB19).bind stepGB19).bind stepGB19).bind stepGB19).bind stepGB19).bind
    stepGB19 = some ((2 : Fin 19), f10)
  simp only [Option.bind_some, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

end GoldbachTmNineteenBootstrapAux

theorem Conjectures.Goldbach.TmNineteenBlankBootstrapAndHaltBranch : (by
    classical
    exact
      let Config := fun k : ℕ => Fin k × (ℤ → Bool)
      let Move := fun k : ℕ => Bool × Bool × Fin k
      let Row := fun k : ℕ => Option (Move k) × Option (Move k)
      let Machine := fun k : ℕ => Fin k → Row k
      let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k)) (some c)
          (fun _ previous => previous.bind (step M)) t
      let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
      let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
        (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
          ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
      let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
        (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
      let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
        ∃ t : ℕ, 0 < t ∧ run M c t = some d
      let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
        ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
          (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
      let GB19 : Machine 19 := fun s : Fin 19 =>
        if s.1 = 0 then (some (true, false, (10 : Fin 19)), some (true, false, (0 : Fin 19)))
        else if s.1 = 1 then (some (false, true, (12 : Fin 19)), some (false, false, (1 : Fin 19)))
        else if s.1 = 2 then (none, some (true, true, (3 : Fin 19)))
        else if s.1 = 3 then (some (false, true, (14 : Fin 19)), some (false, false, (4 : Fin 19)))
        else if s.1 = 4 then (some (true, false, (18 : Fin 19)), some (true, false, (13 : Fin 19)))
        else if s.1 = 5 then (some (true, true, (12 : Fin 19)), some (false, false, (5 : Fin 19)))
        else if s.1 = 6 then (some (true, true, (6 : Fin 19)), some (false, true, (7 : Fin 19)))
        else if s.1 = 7 then (some (true, true, (8 : Fin 19)), some (true, true, (7 : Fin 19)))
        else if s.1 = 8 then (some (false, false, (0 : Fin 19)), some (false, false, (11 : Fin 19)))
        else if s.1 = 9 then (some (true, false, (16 : Fin 19)), some (true, true, (2 : Fin 19)))
        else if s.1 = 10 then (some (true, true, (15 : Fin 19)), some (true, true, (9 : Fin 19)))
        else if s.1 = 11 then (some (true, false, (5 : Fin 19)), some (true, false, (11 : Fin 19)))
        else if s.1 = 12 then (some (false, true, (6 : Fin 19)), some (true, false, (1 : Fin 19)))
        else if s.1 = 13 then (some (false, false, (1 : Fin 19)), some (false, false, (13 : Fin 19)))
        else if s.1 = 14 then (some (false, true, (4 : Fin 19)), some (false, true, (9 : Fin 19)))
        else if s.1 = 15 then (some (false, true, (17 : Fin 19)), some (true, true, (15 : Fin 19)))
        else if s.1 = 16 then (some (false, true, (3 : Fin 19)), some (false, false, (10 : Fin 19)))
        else if s.1 = 17 then (some (false, false, (9 : Fin 19)), some (true, false, (4 : Fin 19)))
        else if s.1 = 18 then (some (true, false, (8 : Fin 19)), some (false, false, (16 : Fin 19)))
        else (none, none)
      (16 : Fin 19) ≠ (2 : Fin 19) ∧
      run GB19 (blank (0 : Fin 19)) 42 = some (pair (16 : Fin 19) 2 2) ∧
      (∀ q : ℕ, 2 ≤ q → run GB19 (pair (16 : Fin 19) 1 q) 10 = some (output (2 : Fin 19) (q + 1))) ∧
      (∀ n : ℕ, step GB19 (output (2 : Fin 19) n) = none)) := by
  classical
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · change GoldbachTmNineteenBootstrapAux.runGB19 ((0 : Fin 19), fun _ : ℤ => false) 42 = _
    rw [← GoldbachTmNineteenBootstrapAux.evalZip_blank,
      GoldbachTmNineteenBootstrapAux.runGB19_evalZip ((0 : Fin 19), [], false, []) 42,
      GoldbachTmNineteenBootstrapAux.runZip_42]
    simp only [Option.map_some, GoldbachTmNineteenBootstrapAux.evalZip_pair22]
    rfl
  · intro q hq
    exact GoldbachTmNineteenBootstrapAux.run_halt_10 q hq
  · intro n
    have h0 : decide ((0 : ℤ) = -1 ∨ (1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ))) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rfl
