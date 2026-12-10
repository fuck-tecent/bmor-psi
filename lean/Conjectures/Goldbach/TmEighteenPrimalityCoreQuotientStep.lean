import Mathlib.Data.Nat.Prime.Defs

namespace GoldbachTmEighteenPrimalityQuotientAux

private def mPrim (s : Fin 18) :
    Option (Bool × Bool × Fin 18) × Option (Bool × Bool × Fin 18) :=
  if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
  else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
  else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
  else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
  else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
  else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
  else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
  else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
  else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
  else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
  else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
  else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
  else (none, none)

private def stepM (c : Fin 18 × (ℤ → Bool)) : Option (Fin 18 × (ℤ → Bool)) :=
  let row := mPrim c.1
  (if c.2 0 then row.2 else row.1).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

private def runM (c : Fin 18 × (ℤ → Bool)) (t : ℕ) : Option (Fin 18 × (ℤ → Bool)) :=
  Nat.rec (motive := fun _ => Option (Fin 18 × (ℤ → Bool))) (some c)
    (fun _ previous => previous.bind stepM) t

private lemma runM_add (c d : Fin 18 × (ℤ → Bool)) (t₁ t₂ : ℕ)
    (h₁ : runM c t₁ = some d) :
    runM c (t₁ + t₂) = runM d t₂ := by
  induction t₂ with
  | zero => simpa [runM] using h₁
  | succ t₂ ih =>
    change (runM c (t₁ + t₂)).bind stepM = (runM d t₂).bind stepM
    rw [ih]

private lemma stepM_eq {s s' : Fin 18} {f f' : ℤ → Bool} {cur bit right : Bool}
    (hcur : f 0 = cur)
    (hmv : (if cur then (mPrim s).2 else (mPrim s).1) = some (bit, right, s'))
    (htape : ∀ i : ℤ,
      (if i + (if right then (1 : ℤ) else -1) = 0 then bit
       else f (i + (if right then (1 : ℤ) else -1))) = f' i) :
    stepM (s, f) = some (s', f') := by
  simp only [stepM, hcur, hmv, Option.map_some]
  congr 1
  congr 1
  funext i
  exact htape i

private lemma scan_right_zero (s : Fin 18) (w : Bool) (hM : (mPrim s).1 = some (w, true, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f i = false) :
    runM (s, f) m = some (s, fun i => if -(m : ℤ) ≤ i ∧ i < 0 then w else f (i + (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    have hnot : ¬ (-((0 : ℕ) : ℤ) ≤ i ∧ i < 0) := by omega
    rw [if_neg hnot]
    simp
  | succ m ih =>
    have hih := ih (fun i hi0 him => hf i hi0 (by omega))
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := false) (bit := w) (right := true)
    · have hnot : ¬ (-(m : ℤ) ≤ 0 ∧ (0 : ℤ) < 0) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_add]
      exact hf (m : ℤ) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [↓reduceIte]
      by_cases h1 : i + 1 = 0
      · have h2 : -((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0 := by omega
        rw [if_pos h1, if_pos h2]
      · by_cases h2 : -(m : ℤ) ≤ i + 1 ∧ i + 1 < 0
        · have h3 : -((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0 := by omega
          rw [if_neg h1, if_pos h2, if_pos h3]
        · have h3 : ¬ (-((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]
          congr 1
          omega

private lemma scan_right_one_keep (s : Fin 18) (hM : (mPrim s).2 = some (true, true, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f i = true) :
    runM (s, f) m = some (s, fun i => f (i + (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    simp
  | succ m ih =>
    have hih := ih (fun i hi0 him => hf i hi0 (by omega))
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := true) (bit := true) (right := true)
    · simpa using hf (m : ℤ) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [↓reduceIte]
      by_cases h1 : i + 1 = 0
      · simp only [h1, ↓reduceIte]
        have : i + ((m + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        rw [this]
        exact (hf (m : ℤ) (by omega) (by omega)).symm
      · simp only [h1, ↓reduceIte]
        congr 1
        omega

private lemma scan_left_one (s : Fin 18) (w : Bool) (hM : (mPrim s).2 = some (w, false, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, -(m : ℤ) < i → i ≤ 0 → f i = true) :
    runM (s, f) m = some (s, fun i => if 0 < i ∧ i ≤ (m : ℤ) then w else f (i - (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    have hnot : ¬ (0 < i ∧ i ≤ ((0 : ℕ) : ℤ)) := by omega
    rw [if_neg hnot]
    simp
  | succ m ih =>
    have hih := ih (fun i him hi0 => hf i (by omega) hi0)
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := true) (bit := w) (right := false)
    · have hnot : ¬ ((0 : ℤ) < 0 ∧ (0 : ℤ) ≤ (m : ℤ)) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_sub]
      exact hf (-(m : ℤ)) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : i + -1 = 0
      · have h2 : 0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ) := by omega
        rw [if_pos h1, if_pos h2]
      · by_cases h2 : 0 < i + -1 ∧ i + -1 ≤ (m : ℤ)
        · have h3 : 0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ) := by omega
          rw [if_neg h1, if_pos h2, if_pos h3]
        · have h3 : ¬ (0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ)) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]
          congr 1
          omega

private def invTape (d k r j : ℕ) (i : ℤ) : Bool :=
  decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
    ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ) - (j : ℤ)))

private lemma iter_step (d k r j : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) (hj : j < d) :
    runM ((2 : Fin 18), invTape d k r j) (2 * d + 2 * k + 5) =
      some ((2 : Fin 18), invTape d k r (j + 1)) := by
  set D : ℤ := (d : ℤ)
  set K : ℤ := (k : ℤ)
  set R : ℤ := (r : ℤ)
  set J : ℤ := (j : ℤ)
  set a : ℕ := d - j - 1
  set A : ℤ := (a : ℤ)
  have hA : A = D - J - 1 := by omega
  let f1 : ℤ → Bool := fun i =>
    decide ((-J - 1 ≤ i ∧ i ≤ -2) ∨ (D - J - 1 ≤ i ∧ i ≤ D + K - 1) ∨
      (D + K + 1 ≤ i ∧ i ≤ D + K + R - J))
  let f2 : ℤ → Bool := fun i =>
    decide ((-D ≤ i ∧ i ≤ -D + J - 1) ∨ (-A ≤ i ∧ i ≤ K + J) ∨
      (K + J + 2 ≤ i ∧ i ≤ K + R + 1))
  let f3 : ℤ → Bool := fun i =>
    decide ((-D - 1 ≤ i ∧ i ≤ -D + J - 2) ∨ (-A - 1 ≤ i ∧ i ≤ -2) ∨
      (0 ≤ i ∧ i ≤ K + J - 1) ∨ (K + J + 1 ≤ i ∧ i ≤ K + R))
  let f4 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 1 ≤ i ∧ i ≤ -D - K - 2) ∨ (-D - K ≤ i ∧ i ≤ -K - J - 2) ∨
      (-K - J ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ R - J))
  let f5 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 2 ≤ i ∧ i ≤ -D - K - 3) ∨ (-D - K - 1 ≤ i ∧ i ≤ -K - J - 3) ∨
      (-K - J - 1 ≤ i ∧ i ≤ R - J - 1))
  let f6 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 1 ≤ i ∧ i ≤ -D - K - 2) ∨ (-D - K ≤ i ∧ i ≤ -K - J - 2) ∨
      (-K - J ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ R - J))
  let f7 : ℤ → Bool := fun i =>
    decide ((-D ≤ i ∧ i ≤ -D + J - 1) ∨ (-A ≤ i ∧ i ≤ -1) ∨
      (1 ≤ i ∧ i ≤ K + J + 1) ∨ (K + J + 3 ≤ i ∧ i ≤ K + R + 1))
  let f8 : ℤ → Bool := fun i =>
    decide ((-D + 1 ≤ i ∧ i ≤ -D + J) ∨ (-A + 1 ≤ i ∧ i ≤ K + J + 2) ∨
      (K + J + 4 ≤ i ∧ i ≤ K + R + 2))
  let f9 : ℤ → Bool := fun i =>
    decide ((-J ≤ i ∧ i ≤ -1) ∨ (D - J ≤ i ∧ i ≤ D + K + 1) ∨
      (D + K + 3 ≤ i ∧ i ≤ D + K + 1 + R - J))
  have p1 : stepM ((2 : Fin 18), invTape d k r j) = some ((3 : Fin 18), f1) := by
    apply stepM_eq (cur := false) (bit := false) (right := true)
    · simp only [invTape, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [invTape, f1, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
  have p2 : runM ((3 : Fin 18), f1) a = some ((3 : Fin 18), f2) := by
    rw [scan_right_zero (3 : Fin 18) true rfl f1 a (fun i hi0 hia => by
      simp only [f1, decide_eq_false_iff_not]; omega)]
    congr 1
    congr 1
    funext i
    simp only [f1, f2]
    by_cases hmid : -(a : ℤ) ≤ i ∧ i < 0
    · rw [if_pos hmid]; symm; simp only [decide_eq_true_eq]; right; left; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
  have p3 : stepM ((3 : Fin 18), f2) = some ((4 : Fin 18), f3) := by
    apply stepM_eq (cur := true) (bit := false) (right := true)
    · simp only [f2, decide_eq_true_eq]; right; left; omega
    · rfl
    · intro i
      simp only [f2, f3, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · by_cases hlt : i + 1 ≤ -1
            · right; left; omega
            · right; right; left; omega
          · right; right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; left; omega
          · right; right; omega
  have p4 : runM ((4 : Fin 18), f3) (k + j) = some ((4 : Fin 18), f4) := by
    rw [scan_right_one_keep (4 : Fin 18) rfl f3 (k + j) (fun i hi0 hikj => by
      simp only [f3, decide_eq_true_eq]; right; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f3, f4, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
  have p5 : stepM ((4 : Fin 18), f4) = some ((5 : Fin 18), f5) := by
    apply stepM_eq (cur := false) (bit := true) (right := true)
    · simp only [f4, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f4, f5, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · by_cases hlt : i + 1 ≤ -1
            · right; right; left; omega
            · right; right; right; omega
  have p6 : stepM ((5 : Fin 18), f5) = some ((6 : Fin 18), f6) := by
    apply stepM_eq (cur := true) (bit := false) (right := false)
    · simp only [f5, decide_eq_true_eq]; right; right; omega
    · rfl
    · intro i
      simp only [f5, f6, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · by_cases hle : i ≤ 0
            · right; right; left; omega
            · right; right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
          · right; right; omega
  have p7 : runM ((6 : Fin 18), f6) (k + j + 1) = some ((6 : Fin 18), f7) := by
    rw [scan_left_one (6 : Fin 18) true rfl f6 (k + j + 1) (fun i hi1 hi2 => by
      simp only [f6, decide_eq_true_eq]; right; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f6, f7]
    by_cases hmid : 0 < i ∧ i ≤ ((k + j + 1 : ℕ) : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_true_eq]; right; right; left; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
  have p8 : stepM ((6 : Fin 18), f7) = some ((7 : Fin 18), f8) := by
    apply stepM_eq (cur := false) (bit := true) (right := false)
    · simp only [f7, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f7, f8, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · by_cases hlt : i + -1 ≤ -1
            · right; left; omega
            · right; right; left; omega
          · right; right; right; omega
  have p9 : runM ((7 : Fin 18), f8) a = some ((7 : Fin 18), f9) := by
    rw [scan_left_one (7 : Fin 18) false rfl f8 a (fun i hi1 hi2 => by
      simp only [f8, decide_eq_true_eq]; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f8, f9]
    by_cases hmid : 0 < i ∧ i ≤ (a : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_false_iff_not]; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
  have p10 : stepM ((7 : Fin 18), f9) = some ((2 : Fin 18), invTape d k r (j + 1)) := by
    apply stepM_eq (cur := false) (bit := true) (right := true)
    · simp only [f9, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f9, invTape, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
  have r1 : runM ((2 : Fin 18), invTape d k r j) (1 + a) = some ((3 : Fin 18), f2) := by
    rw [runM_add _ _ 1 a p1, p2]
  have r2 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1) = some ((4 : Fin 18), f3) := by
    rw [runM_add _ _ (1 + a) 1 r1]; exact p3
  have r3 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j)) = some ((4 : Fin 18), f4) := by
    rw [runM_add _ _ (1 + a + 1) (k + j) r2, p4]
  have r4 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1) = some ((5 : Fin 18), f5) := by
    rw [runM_add _ _ _ 1 r3]; exact p5
  have r5 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1) = some ((6 : Fin 18), f6) := by
    rw [runM_add _ _ _ 1 r4]; exact p6
  have r6 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1)) =
      some ((6 : Fin 18), f7) := by
    rw [runM_add _ _ _ (k + j + 1) r5, p7]
  have r7 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1) =
      some ((7 : Fin 18), f8) := by
    rw [runM_add _ _ _ 1 r6]; exact p8
  have r8 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a) =
      some ((7 : Fin 18), f9) := by
    rw [runM_add _ _ _ a r7, p9]
  have r9 : runM ((2 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a + 1) =
      some ((2 : Fin 18), invTape d k r (j + 1)) := by
    rw [runM_add _ _ _ 1 r8]; exact p10
  have ht : 2 * d + 2 * k + 5 = 1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a + 1 := by omega
  rw [ht]
  exact r9

private lemma iter_loop (d k r m : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) (hm : m ≤ d) :
    runM ((2 : Fin 18), invTape d k r 0) (m * (2 * d + 2 * k + 5)) =
      some ((2 : Fin 18), invTape d k r m) := by
  induction m with
  | zero => simp [runM]
  | succ m ih =>
    have hih := ih (by omega)
    have ht : (m + 1) * (2 * d + 2 * k + 5) = m * (2 * d + 2 * k + 5) + (2 * d + 2 * k + 5) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [ht, runM_add _ _ _ _ hih]
    exact iter_step d k r m hd hr (by omega)

private lemma final_reset (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    runM ((2 : Fin 18), invTape d k r d) (d + 2) =
      some ((2 : Fin 18), fun i : ℤ =>
        decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
          ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
            i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
  set D : ℤ := (d : ℤ)
  set K : ℤ := (k : ℤ)
  set R : ℤ := (r : ℤ)
  let g1 : ℤ → Bool := fun i =>
    decide ((-D + 1 ≤ i ∧ i ≤ D + K + 1) ∨ (D + K + 3 ≤ i ∧ i ≤ D + K + 2 + R - D))
  let g2 : ℤ → Bool := fun i =>
    decide ((D + 1 ≤ i ∧ i ≤ 2 * D + K + 1) ∨ (2 * D + K + 3 ≤ i ∧ i ≤ 2 * D + K + 2 + R - D))
  have s1 : stepM ((2 : Fin 18), invTape d k r d) = some ((8 : Fin 18), g1) := by
    apply stepM_eq (cur := true) (bit := true) (right := false)
    · simp only [invTape, decide_eq_true_eq]; right; left; omega
    · rfl
    · intro i
      simp only [invTape, g1, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · by_cases hlt : i + -1 ≤ -1
            · left; omega
            · right; left; omega
          · right; right; omega
  have s2 : runM ((8 : Fin 18), g1) d = some ((8 : Fin 18), g2) := by
    rw [scan_left_one (8 : Fin 18) false rfl g1 d (fun i hi1 hi2 => by
      simp only [g1, decide_eq_true_eq]; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [g1, g2]
    by_cases hmid : 0 < i ∧ i ≤ (d : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_false_iff_not]; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; omega
  have s3 : stepM ((8 : Fin 18), g2) =
      some ((2 : Fin 18), fun i : ℤ =>
        decide ((D ≤ i ∧ i ≤ D + ((k + d : ℕ) : ℤ)) ∨
          (D + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
            i ≤ D + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
    apply stepM_eq (cur := false) (bit := false) (right := true)
    · simp only [g2, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [g2, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have r1 : runM ((2 : Fin 18), invTape d k r d) (1 + d) = some ((8 : Fin 18), g2) := by
    rw [runM_add _ _ 1 d s1, s2]
  have ht : d + 2 = 1 + d + 1 := by omega
  rw [ht, runM_add _ _ (1 + d) 1 r1]
  exact s3

private lemma quotient_step (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    runM
      ((2 : Fin 18), fun i : ℤ =>
        decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
          ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ))))
      (2 * d ^ 2 + 2 * d * k + 6 * d + 2) =
    some ((2 : Fin 18), fun i : ℤ =>
      decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
        ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
          i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
  have hinit : (fun i : ℤ =>
      decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
        ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ)))) = invTape d k r 0 := by
    funext i
    simp only [invTape, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; left; omega
      · right; right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · omega
      · left; omega
      · right; omega
  rw [hinit]
  have ht : 2 * d ^ 2 + 2 * d * k + 6 * d + 2 = d * (2 * d + 2 * k + 5) + (d + 2) := by
    have hsq : d ^ 2 = d * d := Nat.pow_two d
    rw [hsq]
    have h1 : d * (2 * d + 2 * k + 5) = 2 * (d * d) + 2 * (d * k) + 5 * d := by
      simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    have h2 : 2 * d * k = 2 * (d * k) := Nat.mul_assoc 2 d k
    omega
  rw [ht, runM_add _ _ _ (d + 2) (iter_loop d k r d hd hr (le_refl d))]
  exact final_reset d k r hd hr

end GoldbachTmEighteenPrimalityQuotientAux

theorem Conjectures.Goldbach.TmEighteenPrimalityCoreQuotientStep : (by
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
      let M_prim : Machine 18 := fun s : Fin 18 =>
        if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
        else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
        else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
        else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
        else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
        else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
        else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
        else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
        else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
        else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
        else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
        else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
        else (none, none)
      ∀ (d k r : ℕ),
        1 ≤ d → d ≤ r →
        run M_prim
          ((2 : Fin 18), fun i : ℤ =>
            decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
              ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ))))
          (2 * d ^ 2 + 2 * d * k + 6 * d + 2) =
        some ((2 : Fin 18), fun i : ℤ =>
          decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
            ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
              i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ))))) := by
  classical
  dsimp only
  exact GoldbachTmEighteenPrimalityQuotientAux.quotient_step
