import Mathlib.Data.Nat.Prime.Defs

namespace GoldbachTmNineteenMergeShiftAux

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

private lemma runGB19_add (c d : Fin 19 × (ℤ → Bool)) (t₁ t₂ : ℕ)
    (h₁ : runGB19 c t₁ = some d) :
    runGB19 c (t₁ + t₂) = runGB19 d t₂ := by
  induction t₂ with
  | zero => simpa [runGB19] using h₁
  | succ t₂ ih =>
    change (runGB19 c (t₁ + t₂)).bind stepGB19 = (runGB19 d t₂).bind stepGB19
    rw [ih]

private lemma runGB19_one (c : Fin 19 × (ℤ → Bool)) :
    runGB19 c 1 = stepGB19 c := rfl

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

private lemma run_15_scan (f : ℤ → Bool) (k : ℕ)
    (hf : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) → f i = true) :
    runGB19 ((15 : Fin 19), f) k = some ((15 : Fin 19), fun i => f (i + (k : ℤ))) := by
  induction k with
  | zero =>
    change some ((15 : Fin 19), f) = _
    congr 1
    congr 1
    funext i
    simp
  | succ k ih =>
    have hih := ih (fun i hi0 hik => hf i hi0 (by omega))
    have hstep : stepGB19 ((15 : Fin 19), fun i => f (i + (k : ℤ))) =
        some ((15 : Fin 19), fun i => f (i + ((k + 1 : ℕ) : ℤ))) := by
      apply stepGB19_eq (cur := true) (bit := true) (right := true)
      · simpa using hf (k : ℤ) (by omega) (by omega)
      · rfl
      · intro i
        simp only [↓reduceIte]
        by_cases hi : i + 1 = 0
        · simp only [hi, ↓reduceIte]
          have harg : i + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
          rw [harg]
          exact (hf (k : ℤ) (by omega) (by omega)).symm
        · simp only [hi, ↓reduceIte]
          congr 1
          omega
    change (runGB19 ((15 : Fin 19), f) k).bind stepGB19 = _
    rw [hih, Option.bind_some, hstep]

private lemma run_16_three (f : ℤ → Bool) (h0 : f 0 = true) (hm1 : f (-1) = true) :
    runGB19 ((16 : Fin 19), f) 3 = some ((16 : Fin 19), fun i => f (i - 1)) := by
  let g1 : ℤ → Bool := fun i => if i + -1 = 0 then false else f (i + -1)
  let g2 : ℤ → Bool := fun i => if i + 1 = 0 then true else g1 (i + 1)
  have s1 : stepGB19 ((16 : Fin 19), f) = some ((10 : Fin 19), g1) :=
    stepGB19_eq (cur := true) (bit := false) (right := false) h0 rfl (fun _ => rfl)
  have hg1_0 : g1 0 = true := by
    simp only [g1, Int.zero_add, hm1]
    rfl
  have s2 : stepGB19 ((10 : Fin 19), g1) = some ((9 : Fin 19), g2) :=
    stepGB19_eq (cur := true) (bit := true) (right := true) hg1_0 rfl (fun _ => rfl)
  have hg2_0 : g2 0 = false := by
    simp only [g2, g1]
    have h1 : ¬ ((0 : ℤ) + 1 = 0) := by omega
    have h2 : (0 : ℤ) + 1 + -1 = 0 := by omega
    simp only [h1, h2, ↓reduceIte]
  have s3 : stepGB19 ((9 : Fin 19), g2) = some ((16 : Fin 19), fun i => f (i - 1)) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := false) hg2_0 rfl
    intro i
    simp only [Bool.false_eq_true, ↓reduceIte, g2, g1]
    by_cases h1 : i + -1 = 0
    · simp only [h1, ↓reduceIte]
      have : i - 1 = 0 := by omega
      rw [this, h0]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i + -1 + 1 = 0
      · simp only [h2, ↓reduceIte]
        have : i - 1 = -1 := by omega
        rw [this, hm1]
      · simp only [h2, ↓reduceIte]
        have h3 : ¬ (i + -1 + 1 + -1 = 0) := by omega
        simp only [h3, ↓reduceIte]
        congr 1
        omega
  change (((some ((16 : Fin 19), f)).bind stepGB19).bind stepGB19).bind stepGB19 = _
  simp only [Option.bind_some, s1, s2, s3]

private lemma run_16_shift (f : ℤ → Bool) (k : ℕ)
    (hf : ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ 0 → f i = true) :
    runGB19 ((16 : Fin 19), f) (3 * k) = some ((16 : Fin 19), fun i => f (i - (k : ℤ))) := by
  induction k with
  | zero =>
    change some ((16 : Fin 19), f) = _
    congr 1
    congr 1
    funext i
    simp
  | succ k ih =>
    have hih := ih (fun i hi1 hi2 => hf i (by omega) hi2)
    have ht : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [ht, runGB19_add _ _ (3 * k) 3 hih]
    have h0 : f (0 - (k : ℤ)) = true := by
      rw [Int.zero_sub]
      exact hf (-(k : ℤ)) (by omega) (by omega)
    have hm1 : f (-1 - (k : ℤ)) = true := hf (-1 - (k : ℤ)) (by omega) (by omega)
    rw [run_16_three (fun i => f (i - (k : ℤ))) h0 hm1]
    congr 1
    congr 1
    funext i
    congr 1
    omega

private lemma branch1 (u v w : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 2 ≤ w) :
    runGB19
      ((10 : Fin 19), fun i : ℤ =>
        decide ((-(u : ℤ) ≤ i ∧ i ≤ -1) ∨
          (1 ≤ i ∧ i ≤ (v : ℤ)) ∨
          ((v : ℤ) + 2 ≤ i ∧ i ≤ (v : ℤ) + 1 + (w : ℤ))))
      (3 * u + 4 * v + 2) =
    some ((16 : Fin 19), fun i : ℤ =>
      decide ((0 ≤ i ∧ i ≤ ((u + v - 1 : ℕ) : ℤ)) ∨
        (((u + v - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ ((u + v - 1 : ℕ) : ℤ) + (w : ℤ) + 2))) := by
  set U : ℤ := (u : ℤ)
  set V : ℤ := (v : ℤ)
  set W : ℤ := (w : ℤ)
  let f0 : ℤ → Bool := fun i => decide ((-U ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ V) ∨ (V + 2 ≤ i ∧ i ≤ V + 1 + W))
  let f1 : ℤ → Bool := fun i => decide ((-(U + 1) ≤ i ∧ i ≤ V - 1) ∨ (V + 1 ≤ i ∧ i ≤ V + W))
  let f2 : ℤ → Bool := fun i => decide ((-(U + V + 1) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ W))
  let f3 : ℤ → Bool := fun i => decide ((-(U + V + 2) ≤ i ∧ i ≤ -2) ∨ (0 ≤ i ∧ i ≤ W - 1))
  let f4 : ℤ → Bool := fun i => decide ((-(U + V + 1) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ W))
  let f5 : ℤ → Bool := fun i => decide (-(U + V) ≤ i ∧ i ≤ W + 1)
  let f6 : ℤ → Bool := fun i => decide ((-(U + V - 1) ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ W + 2))
  have s0 : stepGB19 ((10 : Fin 19), f0) = some ((15 : Fin 19), f1) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := true)
    · simp only [f0, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f0, f1, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · by_cases hlt : i + 1 ≤ -1
            · left; omega
            · right; left; omega
          · right; right; omega
  have hscan : runGB19 ((15 : Fin 19), f1) v = some ((15 : Fin 19), f2) := by
    rw [run_15_scan f1 v (fun i hi0 hiv => by simp only [f1, decide_eq_true_eq]; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f1, f2, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
  have s2 : stepGB19 ((15 : Fin 19), f2) = some ((17 : Fin 19), f3) := by
    apply stepGB19_eq (cur := false) (bit := false) (right := true)
    · simp only [f2, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f2, f3, ↓reduceIte]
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
  have s3 : stepGB19 ((17 : Fin 19), f3) = some ((4 : Fin 19), f4) := by
    apply stepGB19_eq (cur := true) (bit := true) (right := false)
    · simp only [f3, decide_eq_true_eq]; right; omega
    · rfl
    · intro i
      simp only [f3, f4, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have s4 : stepGB19 ((4 : Fin 19), f4) = some ((18 : Fin 19), f5) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := false)
    · simp only [f4, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f4, f5, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · intro ⟨h1, h2⟩
          by_cases hlt : i + -1 ≤ -1
          · left; omega
          · right; omega
  have s5 : stepGB19 ((18 : Fin 19), f5) = some ((16 : Fin 19), f6) := by
    apply stepGB19_eq (cur := true) (bit := false) (right := false)
    · simp only [f5, decide_eq_true_eq]; omega
    · rfl
    · intro i
      simp only [f5, f6, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : i ≤ 0
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  have hmid4 : runGB19 ((15 : Fin 19), f2) 4 = some ((16 : Fin 19), f6) := by
    change ((((some ((15 : Fin 19), f2)).bind stepGB19).bind stepGB19).bind stepGB19).bind stepGB19 = _
    simp only [Option.bind_some, s2, s3, s4, s5]
  have hshift : runGB19 ((16 : Fin 19), f6) (3 * (u + v - 1)) =
      some ((16 : Fin 19), fun i =>
        decide ((0 ≤ i ∧ i ≤ ((u + v - 1 : ℕ) : ℤ)) ∨
          (((u + v - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ ((u + v - 1 : ℕ) : ℤ) + W + 2))) := by
    rw [run_16_shift f6 (u + v - 1) (fun i hi1 hi2 => by simp only [f6, decide_eq_true_eq]; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f6, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
  have ht : 3 * u + 4 * v + 2 = 1 + v + 4 + 3 * (u + v - 1) := by omega
  change runGB19 ((10 : Fin 19), f0) (3 * u + 4 * v + 2) = _
  rw [ht]
  have r1 : runGB19 ((10 : Fin 19), f0) (1 + v) = some ((15 : Fin 19), f2) := by
    rw [runGB19_add _ _ 1 v s0, hscan]
  have r2 : runGB19 ((10 : Fin 19), f0) (1 + v + 4) = some ((16 : Fin 19), f6) := by
    rw [runGB19_add _ _ (1 + v) 4 r1, hmid4]
  rw [runGB19_add _ _ (1 + v + 4) (3 * (u + v - 1)) r2, hshift]

private lemma branch2 (p u v : ℕ) (hp : 2 ≤ p) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    runGB19
      ((10 : Fin 19), fun i : ℤ =>
        decide ((-((u + 1 + p : ℕ) : ℤ) ≤ i ∧ i ≤ -((u + 2 : ℕ) : ℤ)) ∨
          (-(u : ℤ) ≤ i ∧ i ≤ -1) ∨
          (1 ≤ i ∧ i ≤ (v : ℤ))))
      (3 * p + 3 * u + 4 * v + 7) =
    some ((16 : Fin 19), fun i : ℤ =>
      decide ((0 ≤ i ∧ i ≤ ((p - 1 : ℕ) : ℤ)) ∨
        (((p - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ ((p - 1 : ℕ) : ℤ) + ((u + v + 1 : ℕ) : ℤ) + 2))) := by
  set P : ℤ := (p : ℤ)
  set U : ℤ := (u : ℤ)
  set V : ℤ := (v : ℤ)
  let f0 : ℤ → Bool := fun i => decide ((-((u + 1 + p : ℕ) : ℤ) ≤ i ∧ i ≤ -((u + 2 : ℕ) : ℤ)) ∨ (-U ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ V))
  let f1 : ℤ → Bool := fun i => decide ((-(U + 2 + P) ≤ i ∧ i ≤ -(U + 3)) ∨ (-(U + 1) ≤ i ∧ i ≤ V - 1))
  let f2 : ℤ → Bool := fun i => decide ((-(U + V + 2 + P) ≤ i ∧ i ≤ -(U + V + 3)) ∨ (-(U + V + 1) ≤ i ∧ i ≤ -1))
  let f3 : ℤ → Bool := fun i => decide ((-(U + V + 3 + P) ≤ i ∧ i ≤ -(U + V + 4)) ∨ (-(U + V + 2) ≤ i ∧ i ≤ -2))
  let f4 : ℤ → Bool := fun i => decide ((-(U + V + 2 + P) ≤ i ∧ i ≤ -(U + V + 3)) ∨ (-(U + V + 1) ≤ i ∧ i ≤ -1))
  let f5 : ℤ → Bool := fun i => decide ((-(U + V + 1 + P) ≤ i ∧ i ≤ -(U + V + 2)) ∨ (-(U + V) ≤ i ∧ i ≤ 1))
  let f6 : ℤ → Bool := fun i => decide ((-(P + 1) ≤ i ∧ i ≤ -2) ∨ (0 ≤ i ∧ i ≤ U + V + 1))
  let f7 : ℤ → Bool := fun i => decide ((-P ≤ i ∧ i ≤ -1) ∨ (2 ≤ i ∧ i ≤ U + V + 2))
  let f8 : ℤ → Bool := fun i => decide ((-(P + 1) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ U + V + 1))
  let f9 : ℤ → Bool := fun i => decide ((-(P + 2) ≤ i ∧ i ≤ -2) ∨ (0 ≤ i ∧ i ≤ U + V))
  let f10 : ℤ → Bool := fun i => decide ((-(P + 1) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ U + V + 1))
  let f11 : ℤ → Bool := fun i => decide (-P ≤ i ∧ i ≤ U + V + 2)
  let f12 : ℤ → Bool := fun i => decide ((-(P - 1) ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ U + V + 3))
  have s0 : stepGB19 ((10 : Fin 19), f0) = some ((15 : Fin 19), f1) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := true)
    · simp only [f0, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f0, f1, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · by_cases hlt : i + 1 ≤ -1
            · right; left; omega
            · right; right; omega
  have hscan : runGB19 ((15 : Fin 19), f1) v = some ((15 : Fin 19), f2) := by
    rw [run_15_scan f1 v (fun i hi0 hiv => by simp only [f1, decide_eq_true_eq]; right; omega)]
    congr 1
    congr 1
    funext i
    simp only [f1, f2, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
  have s2 : stepGB19 ((15 : Fin 19), f2) = some ((17 : Fin 19), f3) := by
    apply stepGB19_eq (cur := false) (bit := false) (right := true)
    · simp only [f2, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f2, f3, ↓reduceIte]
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
  have s3 : stepGB19 ((17 : Fin 19), f3) = some ((9 : Fin 19), f4) := by
    apply stepGB19_eq (cur := false) (bit := false) (right := false)
    · simp only [f3, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f3, f4, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have s4 : stepGB19 ((9 : Fin 19), f4) = some ((16 : Fin 19), f5) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := false)
    · simp only [f4, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f4, f5, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have hmid3 : runGB19 ((15 : Fin 19), f2) 3 = some ((16 : Fin 19), f5) := by
    change (((some ((15 : Fin 19), f2)).bind stepGB19).bind stepGB19).bind stepGB19 = _
    simp only [Option.bind_some, s2, s3, s4]
  have hshift1 : runGB19 ((16 : Fin 19), f5) (3 * (u + v)) = some ((16 : Fin 19), f6) := by
    rw [run_16_shift f5 (u + v) (fun i hi1 hi2 => by simp only [f5, decide_eq_true_eq]; right; omega)]
    congr 1
    congr 1
    funext i
    simp only [f5, f6, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
  have s6 : stepGB19 ((16 : Fin 19), f6) = some ((10 : Fin 19), f7) := by
    apply stepGB19_eq (cur := true) (bit := false) (right := false)
    · simp only [f6, decide_eq_true_eq]; right; omega
    · rfl
    · intro i
      simp only [f6, f7, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have s7 : stepGB19 ((10 : Fin 19), f7) = some ((15 : Fin 19), f8) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := true)
    · simp only [f7, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f7, f8, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have s8 : stepGB19 ((15 : Fin 19), f8) = some ((17 : Fin 19), f9) := by
    apply stepGB19_eq (cur := false) (bit := false) (right := true)
    · simp only [f8, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f8, f9, ↓reduceIte]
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
  have s9 : stepGB19 ((17 : Fin 19), f9) = some ((4 : Fin 19), f10) := by
    apply stepGB19_eq (cur := true) (bit := true) (right := false)
    · simp only [f9, decide_eq_true_eq]; right; omega
    · rfl
    · intro i
      simp only [f9, f10, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have s10 : stepGB19 ((4 : Fin 19), f10) = some ((18 : Fin 19), f11) := by
    apply stepGB19_eq (cur := false) (bit := true) (right := false)
    · simp only [f10, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f10, f11, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · intro ⟨h1, h2⟩
          by_cases hlt : i + -1 ≤ -1
          · left; omega
          · right; omega
  have s11 : stepGB19 ((18 : Fin 19), f11) = some ((16 : Fin 19), f12) := by
    apply stepGB19_eq (cur := true) (bit := false) (right := false)
    · simp only [f11, decide_eq_true_eq]; omega
    · rfl
    · intro i
      simp only [f11, f12, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : i ≤ 0
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  have hmid6 : runGB19 ((16 : Fin 19), f6) 6 = some ((16 : Fin 19), f12) := by
    change ((((((some ((16 : Fin 19), f6)).bind stepGB19).bind stepGB19).bind stepGB19).bind
      stepGB19).bind stepGB19).bind stepGB19 = _
    simp only [Option.bind_some, s6, s7, s8, s9, s10, s11]
  have hshift2 : runGB19 ((16 : Fin 19), f12) (3 * (p - 1)) =
      some ((16 : Fin 19), fun i =>
        decide ((0 ≤ i ∧ i ≤ ((p - 1 : ℕ) : ℤ)) ∨
          (((p - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ ((p - 1 : ℕ) : ℤ) + ((u + v + 1 : ℕ) : ℤ) + 2))) := by
    rw [run_16_shift f12 (p - 1) (fun i hi1 hi2 => by simp only [f12, decide_eq_true_eq]; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f12, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; omega
  have ht : 3 * p + 3 * u + 4 * v + 7 = 1 + v + 3 + 3 * (u + v) + 6 + 3 * (p - 1) := by omega
  change runGB19 ((10 : Fin 19), f0) (3 * p + 3 * u + 4 * v + 7) = _
  rw [ht]
  have r1 : runGB19 ((10 : Fin 19), f0) (1 + v) = some ((15 : Fin 19), f2) := by
    rw [runGB19_add _ _ 1 v s0, hscan]
  have r2 : runGB19 ((10 : Fin 19), f0) (1 + v + 3) = some ((16 : Fin 19), f5) := by
    rw [runGB19_add _ _ (1 + v) 3 r1, hmid3]
  have r3 : runGB19 ((10 : Fin 19), f0) (1 + v + 3 + 3 * (u + v)) = some ((16 : Fin 19), f6) := by
    rw [runGB19_add _ _ (1 + v + 3) (3 * (u + v)) r2, hshift1]
  have r4 : runGB19 ((10 : Fin 19), f0) (1 + v + 3 + 3 * (u + v) + 6) = some ((16 : Fin 19), f12) := by
    rw [runGB19_add _ _ (1 + v + 3 + 3 * (u + v)) 6 r3, hmid6]
  rw [runGB19_add _ _ (1 + v + 3 + 3 * (u + v) + 6) (3 * (p - 1)) r4, hshift2]

end GoldbachTmNineteenMergeShiftAux

theorem Conjectures.Goldbach.TmNineteenMergeAndShiftTailMacros : (by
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
      (∀ (u v w : ℕ),
        1 ≤ u → 1 ≤ v → 2 ≤ w →
        run GB19
          ((10 : Fin 19), fun i : ℤ =>
            decide ((-(u : ℤ) ≤ i ∧ i ≤ -1) ∨
              (1 ≤ i ∧ i ≤ (v : ℤ)) ∨
              ((v : ℤ) + 2 ≤ i ∧ i ≤ (v : ℤ) + 1 + (w : ℤ))))
          (3 * u + 4 * v + 2) =
        some (pair (16 : Fin 19) (u + v - 1) w)) ∧
      (∀ (p u v : ℕ),
        2 ≤ p → 1 ≤ u → 1 ≤ v →
        run GB19
          ((10 : Fin 19), fun i : ℤ =>
            decide ((-((u + 1 + p : ℕ) : ℤ) ≤ i ∧ i ≤ -((u + 2 : ℕ) : ℤ)) ∨
              (-(u : ℤ) ≤ i ∧ i ≤ -1) ∨
              (1 ≤ i ∧ i ≤ (v : ℤ))))
          (3 * p + 3 * u + 4 * v + 7) =
        some (pair (16 : Fin 19) (p - 1) (u + v + 1)))) := by
  classical
  dsimp only
  exact ⟨GoldbachTmNineteenMergeShiftAux.branch1, GoldbachTmNineteenMergeShiftAux.branch2⟩
