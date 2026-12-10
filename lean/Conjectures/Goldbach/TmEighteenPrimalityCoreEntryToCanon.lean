import Mathlib

theorem Conjectures.Goldbach.TmEighteenPrimalityCoreEntryToCanon :
by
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
      ∀ m : ℕ, 2 ≤ m →
        run M_prim ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) (m + 2) =
          some ((2 : Fin 18), fun i : ℤ => decide (i = (m : ℤ) - 1)) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M_prim m hm
  have hadd : ∀ (c : Config 18) (s t : ℕ),
      run M_prim c (s + t) = (run M_prim c s).bind (fun d => run M_prim d t) := by
    intro c s t
    induction t with
    | zero =>
      show run M_prim c s = (run M_prim c s).bind (fun d => run M_prim d 0)
      cases run M_prim c s <;> rfl
    | succ t ih =>
      show (run M_prim c (s + t)).bind (step M_prim) =
        (run M_prim c s).bind (fun d => (run M_prim d t).bind (step M_prim))
      rw [ih]
      exact Option.bind_assoc _ _ _
  have hstepL : ∀ (T : ℤ → Bool) (q q' : Fin 18) (b : Bool),
      (if T 0 then (M_prim q).2 else (M_prim q).1) = some (b, false, q') →
      step M_prim (q, T) = some (q', fun i : ℤ => if i + (-1) = 0 then b else T (i + (-1))) := by
    intro T q q' b h
    have hexp : step M_prim (q, T) = ((if T 0 then (M_prim q).2 else (M_prim q).1)).map
        (fun (bit, right, q'') =>
          let displacement : ℤ := if right then 1 else -1
          (q'', fun i : ℤ => let j : ℤ := i + displacement; if j = 0 then bit else T j)) := rfl
    rw [hexp, h]
    first | rfl | simp
  have hstepR : ∀ (T : ℤ → Bool) (q q' : Fin 18) (b : Bool),
      (if T 0 then (M_prim q).2 else (M_prim q).1) = some (b, true, q') →
      step M_prim (q, T) = some (q', fun i : ℤ => if i + 1 = 0 then b else T (i + 1)) := by
    intro T q q' b h
    have hexp : step M_prim (q, T) = ((if T 0 then (M_prim q).2 else (M_prim q).1)).map
        (fun (bit, right, q'') =>
          let displacement : ℤ := if right then 1 else -1
          (q'', fun i : ℤ => let j : ℤ := i + displacement; if j = 0 then bit else T j)) := rfl
    rw [hexp, h]
    first | rfl | simp
  have hM1 : M_prim (1 : Fin 18) =
      (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18))) := by decide
  have hM8 : M_prim (8 : Fin 18) =
      (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18))) := by decide
  have hM10 : M_prim (10 : Fin 18) =
      (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18))) := by decide
  have hM11 : M_prim (11 : Fin 18) =
      (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18))) := by decide
  let T0 : ℤ → Bool := fun i => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)
  let T1 : ℤ → Bool := fun i => decide ((2 : ℤ) - (m : ℤ) ≤ i ∧ i ≤ 0)
  let T2 : ℤ → Bool := fun i => decide (((3 : ℤ) - (m : ℤ) ≤ i ∧ i ≤ 0) ∨ i = 1)
  let C : ℕ → ℤ → Bool := fun j i =>
    decide (((3 : ℤ) - (m : ℤ) + (j : ℤ) ≤ i ∧ i ≤ 0) ∨ i = 1 + (j : ℤ))
  let Tout : ℤ → Bool := fun i => decide (i = (m : ℤ) - 1)
  let T4 : ℤ → Bool := fun i => decide (i = (m : ℤ))
  have hC0 : T2 = C 0 := by
    funext i
    dsimp only [T2, C]
    rw [decide_eq_decide]
    omega
  have hbit0 : T0 0 = true := by
    show decide (-(m : ℤ) + 1 ≤ 0 ∧ 0 ≤ 0) = true
    rw [decide_eq_true_eq]
    omega
  have hbit1 : T1 0 = true := by
    show decide ((2 : ℤ) - (m : ℤ) ≤ 0 ∧ 0 ≤ 0) = true
    rw [decide_eq_true_eq]
    omega
  have hbitOut : Tout 0 = false := by
    show decide ((0 : ℤ) = (m : ℤ) - 1) = false
    rw [decide_eq_false_iff_not]
    omega
  have hbit4 : T4 0 = false := by
    show decide ((0 : ℤ) = (m : ℤ)) = false
    rw [decide_eq_false_iff_not]
    omega
  have h1 : run M_prim ((1 : Fin 18), T0) 1 = some ((11 : Fin 18), T1) := by
    have hrow : (if T0 0 then (M_prim (1 : Fin 18)).2 else (M_prim (1 : Fin 18)).1) =
        some (false, false, (11 : Fin 18)) := by
      rw [hM1, hbit0]
      first | rfl | simp
    have htape : (fun i : ℤ => if i + (-1) = 0 then false else T0 (i + (-1))) = T1 := by
      funext i
      dsimp only [T0, T1]
      by_cases h : i + (-1) = 0
      · rw [if_pos h]
        have hP : ¬ ((2 : ℤ) - (m : ℤ) ≤ i ∧ i ≤ 0) := by omega
        exact (decide_eq_false_iff_not.mpr hP).symm
      · rw [if_neg h, decide_eq_decide]
        omega
    show step M_prim ((1 : Fin 18), T0) = some ((11 : Fin 18), T1)
    rw [hstepL T0 (1 : Fin 18) (11 : Fin 18) false hrow, htape]
  have h2 : run M_prim ((11 : Fin 18), T1) 1 = some ((10 : Fin 18), T2) := by
    have hrow : (if T1 0 then (M_prim (11 : Fin 18)).2 else (M_prim (11 : Fin 18)).1) =
        some (true, false, (10 : Fin 18)) := by
      rw [hM11, hbit1]
      first | rfl | simp
    have htape : (fun i : ℤ => if i + (-1) = 0 then true else T1 (i + (-1))) = T2 := by
      funext i
      dsimp only [T1, T2]
      by_cases h : i + (-1) = 0
      · rw [if_pos h]
        have hP : ((3 : ℤ) - (m : ℤ) ≤ i ∧ i ≤ 0) ∨ i = 1 := by omega
        have ht : decide (((3 : ℤ) - (m : ℤ) ≤ i ∧ i ≤ 0) ∨ i = 1) = true := by
          rw [decide_eq_true_eq]
          exact hP
        rw [ht]
      · rw [if_neg h, decide_eq_decide]
        omega
    show step M_prim ((11 : Fin 18), T1) = some ((10 : Fin 18), T2)
    rw [hstepL T1 (11 : Fin 18) (10 : Fin 18) true hrow, htape]
  have hloop : ∀ k : ℕ, k ≤ m - 2 →
      run M_prim ((10 : Fin 18), T2) k = some ((10 : Fin 18), C k) := by
    intro k
    induction k with
    | zero =>
      intro _
      show some ((10 : Fin 18), T2) = some ((10 : Fin 18), C 0)
      rw [hC0]
    | succ k ih =>
      intro hk
      have hk' : k ≤ m - 2 := by omega
      have hs : run M_prim ((10 : Fin 18), T2) (k + 1) =
          (run M_prim ((10 : Fin 18), T2) k).bind (step M_prim) := rfl
      rw [hs, ih hk']
      show step M_prim ((10 : Fin 18), C k) = some ((10 : Fin 18), C (k + 1))
      have hbit : C k 0 = true := by
        show decide (((3 : ℤ) - (m : ℤ) + (k : ℤ) ≤ 0 ∧ 0 ≤ 0) ∨ (0 : ℤ) = 1 + (k : ℤ)) = true
        rw [decide_eq_true_eq]
        omega
      have hrow : (if C k 0 then (M_prim (10 : Fin 18)).2 else (M_prim (10 : Fin 18)).1) =
          some (false, false, (10 : Fin 18)) := by
        rw [hM10, hbit]
        first | rfl | simp
      have htape : (fun i : ℤ => if i + (-1) = 0 then false else C k (i + (-1))) = C (k + 1) := by
        funext i
        dsimp only [C]
        by_cases h : i + (-1) = 0
        · rw [if_pos h]
          have hP : ¬ (((3 : ℤ) - (m : ℤ) + ((k + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
              i = 1 + ((k + 1 : ℕ) : ℤ)) := by
            push_cast
            omega
          exact (decide_eq_false_iff_not.mpr hP).symm
        · rw [if_neg h, decide_eq_decide]
          push_cast
          omega
      rw [hstepL (C k) (10 : Fin 18) (10 : Fin 18) false hrow, htape]
  have hCfin : C (m - 2) = Tout := by
    funext i
    dsimp only [C, Tout]
    rw [decide_eq_decide]
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm2]
    omega
  have h3 : run M_prim ((10 : Fin 18), T2) (m - 2) = some ((10 : Fin 18), Tout) := by
    have hl := hloop (m - 2) (by omega)
    rw [hCfin] at hl
    exact hl
  have h4 : run M_prim ((10 : Fin 18), Tout) 1 = some ((8 : Fin 18), T4) := by
    have hrow : (if Tout 0 then (M_prim (10 : Fin 18)).2 else (M_prim (10 : Fin 18)).1) =
        some (false, false, (8 : Fin 18)) := by
      rw [hM10, hbitOut]
      first | rfl | simp
    have htape : (fun i : ℤ => if i + (-1) = 0 then false else Tout (i + (-1))) = T4 := by
      funext i
      dsimp only [Tout, T4]
      by_cases h : i + (-1) = 0
      · rw [if_pos h]
        have hP : ¬ (i = (m : ℤ)) := by omega
        exact (decide_eq_false_iff_not.mpr hP).symm
      · rw [if_neg h, decide_eq_decide]
        omega
    show step M_prim ((10 : Fin 18), Tout) = some ((8 : Fin 18), T4)
    rw [hstepL Tout (10 : Fin 18) (8 : Fin 18) false hrow, htape]
  have h5 : run M_prim ((8 : Fin 18), T4) 1 = some ((2 : Fin 18), Tout) := by
    have hrow : (if T4 0 then (M_prim (8 : Fin 18)).2 else (M_prim (8 : Fin 18)).1) =
        some (false, true, (2 : Fin 18)) := by
      rw [hM8, hbit4]
      first | rfl | simp
    have htape : (fun i : ℤ => if i + 1 = 0 then false else T4 (i + 1)) = Tout := by
      funext i
      dsimp only [T4, Tout]
      by_cases h : i + 1 = 0
      · rw [if_pos h]
        have hP : ¬ (i = (m : ℤ) - 1) := by omega
        exact (decide_eq_false_iff_not.mpr hP).symm
      · rw [if_neg h, decide_eq_decide]
        omega
    show step M_prim ((8 : Fin 18), T4) = some ((2 : Fin 18), Tout)
    rw [hstepR T4 (8 : Fin 18) (2 : Fin 18) false hrow, htape]
  have hmain : run M_prim ((1 : Fin 18), T0) (m + 2) = some ((2 : Fin 18), Tout) := by
    calc run M_prim ((1 : Fin 18), T0) (m + 2)
        = run M_prim ((1 : Fin 18), T0) (1 + (1 + ((m - 2) + (1 + 1)))) := by
            rw [show m + 2 = 1 + (1 + ((m - 2) + (1 + 1))) by omega]
      _ = (run M_prim ((1 : Fin 18), T0) 1).bind
            (fun d => run M_prim d (1 + ((m - 2) + (1 + 1)))) :=
            hadd ((1 : Fin 18), T0) 1 (1 + ((m - 2) + (1 + 1)))
      _ = run M_prim ((11 : Fin 18), T1) (1 + ((m - 2) + (1 + 1))) := by
            rw [h1]
            exact Option.bind_some _ _
      _ = (run M_prim ((11 : Fin 18), T1) 1).bind
            (fun d => run M_prim d ((m - 2) + (1 + 1))) :=
            hadd ((11 : Fin 18), T1) 1 ((m - 2) + (1 + 1))
      _ = run M_prim ((10 : Fin 18), T2) ((m - 2) + (1 + 1)) := by
            rw [h2]
            exact Option.bind_some _ _
      _ = (run M_prim ((10 : Fin 18), T2) (m - 2)).bind (fun d => run M_prim d (1 + 1)) :=
            hadd ((10 : Fin 18), T2) (m - 2) (1 + 1)
      _ = run M_prim ((10 : Fin 18), Tout) (1 + 1) := by
            rw [h3]
            exact Option.bind_some _ _
      _ = (run M_prim ((10 : Fin 18), Tout) 1).bind (fun d => run M_prim d 1) :=
            hadd ((10 : Fin 18), Tout) 1 1
      _ = run M_prim ((8 : Fin 18), T4) 1 := by
            rw [h4]
            exact Option.bind_some _ _
      _ = some ((2 : Fin 18), Tout) := h5
  exact hmain
