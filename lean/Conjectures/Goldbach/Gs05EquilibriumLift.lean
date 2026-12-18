import Mathlib

theorem Conjectures.Goldbach.Gs05EquilibriumLift : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; let A := fun u : ℕ → ℝ => fun i : ℕ => T (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)); ∀ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) → (∀ i < n, 0 ≤ D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n))) → ∃ v : ℕ → ℝ, (∀ i < n, v i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i < n, D (h i) (v i) (v ((i+30) % n)) (v ((i+n-30) % n)) = 0) ∧ ∀ i < n, u i ≤ v i) := by
  classical
  intro D n h hh T A u hu hd
  let I := Set.Icc (0 : ℝ) 1
  let val := fun (w : ℕ → I) (i : ℕ) => (w i).val
  have monoT (a x y z X Y Z : ℝ) (ha : 0 ≤ a) (hx : x ≤ X) (hX : X ≤ 1)
      (hy : y ≤ Y) (hz : z ≤ Z) : T a x y z ≤ T a X Y Z := by
    dsimp [T]
    linarith only [hy, hz, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ a + 3 - X - x by linarith)]
  have box (w : ℕ → I) (i : ℕ) (hi : i < n) : A (val w) i ∈ I := by
    let j := (i+30) % n
    let k := (i+n-30) % n
    constructor
    · exact le_trans (show 0 ≤ T (h i) 0 0 0 by simp [T])
        (monoT _ _ _ _ _ _ _ (hh i hi).1 (w i).2.1 (w i).2.2 (w j).2.1 (w k).2.1)
    · exact le_trans (monoT _ _ _ _ 1 1 1 (hh i hi).1 (w i).2.2 le_rfl (w j).2.2 (w k).2.2)
        (show T (h i) 1 1 1 ≤ 1 by dsimp [T]; linarith [(hh i hi).2])
  let F : (ℕ → I) →o (ℕ → I) :=
    { toFun := fun w i => if hi : i < n then ⟨_, box w i hi⟩ else w i
      monotone' := by
        intro w b hw i
        by_cases hi : i < n
        · simp only [dif_pos hi]
          exact monoT _ _ _ _ _ _ _ (hh i hi).1 (hw i) (b i).2.2
            (hw ((i+30) % n)) (hw ((i+n-30) % n))
        · simp only [dif_neg hi]
          exact hw i }
  have step (w : ℕ → I) (i : ℕ) (hi : i < n) : val (F w) i = A (val w) i := by
    simp [val, F, hi]
  let s : ℕ → I := fun i => if hi : i < n then ⟨_, hu i hi⟩ else ⊥
  have hs (i : ℕ) (hi : i < n) : val s i = u i := by simp [val, s, hi]
  have sub : s ≤ F s := by
    intro i
    by_cases hi : i < n
    · have hn := Nat.zero_lt_of_lt hi
      change val s i ≤ val (F s) i
      rw [step s i hi]
      dsimp only [A]
      rw [hs i hi, hs _ (Nat.mod_lt _ hn), hs _ (Nat.mod_lt _ hn)]
      have d := hd i hi
      dsimp only [D, T] at d ⊢
      linarith only [d]
    · exact (show s i = ⊥ by simp [s, hi]).le.trans bot_le
  refine ⟨val F.gfp, fun i _ => (F.gfp i).2, ?_, ?_⟩
  · intro i hi
    have e := step F.gfp i hi
    rw [F.map_gfp] at e
    dsimp only [D, A, T] at e ⊢
    linarith only [e]
  · intro i hi
    rw [← hs i hi]
    exact F.le_gfp sub i

