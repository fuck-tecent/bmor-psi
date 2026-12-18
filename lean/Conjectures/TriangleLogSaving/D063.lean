import Mathlib

open MeasureTheory

private theorem d063_majorant (C₀ : ℝ) :
    Summable (fun j : ℕ =>
      C₀ * Real.rpow ((2 ^ j : ℕ) : ℝ) (-(1/2 : ℝ)) * (((j:ℝ)+1)^2)) := by
  let r := (2:ℝ) ^ (-(1/2:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 2 hr').add
    (((summable_pow_mul_geometric_of_norm_lt_one 1 hr').mul_left 2).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 hr'))
  refine (ht.mul_left C₀).congr (fun j => ?_)
  have hpow : Real.rpow ((2 ^ j : ℕ) : ℝ) (-(1/2 : ℝ)) = r ^ j := by
    rw [Real.rpow_eq_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm, Real.rpow_mul_natCast (by norm_num)]
  rw [Real.rpow_eq_pow] at hpow
  dsimp
  rw [hpow]
  ring

theorem Conjectures.TriangleLogSaving.D063 : (∀ (Cχ C0 : ℝ), 0 < Cχ → 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (J : ℕ) (M : Fin (J + 1) → ℕ)
      (v : ∀ j : Fin (J + 1), Fin (M j) → ℝ)
      (c : ∀ j : Fin (J + 1), Fin (M j) → ℂ)
      (χ : ℝ → ℝ) (χhat : ℝ → ℂ),
      3 ≤ X →
      (∀ t : ℝ, 0 ≤ χ t) → (∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2), 1 ≤ χ t) →
      (∀ y : ℝ, χhat y = ∫ t : ℝ, ((χ t : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * t : ℝ) : ℂ))) →
      (∀ y : ℝ, ‖χhat y‖ ≤ Cχ / ((1 + |y|) ^ 4)) →
      (∀ j : Fin (J + 1), ∀ p : Fin (M j), ((2 ^ j.1 : ℕ) : ℝ) ≤ v j p ∧ v j p < ((2 ^ (j.1 + 1) : ℕ) : ℝ)) →
      (∀ j : Fin (J + 1), (∑ p : Fin (M j), ‖c j p‖) ≤ C0 * Real.rpow ((2 ^ j.1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) * (((j.1 : ℝ) + 1) ^ 2)) →
      let Pj : Fin (J + 1) → ℝ → ℂ := fun j u =>
        ∑ p : Fin (M j), c j p * Complex.exp (Complex.I * ((v j p * Real.log u : ℝ) : ℂ))
      let G : Fin (J + 1) → ℝ := fun j =>
        ∫ t : ℝ, χ t * ‖Pj j (X * Real.exp t)‖ ^ 2
      (∫ t in Set.Icc (0 : ℝ) (Real.log 2), ‖∑ j : Fin (J + 1), Pj j (X * Real.exp t)‖ ^ 2)
        ≤ C * (1 + ∑ j : Fin (J + 1), G j)) := by
  intro Cχ C₀ _ h₀
  let m := fun j : ℕ =>
    C₀ * Real.rpow ((2 ^ j : ℕ) : ℝ) (-(1/2 : ℝ)) * (((j:ℝ)+1)^2)
  have hm : ∀ j, 0 ≤ m j := by
    intro j
    dsimp only [m]
    rw [Real.rpow_eq_pow]
    positivity
  have hs : Summable m := d063_majorant C₀
  let A := ∑' j, m j
  let C := A^2 * volume.real (Set.Icc (0:ℝ) (Real.log 2)) + 1
  have hc : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C,hc,?_⟩
  intro X J M v c χ χhat _ hχ _ _ _ _ hsum Pj G
  have hbound (u : ℝ) : ‖∑ j, Pj j u‖ ≤ A := by
    calc
      _ ≤ ∑ j, ‖Pj j u‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (J+1), m j.val := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine (norm_sum_le _ _).trans ?_
        simpa only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one] using (hsum j)
      _ = ∑ j ∈ Finset.range (J+1), m j := Fin.sum_univ_eq_sum_range m _
      _ ≤ A := hs.sum_le_tsum _ (fun j _ => hm j)
  have hg : 0 ≤ ∑ j, G j := by
    apply Finset.sum_nonneg
    intro j _
    exact integral_nonneg (fun t => mul_nonneg (hχ t) (sq_nonneg _))
  let f := fun t => ‖∑ j, Pj j (X * Real.exp t)‖^2
  have hu : ‖∫ t in Set.Icc (0:ℝ) (Real.log 2), f t‖ ≤
      A^2 * volume.real (Set.Icc (0:ℝ) (Real.log 2)) := by
    apply norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t from sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound _) 2
  rw [Real.norm_eq_abs] at hu
  refine (abs_le.mp hu).2.trans ?_
  have hle : A^2 * volume.real (Set.Icc (0:ℝ) (Real.log 2)) ≤ C :=
    le_add_of_nonneg_right zero_le_one
  exact hle.trans (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right hg))
