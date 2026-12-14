import Mathlib

open AddCircle Finset MeasureTheory

private theorem laplaceSquareCoefficient (N : ℕ) (w : ℕ → ℝ) :
    let I := Finset.Icc 1 N
    fourierCoeff (T := 1)
      (fun x => (∑ k ∈ I, (w k : ℂ) * fourier (k : ℤ) x)^2) (N : ℤ) =
      ((∑ k ∈ Finset.Icc 1 (N-1), w k * w (N-k) : ℝ) : ℂ) := by
  classical
  intro I
  let V (p : ℕ × ℕ) : UnitAddCircle → ℂ :=
    fun x => (w p.1 : ℂ) * (w p.2 : ℂ) * fourier ((p.1 : ℤ) + (p.2 : ℤ)) x
  have hsum :
      (fun x : UnitAddCircle => (∑ k ∈ I, (w k : ℂ) * fourier (k : ℤ) x)^2) =
        ∑ p ∈ I ×ˢ I, V p := by
    funext x
    rw [pow_two, Finset.sum_apply, Finset.sum_product, Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [show V (k,m) x = (w k : ℂ) * (w m : ℂ) * fourier ((k : ℤ)+(m : ℤ)) x by rfl,
      fourier_add]
    ring
  have hi : ∀ p ∈ I ×ˢ I, Integrable (V p) (@haarAddCircle 1 _) := by
    intro p hp
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (map_continuous (fourier (T := 1) _))
  rw [hsum, fourierCoeff.sum _ V hi, Finset.sum_apply, Finset.sum_product]
  push_cast
  let S (k m : ℕ) := if k+m=N then (w k : ℂ)*w m else 0
  have hS (k m : ℕ) : fourierCoeff (V (k,m)) (N : ℤ) = S k m := by
    unfold V S
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    have h : (N : ℤ) = (k : ℤ)+(m : ℤ) ↔ k+m=N := by omega
    simp [Pi.single_apply, h]
  simp_rw [hS]
  have hrow (k : ℕ) (hk : k ∈ I) :
      (∑ m ∈ I, S k m) = if k < N then (w k : ℂ)*(w (N-k) : ℂ) else 0 := by
    have hkBounds := Finset.mem_Icc.mp hk
    by_cases h : k < N
    · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (N-k) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩)]
      · simp [S, Nat.add_sub_of_le hkBounds.2]
      · intro m _ hm
        exact ite_eq_right (fun he => hm (by omega))
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro m hm
      have hm₁ := (Finset.mem_Icc.mp hm).1
      exact ite_eq_right (by omega)
  calc
    _ = ∑ k ∈ I, if k < N then (w k : ℂ)*(w (N-k) : ℂ) else 0 := sum_congr rfl hrow
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [I, Finset.mem_filter, Finset.mem_Icc]
      omega

theorem Conjectures.Goldbach.ExploreDyadic2kTruncatedLaplaceParsevalIdentity : (letI := Classical.propDecidable;
∀ (N : ℕ) (σ : ℝ), 2 ≤ N → 0 < σ →
  let G_N : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 N,
      (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)));
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
    (fun α : ℝ =>
      ((G_N α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) =
  ((Real.exp (-(N : ℝ) * σ) *
    (∑ n ∈ Finset.Icc 1 (N - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) : ℝ) : ℂ)) := by
  classical
  intro N σ _hN _hσ G
  let w (k : ℕ) := ArithmeticFunction.vonMangoldt k * Real.exp (-(k : ℝ) * σ)
  let P (x : UnitAddCircle) := ∑ k ∈ Finset.Icc 1 N, (w k : ℂ) * fourier (k : ℤ) x
  have hcoef := laplaceSquareCoefficient N w
  dsimp only at hcoef
  change fourierCoeff (T := 1) (fun x => (P x)^2) (N : ℤ) = _ at hcoef
  have hG (α : ℝ) : P (α : UnitAddCircle) = G α := by
    unfold P G w
    simp only [fourier_coe_apply, Complex.ofReal_one, Int.cast_natCast, div_one]
  have htransfer : fourierCoeff (T := 1) (fun x => (P x)^2) (N : ℤ) =
      (∫ α : ℝ in Set.Icc (0 : ℝ) 1, (G α)^2 *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with α
    rw [hG, fourier_coe_apply]
    push_cast
    simp only [div_one]
    rw [mul_comm]
    congr 2
    ring
  rw [← htransfer, hcoef]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le ..)
  have harg : -(k : ℝ)*σ + -((N-k : ℕ) : ℝ)*σ = -(N : ℝ)*σ := by
    rw [Nat.cast_sub hkN]
    ring
  unfold w
  rw [← harg, Real.exp_add]
  ring
