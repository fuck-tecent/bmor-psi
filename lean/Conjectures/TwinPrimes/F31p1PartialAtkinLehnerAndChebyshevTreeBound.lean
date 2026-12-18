import Mathlib

theorem Conjectures.TwinPrimes.F31p1PartialAtkinLehnerAndChebyshevTreeBound : ((∀ (r s u₀ v₀ Z δ : Polynomial (ZMod 3)),
    u₀ * r + v₀ * s = 1 →
    let C : Polynomial (ZMod 3) := Z - v₀ * δ;
    let D : Polynomial (ZMod 3) := s * Z + u₀ * r * δ;
    (u₀ * r * C + v₀ * D = Z) ∧
    (D - s * C = δ) ∧
    (IsCoprime (C * (r * s)) D ↔ IsCoprime Z r ∧ IsCoprime δ (s * Z)) ∧
    (∀ A B : Polynomial (ZMod 3), A * D - B * C * (r * s) = 1 →
      (A * u₀ + B * v₀ * s) * δ * r + (A - B * r) * (s * Z) = 1)) ∧
  (∀ (U : ℕ → ℝ → ℝ),
    (∀ x : ℝ, U 0 x = 1) →
    (∀ x : ℝ, U 1 x = 2 * x) →
    (∀ (n : ℕ) (x : ℝ), U (n + 2) x = 2 * x * U (n + 1) x - U n x) →
    ∀ (n : ℕ) (x : ℝ), |x| ≤ 1 → |U n x| ≤ (n : ℝ) + 1)) := by
  refine ⟨?_, ?_⟩
  · intro r s u₀ v₀ Z δ h C D
    have hC : C = Z - v₀ * δ := rfl
    have hD : D = s * Z + u₀ * r * δ := rfl
    clear_value C D
    refine ⟨by rw [hC, hD]; linear_combination Z * h,
      by rw [hC, hD]; linear_combination δ * h, ?_, ?_⟩
    · have hrs : IsCoprime r s := ⟨u₀, v₀, h⟩
      have hsu : IsCoprime s u₀ := ⟨v₀, r, by linear_combination h⟩
      have eD1 : D = δ + C * s := by rw [hC, hD]; linear_combination δ * h
      have eC : C = Z + δ * (-v₀) := by rw [hC]; ring
      have eD2 : D = s * Z + r * (u₀ * δ) := by rw [hD]; ring
      have eD3 : D = u₀ * r * δ + s * Z := by rw [hD]; ring
      have hCD : IsCoprime C D ↔ IsCoprime δ Z := by
        rw [eD1, IsCoprime.add_mul_left_right_iff, isCoprime_comm, eC,
          IsCoprime.add_mul_left_right_iff]
      have hrD : IsCoprime r D ↔ IsCoprime r Z := by
        rw [eD2, IsCoprime.add_mul_left_right_iff, IsCoprime.mul_right_iff]
        exact ⟨fun h' => h'.2, fun h' => ⟨hrs, h'⟩⟩
      have hsD : IsCoprime s D ↔ IsCoprime s δ := by
        rw [eD3, IsCoprime.add_mul_left_right_iff, IsCoprime.mul_right_iff,
          IsCoprime.mul_right_iff]
        exact ⟨fun h' => h'.2, fun h' => ⟨⟨hsu, hrs.symm⟩, h'⟩⟩
      rw [IsCoprime.mul_left_iff, IsCoprime.mul_left_iff, hCD, hrD, hsD,
        IsCoprime.mul_right_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2.symm, h3.symm, h1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h1.symm, h2.symm⟩
    · intro A B hAB
      rw [hC, hD] at hAB
      linear_combination hAB
  · intro U h0 h1 hrec n x hx
    have hx1 := abs_le.mp hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx1.1, hx1.2]
    have inv : ∀ m : ℕ, (U (m + 1) x - x * U m x) ^ 2 + (1 - x ^ 2) * (U m x) ^ 2 = 1 := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, h0, h1]
        ring
      | succ k ih =>
        rw [show k + 1 + 1 = k + 2 by ring, hrec k x]
        linear_combination ih
    have hV : ∀ m : ℕ, |U (m + 1) x - x * U m x| ≤ 1 := by
      intro m
      have h' := inv m
      have hnn : 0 ≤ (1 - x ^ 2) * (U m x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hsq : (U (m + 1) x - x * U m x) ^ 2 ≤ 1 := by linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have key : ∀ m : ℕ, |U m x| ≤ (m : ℝ) + 1 := by
      intro m
      induction m with
      | zero =>
        rw [h0]
        norm_num
      | succ k ih =>
        have hxU : |x * U k x| ≤ (k : ℝ) + 1 := by
          rw [abs_mul]
          nlinarith [abs_nonneg x, abs_nonneg (U k x)]
        have hv := abs_le.mp (hV k)
        have hw := abs_le.mp hxU
        rw [abs_le]
        push_cast
        constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]
    exact key n
