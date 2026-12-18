import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma conv3_eq_mul_mul_zeta (F : ArithmeticFunction ℤ) (m : ℕ) :
    (Nat.divisorsAntidiagonal m).sum (fun p =>
      (Nat.divisorsAntidiagonal p.1).sum (fun q => F q.1 * F q.2)) =
    ((F * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hm : p.1 * p.2 = m ∧ m ≠ 0 := Nat.mem_divisorsAntidiagonal.mp hp
  have hp2 : p.2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact hm.2 hm.1.symm
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hp2, Nat.cast_one,
    mul_one, ArithmeticFunction.mul_apply]

private lemma exists_prefix_sum_in_Ioo :
    ∀ (L : List ℚ) (A B : ℚ),
      0 ≤ A → A < B →
      (∀ x ∈ L, 0 < x ∧ x < B - A) →
      B ≤ L.sum →
      ∃ k : ℕ, k ≤ L.length ∧ A < (L.take k).sum ∧ (L.take k).sum < B
  | [], A, B, hA, hAB, _, hsum => by
      simp at hsum
      linarith
  | x :: xs, A, B, hA, hAB, hmem, hsum => by
      have hx : 0 < x ∧ x < B - A := hmem x (by simp)
      by_cases hAx : A < x
      · refine ⟨1, by simp, ?_, ?_⟩
        · simpa using hAx
        · simp
          linarith
      · have hAx' : x ≤ A := not_lt.mp hAx
        have hxs_mem : ∀ y ∈ xs, 0 < y ∧ y < (B - x) - (A - x) := by
          intro y hy
          have h := hmem y (by simp [hy])
          exact ⟨h.1, by linarith⟩
        have hxs_sum : B - x ≤ xs.sum := by
          simp at hsum
          linarith
        obtain ⟨k, hklen, hkA, hkB⟩ :=
          exists_prefix_sum_in_Ioo xs (A - x) (B - x) (by linarith) (by linarith) hxs_mem hxs_sum
        refine ⟨k + 1, by simp [hklen], ?_, ?_⟩
        · simp
          linarith
        · simp
          linarith

theorem Conjectures.TwinPrimes.F31p1ChenTwoTermMoebiusAndSubsetGap :
  (∀ (y n : ℕ), 1 ≤ n →
    let muLe : ℕ → ℤ := fun d => if d ≤ y then (ArithmeticFunction.moebius d : ℤ) else 0
    let muGt : ℕ → ℤ := fun d => if y < d then (ArithmeticFunction.moebius d : ℤ) else 0
    let conv3 : (ℕ → ℤ) → ℕ → ℤ := fun f m =>
      (Nat.divisorsAntidiagonal m).sum (fun p =>
        (Nat.divisorsAntidiagonal p.1).sum (fun q => f q.1 * f q.2))
    (ArithmeticFunction.moebius n : ℤ) = 2 * muLe n - conv3 muLe n + conv3 muGt n ∧
    (y < n → (ArithmeticFunction.moebius n : ℤ) = -conv3 muLe n + conv3 muGt n)) ∧
  (∀ (L : List ℚ) (A B : ℚ),
    0 < A → A < B →
    (∀ x ∈ L, 0 < x ∧ x < B - A) →
    B ≤ L.sum →
    ∃ k : ℕ, k ≤ L.length ∧ A < (L.take k).sum ∧ (L.take k).sum < B) := by
  refine ⟨?_, ?_⟩
  · intro y n _ muLe muGt conv3
    let FLe : ArithmeticFunction ℤ :=
      { toFun := muLe
        map_zero' := by simp [muLe] }
    let FGt : ArithmeticFunction ℤ :=
      { toFun := muGt
        map_zero' := by simp [muGt] }
    let Z : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
    have hsplit : FLe + FGt = ArithmeticFunction.moebius := by
      ext d
      change muLe d + muGt d = ArithmeticFunction.moebius d
      dsimp only [muLe, muGt]
      by_cases hdy : d ≤ y
      · have hnot : ¬ y < d := not_lt.mpr hdy
        simp [hdy, hnot]
      · have hgt : y < d := lt_of_not_ge hdy
        simp [hdy, hgt]
    have hFGt : FGt = ArithmeticFunction.moebius - FLe := by
      rw [← hsplit]
      ring
    have hZ : ArithmeticFunction.moebius * Z = 1 :=
      ArithmeticFunction.moebius_mul_coe_zeta
    have halg :
        (FGt * FGt) * Z =
        ArithmeticFunction.moebius - (FLe + FLe) + (FLe * FLe) * Z := by
      rw [hFGt]
      calc
        ((ArithmeticFunction.moebius - FLe) * (ArithmeticFunction.moebius - FLe)) * Z
            = ArithmeticFunction.moebius * (ArithmeticFunction.moebius * Z)
              - (FLe + FLe) * (ArithmeticFunction.moebius * Z)
              + (FLe * FLe) * Z := by ring
        _ = ArithmeticFunction.moebius * 1 - (FLe + FLe) * 1 + (FLe * FLe) * Z := by rw [hZ]
        _ = ArithmeticFunction.moebius - (FLe + FLe) + (FLe * FLe) * Z := by ring
    have heval := congrArg (fun f : ArithmeticFunction ℤ => f n) halg
    have hconvLe : conv3 muLe n = ((FLe * FLe) * Z) n := conv3_eq_mul_mul_zeta FLe n
    have hconvGt : conv3 muGt n = ((FGt * FGt) * Z) n := conv3_eq_mul_mul_zeta FGt n
    have hmain :
        (ArithmeticFunction.moebius n : ℤ) = 2 * muLe n - conv3 muLe n + conv3 muGt n := by
      rw [hconvLe, hconvGt]
      have h1 :
          ((FGt * FGt) * Z) n =
          ArithmeticFunction.moebius n - (FLe n + FLe n) + ((FLe * FLe) * Z) n := by
        simpa [add_apply, sub_apply] using heval
      change ArithmeticFunction.moebius n =
        2 * FLe n - ((FLe * FLe) * Z) n + ((FGt * FGt) * Z) n
      linarith
    refine ⟨hmain, ?_⟩
    intro hyn
    have hzero : muLe n = 0 := by
      dsimp only [muLe]
      rw [ite_eq_right (not_le.mpr hyn)]
    linarith
  · intro L A B hA hAB hmem hsum
    exact exists_prefix_sum_in_Ioo L A B (le_of_lt hA) hAB hmem hsum
