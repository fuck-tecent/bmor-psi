import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnfCesaroChebyshevToGoldbachBridge

open scoped Classical

private theorem cesaro_lambda (m : ℕ) :
    (if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime
     then Real.log (m.minFac : ℝ) else 0) = ArithmeticFunction.vonMangoldt m := by
  have h : (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime) ↔ IsPrimePow m := by
    constructor
    · rintro ⟨k, hk, he, hp⟩
      exact (isPrimePow_nat_iff m).mpr ⟨m.minFac, k, hp, (Finset.mem_Icc.mp hk).1, he⟩
    · intro hm
      obtain ⟨k, hlog, hk, he⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk, hlog.trans (Nat.log_le_self 2 m)⟩,
        he.symm, Nat.minFac_prime hm.ne_one⟩
  simp only [ArithmeticFunction.vonMangoldt_apply, h]

private theorem cesaro_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.sqrt x * (Real.log (2*x))^2 ≤ K * x^((1:ℝ)/2 + δ) := by
  refine ⟨(2 : ℝ)^δ / (δ/2)^2, by positivity, ?_⟩
  intro x hx
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h₂ : 1 ≤ 2*x := by linarith
  have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ 2*x) (by positivity : 0 < δ/2)
  have hp : ((2*x)^(δ/2))^2 = (2*x)^δ := by
    rw [sq, ← Real.rpow_add (by positivity : 0 < 2*x), add_halves]
  calc
    _ ≤ Real.sqrt x * ((2*x)^(δ/2) / (δ/2))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h₂) hlog 2)
        (Real.sqrt_nonneg x)
    _ = _ := by
      rw [div_pow, hp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le,
        Real.sqrt_eq_rpow, Real.rpow_add hx₀]
      ring

theorem Conjectures.Goldbach.AnfCesaroAverageGoldbachRhScaleOpen : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤
            C * (X : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by
  classical
  intro Λ R ε hε
  let δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  let Θ : ℝ := 1 / 2 + δ
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨K, hK, hg⟩ := cesaro_growth δ hδ
  have hψ : ∀ X : ℕ, 1 ≤ X →
      |(∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt m) - (X : ℝ)| ≤
        (C * K + 1) * (X : ℝ) ^ Θ := by
    intro X hX
    rcases eq_or_lt_of_le hX with rfl | h
    · simpa using (show (1 : ℝ) ≤ C * K + 1 by nlinarith)
    have hzero : 0 ∉ Finset.Icc 1 X := by simp
    have hr : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    calc
      _ ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
        simpa [Finset.sum_filter, Nat.mod_one, hr, Finset.sum_insert hzero] using
          hAP 1 0 X (by decide) (by decide) h
      _ ≤ C * K * (X : ℝ) ^ Θ := by
        rw [mul_assoc, mul_assoc C K]
        exact mul_le_mul_of_nonneg_left (hg X (by exact_mod_cast hX)) hC.le
      _ ≤ _ := by
        gcongr
        linarith
  have hsum := Conjectures.Goldbach.AnfCesaroChebyshevToGoldbachBridge Θ
    (by unfold Θ; linarith) (by unfold Θ; linarith) (C * K + 1) (by positivity)
  obtain ⟨B, hB, hbound⟩ := hsum (by
    intro X hX
    simpa only [cesaro_lambda] using hψ X hX)
  refine ⟨B, hB, ?_⟩
  intro X hX
  refine (hbound X (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ X by omega)
  · unfold Θ
    linarith
