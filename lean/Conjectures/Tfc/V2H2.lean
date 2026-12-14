import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

theorem Conjectures.Tfc.V2H2 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let t := ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))
      let normT := fun f : X → ℝ => (MeasureTheory.eLpNorm f t μ).toReal
      let lam := (N : ℝ) - α
      let raw := fun f : X → ℝ => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y => ‖x-y‖ ^ (-lam) * f y))
      let D := fun f : X → ℝ => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y =>
          (if x = y then 0 else A * ‖x-y‖ ^ (α - (N : ℝ))) * f y))
      let B := fun f : X → ℝ => ∃ a : X, ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
        Filter.Eventually (fun x => f x = c * (1 + ‖x-a‖ ^ (2 : ℕ) / b^2) ^
          (-((N : ℝ) + α) / 2)) (MeasureTheory.ae μ)
      let L := Real.pi ^ (lam/2) * Real.Gamma (((N : ℝ)-lam)/2) /
        Real.Gamma ((N : ℝ)-lam/2) * (Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ)/2)) ^
          (1-lam/(N : ℝ))
      let C := Real.Gamma (((N : ℝ)-α)/2) /
        ((2 : ℝ)^α * Real.pi^(α/2) * Real.Gamma (((N : ℝ)+α)/2)) *
        (Real.Gamma (N : ℝ)/Real.Gamma ((N : ℝ)/2))^(α/(N : ℝ))
      ∀ f : X → ℝ, MeasureTheory.MemLp f t μ →
        Filter.Eventually (fun x => 0 ≤ f x) (MeasureTheory.ae μ) →
        ¬ Filter.Eventually (fun x => f x = 0) (MeasureTheory.ae μ) →
        raw f ≤ L * (normT f)^2 → ((raw f = L * (normT f)^2) ↔ B f) →
        D f ≤ C * (normT f)^2 ∧ ((D f = C * (normT f)^2) ↔ B f)) := by
  classical
  intro N α hN hα hαN X μ A t normT lam raw D B L C f _ _ _ hraw heq
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlam : 0 < lam := sub_pos.mpr hαN
  have hexp : α - (N : ℝ) = -lam := by dsimp only [lam]; ring
  have harg₁ : ((N : ℝ) - lam) / 2 = α / 2 := by dsimp only [lam]; ring
  have harg₂ : (N : ℝ) - lam / 2 = ((N : ℝ) + α) / 2 := by dsimp only [lam]; ring
  have harg₃ : 1 - lam / (N : ℝ) = α / (N : ℝ) := by
    dsimp only [lam]
    field_simp
    ring
  have hpi : Real.pi ^ ((N : ℝ) / 2) = Real.pi ^ (lam / 2) * Real.pi ^ (α / 2) := by
    rw [← Real.rpow_add Real.pi_pos,
      show (N : ℝ) / 2 = lam / 2 + α / 2 by dsimp only [lam]; ring]
  have hGammaα : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGammaSum : 0 < Real.Gamma (((N : ℝ) + α) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hGammaDiff : 0 < Real.Gamma (((N : ℝ) - α) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hPiAlpha : 0 < Real.pi ^ (α / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hPiLam : 0 < Real.pi ^ (lam / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hPiN : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hTwo : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hA : 0 < A := by
    dsimp only [A]
    exact div_pos hGammaDiff (mul_pos (mul_pos hPiN hTwo) hGammaα)
  have hAC : A * L = C := by
    dsimp only [A, L, C]
    rw [harg₁, harg₂, harg₃, hpi]
    field_simp [hGammaα.ne', hGammaSum.ne', hPiAlpha.ne', hPiLam.ne', hTwo.ne']
  have hD : D f = A * raw f := by
    dsimp only [D, raw]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have hK : (∫ y, (if x = y then 0 else A * ‖x - y‖ ^ (α - (N : ℝ))) * f y ∂μ) =
        A * (∫ y, ‖x - y‖ ^ (-lam) * f y ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hxy : x = y
      · subst y
        simp [Real.zero_rpow (neg_ne_zero.mpr hlam.ne')]
      · simp [hxy, hexp, mul_assoc]
    rw [hK]
    ring
  rw [hD, ← hAC, mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left hraw hA.le, ?_⟩
  constructor
  · intro h
    exact heq.mp (mul_left_cancel₀ hA.ne' h)
  · intro h
    exact congrArg (fun z : ℝ => A * z) (heq.mpr h)
