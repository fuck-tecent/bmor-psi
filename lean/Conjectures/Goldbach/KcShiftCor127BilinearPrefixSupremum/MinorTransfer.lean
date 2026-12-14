import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.TransferR
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Regular-shift transfer block for Corollary 12.7

Directly instantiates `KcShiftReg.TransferR.main_defR` and `KcShiftReg.TransferR.norm_avgM_le`
at arbitrary `δ ∈ (0, 1/2]`, `|N| ≤ x^(3/5)`, and exponent `F = E + 4 * C - ζ - ζβ`.
-/

namespace KcShiftCor127

open KcShiftTII KcShiftReg

theorem minTransfer127 : MinTransfer127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar η ψ hη hψ
  have hPF := paramHyp127_facts hPar
  obtain ⟨hθ₂0, hθ₂h, -, -, -, hι, hϱι, hϱ1, hδ0, hδ1, -, -, -, -, -, hF, hk, -⟩ := hPar
  have hA0 : 0 < A0127 C E ζ ζβ ι ϱ k := by linarith [hPF.2.2.2.2.2.1]
  have hB36 : 36 ≤ B0127 C E ζ ζβ ι ϱ ε₁ k := hPF.2.2.2.2.2.2.2.2.1
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftReg.TransferR.main_defR θ₂ ι ϱ δ k
    (Fpar127 C E ζ ζβ) hθ₂0 hθ₂h hι hϱι hϱ1 hδ0 hk hF
  refine ⟨15 + Cm, by positivity, max 3 (Real.exp L₁), le_max_left _ _, ?_⟩
  intro x hx N hN0 hN35 lam hfam M₁ M₂ Y D hMR h hh Msup hMs0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hL1 : L₁ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact (le_max_right _ _).trans hx
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 4 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  obtain ⟨hM1, hM2, hX34, -, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hNx : (N.natAbs : ℝ) ≤ x := by
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) := hN35
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) := hN35
      _ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
  set P : KcShiftReg.TransferR.PrmR :=
    ⟨θ₂, ι, ϱ, δ, A0127 C E ζ ζβ ι ϱ k, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftReg.TransferR.HypR P :=
    ⟨hθ₂0, hθ₂h, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNx, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftReg.TransferR.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftReg.TransferR.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ) :=
    Real.rpow_nonneg (by linarith) _
  have h1 := norm_sub_norm_le
    (KcShiftReg.TransferR.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ))
    (KcShiftReg.TransferR.avgM P)
  have hT' : ‖KcShiftReg.TransferR.T_R P /
        (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
      KcShiftReg.TransferR.avgM P‖ ≤
      Cm * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ) := hT
  have hsum : ‖KcShiftReg.TransferR.T_R P /
        (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)) := by
    nlinarith
  exact hsum

end KcShiftCor127
