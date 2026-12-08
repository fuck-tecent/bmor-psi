import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.FinalCore

open MeasureTheory

theorem Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS : (by
  classical
  exact (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) → let N_zeta : ℝ → ℝ := fun T => tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)); let S_err : ℝ → ℝ := fun T => N_zeta T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)); let M_0 : ℝ → ℝ → ℝ := fun h v => if v = 0 then 1 else (Real.sin (h * v / 2) / (h * v / 2)) ^ 2; let m_h : ℝ → ℝ → ℝ := fun h t => tsum (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * M_0 h (t - ρ.1.im)); (∃ C_L : ℝ, 0 < C_L ∧ ∀ T : ℝ, 10 ≤ T → |S_err T| ≤ C_L * Real.log T / Real.log (Real.log T)) ∧ (∀ k : ℕ, 1 ≤ k → ∃ C_k : ℝ, 0 < C_k ∧ ∀ T : ℝ, 10 ≤ T → (1 / T) * intervalIntegral (fun t : ℝ => S_err t ^ (2 * k)) T (2 * T) MeasureTheory.volume ≤ C_k * (Real.log (Real.log T)) ^ k) ∧ (∃ C_GW : ℝ, 20 ≤ C_GW ∧ ∀ (T h M : ℝ), 100 ≤ T → 2 ≤ h → h ≤ Real.log T / 10 → C_GW * (Real.log T / h + 1) ≤ M → h * M ≤ (1 : ℝ) / 4 * Real.log T → MeasureTheory.volume {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ M ≤ m_h h t} ≤ ENNReal.ofReal (T * Real.exp (-M * (Real.log M + Real.log (Real.log M) - C_GW))))) := by
  intro hRH N_zeta S_err M_0 m_h
  exact ⟨MGWLS.C1 hRH, MGWLS.C2 hRH, MGWLS.C3 m_h⟩
