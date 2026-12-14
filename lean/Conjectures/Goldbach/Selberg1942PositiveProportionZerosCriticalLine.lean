import Mathlib
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine

namespace ConreyAdapter

/-- From Conrey's count: a finite set of critical zeros up to height `T` with the 2/5 bound. -/
theorem zeros_finset
    (hC : ∃ T0 : ℝ, 100 ≤ T0 ∧
      ∀ T : ℝ, T0 ≤ T →
        ((2 : ℝ) / 5) * (T / (2 * Real.pi)) *
          Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
          (Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} : ℝ)) :
    ∃ T0 : ℝ, 100 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T →
      0 < (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ∧
      Real.log T / 4 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) ∧
      ∃ S : Finset ℝ,
        (∀ t ∈ S, 0 < t ∧ t ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0) ∧
        ((2 : ℝ) / 5) * (T / (2 * Real.pi)) *
          Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ (S.card : ℝ) := by
  obtain ⟨T0, hT0, h⟩ := hC
  refine ⟨T0, hT0, fun T hT => ?_⟩
  have hT100 : (100 : ℝ) ≤ T := le_trans hT0 hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hden : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  -- log (2 π e) ≤ 3
  have hl1 : Real.log (2 * Real.pi * Real.exp 1) ≤ 3 := by
    have h8 : 2 * Real.pi * Real.exp 1 ≤ Real.exp 3 := by
      have h2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
      have he3' : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h4 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rw [he3']
      nlinarith
    calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 3) := Real.log_le_log hden h8
      _ = 3 := Real.log_exp 3
  -- log T ≥ 4
  have hl2 : (4 : ℝ) ≤ Real.log T := by
    have h81 : Real.exp 4 ≤ 100 := by
      have he4 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h9 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
      have h0 : 0 ≤ Real.exp 1 * Real.exp 1 := by positivity
      rw [he4]
      nlinarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 4) (le_trans h81 hT100)
  have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) =
      Real.log T - Real.log (2 * Real.pi * Real.exp 1) := Real.log_div hTpos.ne' hden.ne'
  have hlogpos : (1 : ℝ) ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by rw [hlog]; linarith
  have hq : Real.log T / 4 ≤ Real.log (T / (2 * Real.pi * Real.exp 1)) := by rw [hlog]; linarith
  have hfac : (0 : ℝ) < T / (2 * Real.pi) := by positivity
  have hmain : 0 < (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) := by
    apply mul_pos hfac; linarith
  refine ⟨hmain, hq, ?_⟩
  have hcard := h T hT
  have hpos : (0 : ℝ) < (Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} : ℝ) := by
    have : 0 < ((2 : ℝ) / 5) * (T / (2 * Real.pi)) *
          Real.log (T / (2 * Real.pi * Real.exp 1)) := by
      have := hmain; nlinarith
    linarith
  have hnat : 0 < Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := by exact_mod_cast hpos
  have hfin : Finite {t : ℝ // 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := (Nat.card_pos_iff.mp hnat).2
  have hsetfin : Set.Finite {t : ℝ | 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := Set.toFinite _
  refine ⟨hsetfin.toFinset, fun t ht => by simpa using ht, ?_⟩
  have hc : hsetfin.toFinset.card = Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := by
    rw [← Set.ncard_eq_toFinset_card _ hsetfin]
    rfl
  rw [hc]
  exact hcard

end ConreyAdapter

theorem Conjectures.Goldbach.Selberg1942PositiveProportionZerosCriticalLine : (letI := Classical.propDecidable;
∃ (c : ℝ) (T0 : ℝ), 0 < c ∧ 10 ≤ T0 ∧
  ∀ T : ℝ, T0 ≤ T →
    ∃ S : Finset ℝ,
      (∀ t ∈ S, 0 < t ∧ t ≤ T ∧
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0) ∧
      c * T * Real.log T ≤ (S.card : ℝ)) := by
  obtain ⟨T0, hT0, h⟩ := ConreyAdapter.zeros_finset Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine
  refine ⟨1 / (20 * Real.pi), T0, by positivity, by linarith, fun T hT => ?_⟩
  obtain ⟨-, hq, S, hS, hcard⟩ := h T hT
  refine ⟨S, hS, le_trans ?_ hcard⟩
  have hTpos : (0 : ℝ) < T := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have e1 : 1 / (20 * Real.pi) * T * Real.log T = (2 / 5) * (T / (2 * Real.pi)) * (Real.log T / 4) := by
    field_simp
    ring
  rw [e1]
  have hfac : (0 : ℝ) ≤ (2 / 5) * (T / (2 * Real.pi)) := by positivity
  exact mul_le_mul_of_nonneg_left hq hfac
