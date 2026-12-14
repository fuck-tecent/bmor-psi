import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthTuranHlExplicitFormulaDominanceThreshold :
    (letI := Classical.propDecidable;
    ∀ (γ C_HL T₀ : ℝ), 0 < γ → γ < 1 → 0 < C_HL → 2 ≤ T₀ →
      let δ := (1 - γ) / 2;
      4 * (4 * C_HL / δ) ^ (1 / δ) < T₀ →
      4 * C_HL * Real.log (4 * T₀) / T₀ < T₀ ^ (-γ)) := by
  intro γ C T _ hγ hC hT
  let δ := (1 - γ) / 2
  change 4 * (4 * C / δ) ^ (1 / δ) < T → _
  intro h
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ht : 0 < T := by linarith
  have hbase : 0 < 4 * C / δ := by positivity
  have hcut : (4 * C / δ) ^ (1 / δ) < T / 4 := by linarith only [h]
  have hcoeff := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) hcut hδ
  rw [one_div, Real.rpow_inv_rpow hbase.le hδ.ne'] at hcoeff
  have hlog' : Real.log (4 * T) ≤ (4 * T) ^ δ / δ :=
    Real.log_le_rpow_div (by positivity) hδ
  apply (div_lt_iff₀ ht).mpr
  calc
    4 * C * Real.log (4 * T) ≤ 4 * C * ((4 * T) ^ δ / δ) :=
      mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = (4 * C / δ) * (4 * T) ^ δ := by ring
    _ < (T / 4) ^ δ * (4 * T) ^ δ :=
      mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos (by positivity) _)
    _ = (T * T) ^ δ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    _ = T ^ (-γ) * T := by
      rw [Real.mul_rpow ht.le ht.le, ← Real.rpow_add ht,
        show δ + δ = -γ + 1 by dsimp [δ]; ring, Real.rpow_add_one ht.ne']
