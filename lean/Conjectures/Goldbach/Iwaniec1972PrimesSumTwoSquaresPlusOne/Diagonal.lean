import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Endpoint
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Pairs

open Finset Filter Real
namespace IwaniecShift

/-- A one-sided estimate at equal cutoffs suffices for the full lower bound. -/
theorem of_diagonal_lower
    (diagonal : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      -(η / Real.sqrt (Real.log D)) ≤ lowerMain D D) :
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) / ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      (((Finset.Icc 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ ∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p)).card : ℝ) := by
  obtain ⟨C,hC,hgain⟩ := lower_gain_over_endpoint
  obtain ⟨U,hU,hpairs⟩ := pair_bound
  apply of_main_and_pairs (C/2) U (by positivity) hU _ hpairs
  intro ε he he'
  let η := C * Real.sqrt ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : Tendsto (level ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < 1/2-ε/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hD.eventually (diagonal η hη),hgain ε he he',cutoff_geometry he he',eventually_ge_atTop (2:ℕ)]
    with N hdiag hstep hg hN
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hn
  have hDlog := Real.log_pos (by exact_mod_cast hg.1 : (1:ℝ) < level ε N)
  have hpow : (N:ℝ)^(1/2-ε) ≤ level ε N := (Nat.le_ceil _).trans (by exact_mod_cast hg.2.1)
  have hscale := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpow
  rw [Real.log_rpow (by linarith)] at hscale
  have h4 : Real.log N ≤ 4*Real.log (level ε N) := by
    nlinarith only [hscale,mul_nonneg (by linarith : 0 ≤ 1/4-ε) hlog.le]
  have hroot : Real.sqrt (Real.log N) ≤ 2*Real.sqrt (Real.log (level ε N)) := by
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ)=2 by norm_num] at this
  have hratio : η / Real.sqrt (Real.log (level ε N)) ≤ 2*η / Real.sqrt (Real.log N) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hDlog) (Real.sqrt_pos.mpr hlog)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroot hη.le]
  change -(η / Real.sqrt (Real.log (level ε N))) ≤ lowerMain (level ε N) (level ε N) at hdiag
  have hconst : (C/2)*Real.sqrt ε/Real.sqrt (Real.log N) =
      C*Real.sqrt ε/Real.sqrt (Real.log N) - 2*η/Real.sqrt (Real.log N) := by dsimp [η]; ring
  rw [hconst]
  linarith only [hratio,hdiag,hstep]

end IwaniecShift
