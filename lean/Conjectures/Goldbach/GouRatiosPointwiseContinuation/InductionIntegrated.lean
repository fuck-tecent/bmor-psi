import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Averaging
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity GouSmoothedBounds GouInductionError GouAveraging GouMellinSelector
namespace GouInductionIntegrated
noncomputable section

def fullPairs (N:ℕ) [NeZero N] (z:ℂ) : ℂ :=
  ∑χ:DirichletCharacter ℂ N,χ (-1)*smoothedTwist χ z*smoothedTwist χ⁻¹ z

theorem full_continuous (N:ℕ) [NeZero N] (hN:32 ≤ N) :
    Continuous (fun p:ℝ×ℝ=>fullPairs N (scaled N (freq p))) := by
  unfold fullPairs
  apply continuous_finsetSum
  intro χ _
  have hf:Continuous freq:=by unfold freq; fun_prop
  exact ((continuous_const.mul ((continuous_smoothed N χ (by exact_mod_cast hN)).comp hf)).mul
    ((continuous_smoothed N χ⁻¹ (by exact_mod_cast hN)).comp hf))

theorem pairs_continuous (N q:ℕ) (hN:32 ≤ N) :
    Continuous (fun p:ℝ×ℝ=>pairs q (scaled N (freq p))) := by
  by_cases hq:q=0
  · simp only [hq,pairs,dif_pos rfl]
    exact continuous_const
  · letI:NeZero q:=⟨hq⟩
    simp only [pairs_eq]
    apply continuous_finsetSum
    intro χ _
    have hf:Continuous freq:=by unfold freq; fun_prop
    exact ((continuous_const.mul ((continuous_smoothed q χ (by exact_mod_cast hN)).comp hf)).mul
      ((continuous_smoothed q χ⁻¹ (by exact_mod_cast hN)).comp hf))

theorem integrated_induction (hGRH:GouRatioBounds.GRH) : ∃ B:ℝ,0<B ∧ ∀ (N:ℕ) [NeZero N],32 ≤ N →
    ‖average (fun p=>fullPairs N (scaled N (freq p)))-
      average (fun p=>∑q∈N.divisors,pairs q (scaled N (freq p)))‖ ≤
      Real.exp 20*((N.totient:ℝ)*omission N*(2*envelope B N+omission N)+2*omission N*N) := by
  obtain ⟨B,hB,hb⟩:=all_induction_bound hGRH
  refine ⟨B,hB,?_⟩
  intro N _ hN
  rw [GouAveraging.average_sub (full_continuous N hN) (continuous_finsetSum _ (fun q _=>pairs_continuous N q hN))]
  apply average_bound
  filter_upwards [freq_bound_ae] with p hp
  exact hb N hN (freq p) hp

end
end GouInductionIntegrated
