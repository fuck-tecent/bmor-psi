import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ConductorProjection
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinDirichlet
open scoped Topology
open Complex Set MeasureTheory Filter
open GouConductorProjection GouDirichletCoefficients GouEulerKernel GouSelectorTransform
namespace GouMainSeries
noncomputable section

def combinedD (N:ℕ) (z:ℂ) : ℂ := ∑q∈N.divisors,(count q:ℂ)*((q:ℂ)^(-z)*D q z)

theorem coefficient_hasSum (N:ℕ) {z:ℂ} (hz:1<z.re) :
    HasSum (LSeries.term (coefficient N) z) (combinedD N z) := by
  have hs:=hasSum_sum (fun q (hq:q∈N.divisors)=>
    (GouDirichletCoefficients.coefficient_hasSum q (Nat.pos_of_mem_divisors hq) hz).mul_left (count q:ℂ))
  change HasSum _ (combinedD N z) at hs
  apply hs.congr_fun
  intro h
  rw [LSeries.term_def₀ (coefficient_zero N),coefficient,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem coefficient_summable (N:ℕ) {z:ℂ} (hz:1<z.re) : LSeriesSummable (coefficient N) z :=
  (coefficient_hasSum N hz).summable

theorem coefficient_series (N:ℕ) {z:ℂ} (hz:1<z.re) :
    LSeries (coefficient N) z=combinedD N z := (coefficient_hasSum N hz).tsum_eq

theorem exact_main (N:ℕ) (hN:0<N) (he:Even N) {σ:ℝ} (hσ:1<σ) (hσ2:σ ≤ 3/2) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,(N:ℂ)^((σ:ℂ)+(y:ℂ)*I)*combinedD N ((σ:ℂ)+(y:ℂ)*I)*M ((σ:ℂ)+(y:ℂ)*I))=
      (N.totient:ℂ)*(SS N:ℂ) := by
  have hi:=GouMellinDirichlet.inversion_series (a:=coefficient N) (x:=(N:ℝ))
    (by exact_mod_cast hN) (by linarith) hσ2 (coefficient_summable N (by simpa using hσ))
  simp only [Complex.ofReal_natCast] at hi
  have hs: (fun y:ℝ=>LSeries (coefficient N) ((σ:ℂ)+(y:ℂ)*I))=
      (fun y:ℝ=>combinedD N ((σ:ℂ)+(y:ℂ)*I)):=by
    funext y
    exact coefficient_series N (by simpa using hσ)
  simp_rw [congrFun hs] at hi
  rw [hi]
  simp_rw [weighted_selector N hN he]
  simp

end
end GouMainSeries
