import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SingularSeries
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.FiniteEulerExpansion
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouSingularSeries GouFiniteEulerExpansion GouEulerKernel GouReciprocalKernel
namespace GouMultipleSeries
noncomputable section

def multipleTerm (q r:ℕ) (z:ℂ) (h:ℕ) : ℂ := if r∣h then LSeries.term (scoeff q) z h else 0

theorem multiple_hasSum (q r:ℕ) (hr:r∣q) (hr0:r≠0) {z:ℂ} (hz:1<z.re) :
    HasSum (multipleTerm q r z) ((r:ℂ)^(-z)*(riemannZeta z*FP q z)) := by
  have hi:Function.Injective (fun n:ℕ=>r*n):=fun m n h=>Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) h
  apply (hi.hasSum_iff (fun h hh=>?_)).mp
  · have he (n:ℕ):multipleTerm q r z (r*n)=(r:ℂ)^(-z)*LSeries.term (scoeff q) z n:=by
      simp only [multipleTerm,dvd_mul_right,ite_true,LSeries.term_def₀ (scoeff q).map_zero,
        scoeff_mul q r n hr hr0,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
      ring
    have hs:=((scoeff_summable q hz).hasSum).mul_left ((r:ℂ)^(-z))
    change HasSum (fun n:ℕ=>(r:ℂ)^(-z)*LSeries.term (scoeff q) z n) ((r:ℂ)^(-z)*LSeries (scoeff q) z) at hs
    rw [series_identity q hz] at hs
    exact hs.congr_fun (fun n=>he n)
  · have hd:¬r∣h:=by
      rintro ⟨k,hk⟩
      exact hh ⟨k,hk.symm⟩
    simp [multipleTerm,hd]

theorem divisor_power (q d:ℕ) (hq:0<q) (hd:d∣q) (z:ℂ) :
    (d:ℂ)⁻¹*((q/d:ℕ):ℂ)^(-z)=(q:ℂ)^(-z)*(d:ℂ)^(z-1) := by
  have hd0:0<d:=Nat.pos_of_dvd_of_pos hd hq
  have hdC:(d:ℂ)≠0:=by exact_mod_cast hd0.ne'
  have hmul:(q:ℂ)=(d:ℂ)*((q/d:ℕ):ℂ):=by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [hmul,Complex.natCast_mul_natCast_cpow]
  calc
    _ = ((d:ℂ)^(-z)*(d:ℂ)^(z-1))*((q/d:ℕ):ℂ)^(-z) := by
      rw [← Complex.cpow_add _ _ hdC,show -z+(z-1)=(-1:ℂ) by ring,Complex.cpow_neg_one]
    _ = _ := by ring

end
end GouMultipleSeries
