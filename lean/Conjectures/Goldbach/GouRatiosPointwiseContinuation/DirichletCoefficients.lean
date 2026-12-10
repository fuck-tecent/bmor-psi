import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MultipleSeries
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.RamanujanCoefficient
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouSingularSeries GouMultipleSeries GouFiniteEulerExpansion GouRamanujanCoefficient GouEulerKernel GouReciprocalKernel
namespace GouDirichletCoefficients
noncomputable section

def K (q h:ℕ) : ℂ := (q:ℂ)/(q.totient:ℂ)^2*ramanujan q h*scoeff q h

theorem raw_coefficient (q h:ℕ) (hq:0<q) :
    ((finiteEuler q 1)⁻¹)^2*scoeff q h*
      (∑d∈q.divisors,if q/d∣h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0)=K q h := by
  rw [inverse_one q hq.ne',divisor_coefficient hq h,K]
  have hqC:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
  have htC:(q.totient:ℂ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  field_simp

theorem raw_function (q h:ℕ) (hq:0<q) (z:ℂ) :
    ((finiteEuler q 1)⁻¹)^2*(∑d∈q.divisors,(ArithmeticFunction.moebius d:ℂ)/(d:ℂ)*multipleTerm q (q/d) z h)=
      K q h*(h:ℂ)^(-z) := by
  have he:(∑d∈q.divisors,(ArithmeticFunction.moebius d:ℂ)/(d:ℂ)*multipleTerm q (q/d) z h)=
      (scoeff q h*(h:ℂ)^(-z))*(∑d∈q.divisors,if q/d∣h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    unfold multipleTerm
    split_ifs
    · rw [LSeries.term_def₀ (scoeff q).map_zero]; ring
    · simp
  rw [he,← raw_coefficient q h hq]
  ring

theorem raw_value (q:ℕ) (hq:0<q) (z:ℂ) :
    ((finiteEuler q 1)⁻¹)^2*(∑d∈q.divisors,
      ((ArithmeticFunction.moebius d:ℂ)/(d:ℂ))*(((q/d:ℕ):ℂ)^(-z)*(riemannZeta z*FP q z)))=
      (q:ℂ)^(-z)*D q z := by
  have he:(∑d∈q.divisors,((ArithmeticFunction.moebius d:ℂ)/(d:ℂ))*
      (((q/d:ℕ):ℂ)^(-z)*(riemannZeta z*FP q z)))=
      ((q:ℂ)^(-z)*finiteEuler q (1-z))*(riemannZeta z*FP q z):=by
    rw [expansion q hq.ne' z,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hh:=divisor_power q d hq (Nat.dvd_of_mem_divisors hd) z
    rw [div_eq_mul_inv]
    calc
      _ = (ArithmeticFunction.moebius d:ℂ)*((d:ℂ)⁻¹*((q/d:ℕ):ℂ)^(-z))*(riemannZeta z*FP q z) := by ring
      _ = _ := by rw [hh]; ring
  rw [he,D,div_eq_mul_inv,inv_pow]
  ring

theorem coefficient_hasSum (q:ℕ) (hq:0<q) {z:ℂ} (hz:1<z.re) :
    HasSum (fun h:ℕ=>K q h*(h:ℂ)^(-z)) ((q:ℂ)^(-z)*D q z) := by
  have hd (d:ℕ) (hd:d∈q.divisors) :=
    (multiple_hasSum q (q/d) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))) hz).mul_left
      ((ArithmeticFunction.moebius d:ℂ)/(d:ℂ))
  have hs:HasSum (fun h:ℕ=>∑d∈q.divisors,(ArithmeticFunction.moebius d:ℂ)/(d:ℂ)*multipleTerm q (q/d) z h)
      (∑d∈q.divisors,((ArithmeticFunction.moebius d:ℂ)/(d:ℂ))*(((q/d:ℕ):ℂ)^(-z)*(riemannZeta z*FP q z))):=
    hasSum_sum hd
  have hh:=hs.mul_left (((finiteEuler q 1)⁻¹)^2)
  rw [raw_value q hq z] at hh
  exact hh.congr_fun (fun h=>(raw_function q h hq z).symm)

end
end GouDirichletCoefficients
