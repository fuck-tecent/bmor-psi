import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainSeries
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Contours
open scoped Topology
open Complex Set MeasureTheory Filter
open GouConductorProjection GouMainSeries GouEulerKernel GouSelectorTransform GouContourIntegrand GouContours
namespace GouMainContours
noncomputable section

def line (x a:ℝ) (q:ℕ) : ℂ := ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,integrand x q ((a:ℂ)+(y:ℂ)*I))

theorem quotient_ge_one {N q:ℕ} (hN:0<N) (hq:q∈N.divisors) : 1 ≤ (N:ℝ)/q := by
  have hp:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_mem_divisors hq
  apply (le_div_iff₀ hp).mpr
  simpa using (show (q:ℝ) ≤ N by exact_mod_cast Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors hq))

theorem integrand_sum (N:ℕ) {z:ℂ} :
    (N:ℂ)^z*combinedD N z*M z=
      ∑q∈N.divisors,(count q:ℂ)*integrand ((N:ℝ)/q) q z := by
  rw [combinedD,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hp:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_mem_divisors hq
  dsimp [integrand]
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by positivity : 0 ≤ (N:ℝ)) hp.le,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.cpow_neg]
  ring

theorem line_sum (N:ℕ) (hN:0<N) {a:ℝ} (ha:0<a) (ha1:a≠1) (ha2:a ≤ 3/2) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,(N:ℂ)^((a:ℂ)+(y:ℂ)*I)*combinedD N ((a:ℂ)+(y:ℂ)*I)*M ((a:ℂ)+(y:ℂ)*I))=
      ∑q∈N.divisors,(count q:ℂ)*line ((N:ℝ)/q) a q := by
  simp_rw [integrand_sum]
  rw [integral_finsetSum _ (fun q hq=>(integrand_vertical ha ha1 ha2 (quotient_ge_one hN hq) q).const_mul (count q:ℂ)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [integral_const_mul,line]
  ring

theorem right_sum (N:ℕ) (hN:0<N) (he:Even N) :
    (∑q∈N.divisors,(count q:ℂ)*line ((N:ℝ)/q) (3/2) q)=(N.totient:ℂ)*(SS N:ℂ) := by
  rw [← line_sum N hN (by norm_num) (by norm_num) le_rfl]
  exact exact_main N hN he (by norm_num) le_rfl

theorem main_contour (N:ℕ) (hN:0<N) (he:Even N) {a:ℝ} (ha:0<a) (ha1:a<1) :
    (∑q∈N.divisors,(count q:ℂ)*line ((N:ℝ)/q) a q)+(N:ℂ)*M 1=
      (N.totient:ℂ)*(SS N:ℂ) := by
  have heq (q:ℕ) (hq:q∈N.divisors) :
      (count q:ℂ)*line ((N:ℝ)/q) (3/2) q=
        (count q:ℂ)*line ((N:ℝ)/q) a q+(if q=1 then (N:ℂ)*M 1 else 0) := by
    by_cases hq1:q=1
    · subst q
      simp only [count,one_ne_zero,ite_false,ite_true,Nat.cast_one,div_one,one_mul]
      rw [line,line,principal_shift (by exact_mod_cast hN) ha ha1 (by norm_num) le_rfl]
      push_cast
      field_simp
      simp only [mul_comm I]
    · have hqp:1<q:=by have hh:=Nat.pos_of_mem_divisors hq; omega
      simp only [hq1,ite_false,add_zero,line]
      rw [nonprincipal_shift (quotient_ge_one hN hq) ha (by linarith) le_rfl ha1.ne (by norm_num) hqp]
  have hr:=right_sum N hN he
  have hsum:=Finset.sum_congr rfl heq
  rw [hsum] at hr
  rw [Finset.sum_add_distrib] at hr
  simpa [Nat.one_mem_divisors.mpr hN.ne'] using hr

end
end GouMainContours
