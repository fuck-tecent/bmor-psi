import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SingularNormalization
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EvenCoefficient
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouOddCoefficient GouOddEulerProduct GouEvenCoefficient GouSingularNormalization GouEulerKernel
namespace GouSingularSeries
noncomputable section

def scoeff (q:ℕ) : ArithmeticFunction ℂ where
  toFun h:=if h=0 then 0 else (Sq q h:ℂ)
  map_zero':=by simp

theorem scoeff_eq (q h:ℕ) : scoeff q h=constant q*coeff q h*(twoFactor q h:ℂ) := by
  by_cases hh:h=0
  · simp [scoeff,hh]
  · simpa only [scoeff,ArithmeticFunction.coe_mk,hh,ite_false] using Sq_eq q h (Nat.pos_of_ne_zero hh)

theorem two_bound (q h:ℕ) : ‖(twoFactor q h:ℂ)‖ ≤ 2 := by
  unfold twoFactor
  split_ifs <;> norm_num

theorem scoeff_summable (q:ℕ) {z:ℂ} (hz:1<z.re) : LSeriesSummable (scoeff q) z := by
  obtain ⟨C,hC,hbd⟩:=coeff_norm (show 0<(z.re-1)/2 by linarith)
  apply LSeriesSummable_of_le_const_mul_rpow (x:=(z.re+1)/2) (by linarith)
  refine ⟨‖constant q‖*C*2,fun n hn=>?_⟩
  rw [scoeff_eq,norm_mul,norm_mul]
  calc
    _ ≤ ‖constant q‖*(C*(n:ℝ)^((z.re-1)/2))*2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hbd q n (Nat.pos_of_ne_zero hn)) (norm_nonneg _))
        (two_bound q n) (norm_nonneg _) (by positivity)
    _ = _ := by rw [show (z.re+1)/2-1=(z.re-1)/2 by ring]; ring

theorem series_identity (q:ℕ) {z:ℂ} (hz:1<z.re) :
    LSeries (scoeff q) z=riemannZeta z*FP q z := by
  have ht (n:ℕ):LSeries.term (scoeff q) z n=
      constant q*LSeries.term (coeff q) z n*(twoFactor q n:ℂ):=by
    rw [LSeries.term_def₀ (scoeff q).map_zero,LSeries.term_def₀ (coeff q).map_zero,scoeff_eq]
    ring
  rw [FP_eq q (by linarith),← mul_assoc,← product_identity q hz,F_two]
  unfold LSeries
  simp_rw [ht]
  by_cases hq:2∣q
  · simp only [twoFactor,hq,ite_true,Complex.ofReal_one,mul_one,tsum_mul_left]
  · simp only [twoFactor,hq,ite_false]
    calc
      _ = (constant q*2)*(∑'n:ℕ,if 2∣n then LSeries.term (coeff q) z n else 0) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        by_cases hn:2∣n <;> simp [hn] <;> ring
      _ = _ := by rw [even_terms_sum q hz]; unfold LSeries; ring

theorem Sq_mul (q r h:ℕ) (hr:r∣q) : Sq q (r*h)=Sq q h := by
  unfold Sq
  apply tprod_congr
  intro p
  unfold localFactor
  by_cases hp:p.Prime ∧ ¬p∣q
  · have hpr:¬p∣r:=fun hd=>hp.2 (hd.trans hr)
    simp only [hp,ite_true,sigmaLocal,hp.1.dvd_mul,hpr,false_or]
  · simp [hp]

theorem scoeff_mul (q r h:ℕ) (hr:r∣q) (hr0:r≠0) : scoeff q (r*h)=scoeff q h := by
  by_cases hh:h=0
  · simp [hh]
  · simp only [scoeff,ArithmeticFunction.coe_mk,mul_ne_zero hr0 hh,hh,ite_false,Sq_mul q r h hr]

end
end GouSingularSeries
