import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct
-- Uses GoldbachDensity.squarefree_ramanujan_sum and BinaryRamanujanEuler.factor
-- from goldbach-proofs 4188a979, GrhGoldbachExceptionDensity.lean and
-- AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct.lean.
open Finset ArithmeticFunction GoldbachDensity GoldbachDensityCircle
namespace FiniteRamanujan
noncomputable def amp (q:ℕ) : ℂ := (moebius q:ℂ)/(q.totient:ℂ)
lemma arith (n q:ℕ) :
    ((∑ a ∈ (range q).filter (fun a=>a.Coprime q),
      fourier (-(n:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ))) * amp q^2) =
       (BinaryRamanujanEuler.a n q:ℂ) := by
  classical
  by_cases hs:Squarefree q
  · have hμ : (moebius q:ℂ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    have hϕ : (q.totient:ℂ)=∏ p ∈ q.primeFactors,((p:ℂ)-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hs,Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul,Nat.cast_prod]
      exact prod_congr rfl fun p hp=>by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
    have H := squarefree_ramanujan_sum q.primeFactors (fun p hp=>Nat.prime_of_mem_primeFactors hp) n
    rw [Nat.prod_primeFactors_of_squarefree hs] at H
    have he (a:ℕ) : fourier (-(n:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ))=rationalPhase n q a := by
      rw [fourier_coe_apply,arcCenter,rationalPhase];push_cast;congr 1;ring
    simp_rw [he]
    rw [H,amp,div_pow,hμ,hϕ,←prod_pow,mul_one_div,←prod_div_distrib,BinaryRamanujanEuler.factor n hs,Complex.ofReal_prod]
    apply prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hd:p∣n <;> simp [BinaryRamanujanEuler.W,hpr,hd]
  · simp [amp,moebius_eq_zero_of_not_squarefree hs,BinaryRamanujanEuler.a,hs]
end FiniteRamanujan
