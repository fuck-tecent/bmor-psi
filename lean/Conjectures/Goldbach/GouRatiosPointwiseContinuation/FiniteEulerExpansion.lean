import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerKernel
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouReciprocalKernel
namespace GouFiniteEulerExpansion
noncomputable section

def power (z:ℂ) : ArithmeticFunction ℂ where
  toFun n:=if n=0 then 0 else (n:ℂ)^z
  map_zero':=by simp

theorem power_mult (z:ℂ) : (power z).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [power]
  · intro m n hm hn hmn
    simp [power,hm,hn,mul_ne_zero hm hn,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]

theorem expansion (q:ℕ) (hq:q≠0) (z:ℂ) : finiteEuler q (1-z)=
    ∑d∈q.divisors,(ArithmeticFunction.moebius d:ℂ)*(d:ℂ)^(z-1) := by
  have hh:∏p∈q.primeFactors,(1-power (z-1) p)=
      ∑d∈q.divisors,(ArithmeticFunction.moebius d:ℂ)*power (z-1) d:=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub (power (z-1)) (power_mult _) hq
  have he:finiteEuler q (1-z)=∏p∈q.primeFactors,(1-power (z-1) p):=by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [power,ArithmeticFunction.coe_mk,(Nat.prime_of_mem_primeFactors hp).ne_zero,ite_false]
    congr 2
    ring
  rw [he,hh]
  apply Finset.sum_congr rfl
  intro d hd
  simp [power,(Nat.pos_of_mem_divisors hd).ne']

theorem totient_identity (q:ℕ) : (q:ℂ)*finiteEuler q 1=(q.totient:ℂ) := by
  have hh:=congrArg (fun x:ℚ=>(x:ℂ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at hh
  rw [hh]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  simp [Complex.cpow_neg_one,one_div]

theorem inverse_one (q:ℕ) (hq:q≠0) : (finiteEuler q 1)⁻¹=(q:ℂ)/(q.totient:ℂ) := by
  have hqC:(q:ℂ)≠0:=by exact_mod_cast hq
  have htC:(q.totient:ℂ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hh:=totient_identity q
  have he:finiteEuler q 1=(q.totient:ℂ)/(q:ℂ):=by apply (eq_div_iff hqC).mpr; simpa [mul_comm] using hh
  rw [he,inv_div]

end
end GouFiniteEulerExpansion
