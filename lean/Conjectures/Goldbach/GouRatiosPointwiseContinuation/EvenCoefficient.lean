import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.OddEulerProduct
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouOddCoefficient GouOddEulerProduct GouEulerKernel
namespace GouEvenCoefficient
noncomputable section

theorem coeff_two_mul (q n:ℕ) : coeff q (2*n)=coeff q n := by
  by_cases hn:n=0
  · simp [hn]
  have hr:(ratio q 2:ℂ)=1:=by norm_num [ratio]
  rw [coeff,ArithmeticFunction.prodPrimeFactors_apply (mul_ne_zero (by norm_num) hn),
    Nat.primeFactors_mul (by norm_num) hn,Nat.prime_two.primeFactors,Finset.singleton_union,
    ArithmeticFunction.prodPrimeFactors_apply hn]
  by_cases h2:2∈n.primeFactors
  · rw [Finset.insert_eq_of_mem h2]
  · rw [Finset.prod_insert h2,hr,one_mul]

theorem F_two (q:ℕ) (z:ℂ) : F q 2 z=if 2∣q then 1 else 2*(2:ℂ)^(-z) := by
  by_cases hq:2∣q
  · simp [F,hq]
  · simp only [F,Nat.prime_two,hq,not_false_eq_true,and_self,ite_true,ite_false]
    norm_num only [Nat.cast_ofNat]
    rw [show (-1:ℂ)-z=(-1)+(-z) by ring,Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_neg_one]
    norm_num
    ring

theorem FP_eq (q:ℕ) {z:ℂ} (hz:0<z.re) : FP q z=oddProduct q z*F q 2 z := by
  have hh:=((odd_multipliable q hz).hasProd.mul (hasProd_ite_eq (2:ℕ) (F q 2 z))).congr_fun
    (g:=fun p:ℕ=>F q p z) (fun p=>by by_cases hp:p=2 <;> simp [oddFactor,hp])
  exact hh.tprod_eq

theorem even_terms_sum (q:ℕ) {z:ℂ} (hz:1<z.re) :
    (∑'n:ℕ,if 2∣n then LSeries.term (coeff q) z n else 0)=(2:ℂ)^(-z)*LSeries (coeff q) z := by
  let f:ℕ→ℂ:=fun n=>if 2∣n then LSeries.term (coeff q) z n else 0
  have hi:Function.Injective (fun n:ℕ=>2*n):=fun m n h=>Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hs:Function.support f⊆Set.range (fun n:ℕ=>2*n):=by
    intro n hn
    have hd:2∣n:=by by_contra h; exact hn (by simp [f,h])
    obtain ⟨k,hk⟩:=hd
    exact ⟨k,hk.symm⟩
  have he (n:ℕ):f (2*n)=(2:ℂ)^(-z)*LSeries.term (coeff q) z n:=by
    simp only [f,dvd_mul_right,ite_true,LSeries.term_def₀ (coeff q).map_zero,coeff_two_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  rw [← hi.tsum_eq hs]
  simp_rw [he]
  rw [tsum_mul_left]
  rfl

end
end GouEvenCoefficient
