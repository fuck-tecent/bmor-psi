import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PrimeProduct
open scoped Topology
open Complex Set MeasureTheory Filter ArithmeticFunction
namespace GouOddCoefficient
noncomputable section

def ratio (q p:ℕ) : ℝ := if p.Prime ∧ 2<p ∧ ¬p∣q then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def coeff (q:ℕ) : ArithmeticFunction ℂ := ArithmeticFunction.prodPrimeFactors (fun p=>(ratio q p:ℂ))

theorem ratio_bound (q p:ℕ) : 1 ≤ ratio q p ∧ ratio q p ≤ 2 := by
  unfold ratio
  split_ifs with hp
  · have hpR:(3:ℝ) ≤ p:=by exact_mod_cast hp.2.1
    constructor
    · apply (le_div_iff₀ (by linarith : 0<(p:ℝ)-2)).mpr; linarith
    · apply (div_le_iff₀ (by linarith : 0<(p:ℝ)-2)).mpr; linarith
  · norm_num

theorem coeff_mult (q:ℕ) : (coeff q).IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem coeff_norm {ε:ℝ} (hε:0<ε) : ∃ C:ℝ,0<C ∧ ∀ q n:ℕ,0<n → ‖coeff q n‖ ≤ C*(n:ℝ)^ε := by
  obtain ⟨C,hC,hbd⟩:=GouPrimeProduct.bound (show (1:ℝ) ≤ 2 by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro q n hn
  rw [coeff,ArithmeticFunction.prodPrimeFactors_apply hn.ne',norm_prod]
  apply hbd n hn
  intro p hp
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [(ratio_bound q p).1])]
  exact ⟨by linarith [(ratio_bound q p).1],(ratio_bound q p).2⟩

theorem coeff_summable (q:ℕ) {z:ℂ} (hz:1<z.re) : LSeriesSummable (coeff q) z := by
  obtain ⟨C,hC,hbd⟩:=coeff_norm (show 0<(z.re-1)/2 by linarith)
  apply LSeriesSummable_of_le_const_mul_rpow (x:=(z.re+1)/2) (by linarith)
  refine ⟨C,fun n hn=>?_⟩
  convert hbd q n (Nat.pos_of_ne_zero hn) using 1 <;> congr 2 <;> ring

theorem coeff_prime_pow (q p e:ℕ) (hp:p.Prime) (he:e≠0) : coeff q (p^e)=(ratio q p:ℂ) := by
  rw [coeff,ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_prime_pow he hp,Finset.prod_singleton]

theorem local_sum (q p:ℕ) (hp:p.Prime) {z:ℂ} (hz:1<z.re) :
    (∑'e:ℕ,LSeries.term (coeff q) z (p^e))=
      (1+((ratio q p:ℂ)-1)*(p:ℂ)^(-z))/(1-(p:ℂ)^(-z)) := by
  let t:ℂ:=(p:ℂ)^(-z)
  let r:ℂ:=(ratio q p:ℂ)
  have ht:‖t‖<1:=by
    dsimp [t]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hsum:=((hasSum_geometric_of_norm_lt_one ht).mul_left r).add (hasSum_ite_eq (0:ℕ) (1-r))
  have he (e:ℕ) : LSeries.term (coeff q) z (p^e)=r*t^e+(if e=0 then 1-r else 0):=by
    by_cases he:e=0
    · simp [he,coeff,ArithmeticFunction.prodPrimeFactors_apply,ArithmeticFunction.prodPrimeFactors]
    · rw [LSeries.term_def₀ (coeff q).map_zero,coeff_prime_pow q p e hp he,if_neg he,add_zero,Nat.cast_pow]
      dsimp [r,t]
      rw [← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
  rw [tsum_congr he,hsum.tsum_eq]
  have hd:1-t≠0:=by intro h; have ht1:=sub_eq_zero.mp h; rw [← ht1,norm_one] at ht; linarith
  change r*(1-t)⁻¹+(1-r)=(1+(r-1)*t)/(1-t)
  field_simp
  ring

theorem euler_product (q:ℕ) {z:ℂ} (hz:1<z.re) :
    HasProd (fun p:Nat.Primes=>(1+((ratio q p:ℂ)-1)*(p:ℂ)^(-z))/(1-(p:ℂ)^(-z))) (LSeries (coeff q) z) := by
  have h1:LSeries.term (coeff q) z 1=1:=by simp [LSeries.term, (coeff_mult q).map_one]
  have hmul:∀{m n:ℕ},m.Coprime n → LSeries.term (coeff q) z (m*n)=
      LSeries.term (coeff q) z m*LSeries.term (coeff q) z n:=by
    intro m n hmn
    simp only [LSeries.term_def₀ (coeff q).map_zero,(coeff_mult q).map_mul_of_coprime hmn,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  have hh:=EulerProduct.eulerProduct_hasProd h1 hmul (coeff_summable q hz).norm (LSeries.term_zero _ _)
  have he : (fun p:Nat.Primes=>∑'e:ℕ,LSeries.term (coeff q) z ((p:ℕ)^e))=
      (fun p:Nat.Primes=>(1+((ratio q p:ℂ)-1)*(p:ℂ)^(-z))/(1-(p:ℂ)^(-z))) := by
    funext p
    exact local_sum q p p.property hz
  rwa [he] at hh

end
end GouOddCoefficient
