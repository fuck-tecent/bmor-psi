import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Local

/-! Multiplicativity and a finite form of the Euler product. -/
namespace HLi

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

private def dens (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (d : ℝ) * (rho d n / (d.totient : ℝ)^2), by simp⟩

private theorem dens_mult (n : ℕ) : (dens n).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [dens, rho_one], ?_⟩
  intro a b ha hb hab
  simp only [dens, ArithmeticFunction.coe_mk, Nat.cast_mul, Nat.totient_mul hab,
    rho_mul hab (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb), mul_pow]
  rw [mul_div_mul_comm]
  ring

private theorem term_unfold (q n : ℕ) :
    term q n = mu q / (q.totient : ℝ) *
      (dens n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) q := by
  rw [term, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d k => dens n d * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) k)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  simp only [dens, ArithmeticFunction.coe_mk, mu, intCoe_apply]
  ring

def terms (n : ℕ) : ArithmeticFunction ℝ := ⟨fun q => term q n, by simp [term,mu]⟩

theorem terms_mult (n : ℕ) : (terms n).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · change term 1 n = 1
    simp [term, mu, rho_one]
  intro a b ha hb hab
  have hm := ((dens_mult n).mul (isMultiplicative_moebius.intCast (R := ℝ))).map_mul_of_coprime hab
  change term (a*b) n = term a n * term b n
  simp only [term_unfold, Nat.totient_mul hab, mu,
    isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul, Nat.cast_mul, hm]
  rw [mul_div_mul_comm]
  ring

def weighted (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => Real.sqrt q * |term q n|, by simp⟩

theorem weighted_mult (n : ℕ) : (weighted n).IsMultiplicative := by
  have h := terms_mult n
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · change Real.sqrt (1 : ℕ) * |terms n 1| = 1
    simp [h.map_one]
  intro a b ha hb hab
  change Real.sqrt ((a*b : ℕ) : ℝ) * |terms n (a*b)| =
    Real.sqrt a * |terms n a| * (Real.sqrt b * |terms n b|)
  rw [h.map_mul_of_coprime hab, abs_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  ring

/-- Every squarefree integer up to the cutoff divides the radical of the factorial. -/
private theorem small_in_radical {R q : ℕ} (hpos : 0 < q) (hq : q ≤ R)
    (hs : Squarefree q) :
    q ∈ (∏ p ∈ R.factorial.primeFactors, p).divisors := by
  have hP := Nat.squarefree_prod_primeFactors R.factorial
  refine Nat.mem_divisors.mpr ⟨?_, hP.ne_zero⟩
  have hsub := Nat.primeFactors_mono (Nat.dvd_factorial hpos hq) (Nat.factorial_ne_zero R)
  calc q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
       _ ∣ ∏ p ∈ R.factorial.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem series_tail (R n : ℕ) :
    Real.sqrt R *
      |(∏ p ∈ R.factorial.primeFactors, (1 + term p n)) -
        (∑ q ∈ Icc 1 R, term q n)| ≤
      ∏ p ∈ R.factorial.primeFactors, (1 + Real.sqrt p * |term p n|) := by
  let P := ∏ p ∈ R.factorial.primeFactors, p
  let D := P.divisors
  have hP : Squarefree P := Nat.squarefree_prod_primeFactors R.factorial
  have hFac : P.primeFactors = R.factorial.primeFactors := Nat.primeFactors_prod_primeFactors _
  have h1 := (terms_mult n).prodPrimeFactors_one_add_of_squarefree hP
  have h2 := (weighted_mult n).prodPrimeFactors_one_add_of_squarefree hP
  rw [hFac] at h1 h2
  change (∏ p ∈ R.factorial.primeFactors, (1 + term p n)) = ∑ q ∈ D, term q n at h1
  change (∏ p ∈ R.factorial.primeFactors, (1 + Real.sqrt p * |term p n|)) =
    ∑ q ∈ D, Real.sqrt q * |term q n| at h2
  let S := D.filter (· ≤ R)
  have hsub : S ⊆ Icc 1 R := by
    intro q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have heq : (∑ q ∈ S, term q n) = ∑ q ∈ Icc 1 R, term q n := by
    refine sum_subset hsub fun q hq hqs => ?_
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hq
    have hs : ¬ Squarefree q := fun h =>
      hqs (mem_filter.mpr ⟨small_in_radical hlo hhi h, hhi⟩)
    simp [term, mu, moebius_eq_zero_of_not_squarefree hs]
  rw [h1, h2, ← heq, ← sum_sdiff_eq_sub (show S ⊆ D from filter_subset _ _)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show D \ S ⊆ D from sdiff_subset)
    (fun i _ _ => mul_nonneg (Real.sqrt_nonneg i) (abs_nonneg (term i n))))
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
  have hgt : ¬ q ≤ R := fun h =>
    (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, h⟩)
  exact_mod_cast (le_of_not_ge hgt)

end
end HLi
