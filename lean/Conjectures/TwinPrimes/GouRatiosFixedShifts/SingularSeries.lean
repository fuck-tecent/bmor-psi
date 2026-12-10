import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/- Adapted from Conjectures.TwinPrimes.LeeSingularSeriesDirichletExpansion in Goldbach-Proofs, revision a072e191a. -/

open Finset Nat
open scoped ArithmeticFunction.zeta

namespace LeeSingularExpansion

private noncomputable def factor (p : ℕ) : ℝ :=
  if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

private lemma factor_nonneg (p : ℕ) : 0 ≤ factor p := by
  unfold factor
  split_ifs with hp
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  · norm_num

private lemma factor_le_two (p : ℕ) : factor p ≤ 2 := by
  unfold factor
  split_ifs with hp
  · have hp3 : 3 ≤ p := by omega
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

private lemma one_le_factor (p : ℕ) : 1 ≤ factor p := by
  unfold factor
  split_ifs with hp
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

private noncomputable def weight : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, factor p, by simp⟩

private lemma weight_apply {n : ℕ} (hn : n ≠ 0) :
    weight n = ∏ p ∈ n.primeFactors, factor p := by
  simp [weight, hn]

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight_apply hn]
    exact prod_nonneg (fun p _ => factor_nonneg p)

private lemma weight_multiplicative : weight.IsMultiplicative := by
  refine ⟨by simp [weight], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [weight_apply (mul_ne_zero hm hn), weight_apply hm, weight_apply hn,
    hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]

private lemma weight_le_divisors (n : ℕ) : weight n ≤ (n.divisors.card : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [weight_apply hn, Nat.card_divisors hn, Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun p _ => factor_nonneg p)
  intro p hp
  rw [Nat.cast_add, Nat.cast_one]
  have hnpos : 0 < n.factorization p := by
    have hp' : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
  have hcast : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast hnpos
  exact (factor_le_two p).trans (by linarith)

private lemma weight_geometric {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    weight (p ^ e) = factor p := by
  rw [weight_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow p he, hp.primeFactors]
  simp

private lemma z_ne_zero {z : ℂ} (hz : 1 < z.re) : z ≠ 0 := by
  rintro rfl
  norm_num at hz

private noncomputable def weighted {z : ℂ} (hz : 1 < z.re) : ArithmeticFunction ℂ :=
  ⟨fun n => (weight n : ℂ) * riemannZetaSummandHom (z_ne_zero hz) n, by simp⟩

private lemma weighted_multiplicative {z : ℂ} (hz : 1 < z.re) :
    (weighted hz).IsMultiplicative := by
  refine ⟨by simp [weighted, weight], ?_⟩
  intro m n hmn
  simp only [weighted, ArithmeticFunction.coe_mk, weight_multiplicative.map_mul_of_coprime hmn,
    Complex.ofReal_mul, map_mul]
  ring

private lemma divisor_majorant (n : ℕ) :
    ((ζ : ArithmeticFunction ℂ) * ζ) n = (n.divisors.card : ℂ) := by
  have h : (ζ : ArithmeticFunction ℕ) * ζ = ArithmeticFunction.sigma 0 := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply, h,
    ArithmeticFunction.sigma_zero_apply]

private lemma weighted_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n => ‖weighted hz n‖) := by
  have hζ : LSeriesSummable (fun n => (ζ : ArithmeticFunction ℂ) n) z :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
  have hconv := (ArithmeticFunction.LSeriesSummable_mul hζ hζ).norm
  apply hconv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [LSeries.term_def₀ (show ((ζ : ArithmeticFunction ℂ) * ζ) 0 = 0 by simp), divisor_majorant]
  change ‖(weight n : ℂ) * (n : ℂ) ^ (-z)‖ ≤ ‖(n.divisors.card : ℂ) * (n : ℂ) ^ (-z)‖
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    abs_of_nonneg (weight_nonneg n)]
  exact mul_le_mul_of_nonneg_right (weight_le_divisors n) (norm_nonneg _)

private lemma prime_ratio_norm {z : ℂ} (hz : 1 < z.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-z)‖ < 1 := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
    (lt_trans zero_lt_one hp₁), Complex.neg_re, ← Real.rpow_zero (p : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt hp₁ (by linarith)

private lemma local_series {z : ℂ} (hz : 1 < z.re) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, weighted hz (p ^ e)) =
      (1 + ((factor p : ℂ) - 1) * (p : ℂ) ^ (-z)) * (1 - (p : ℂ) ^ (-z))⁻¹ := by
  let r : ℂ := (p : ℂ) ^ (-z)
  have hr : ‖r‖ < 1 := prime_ratio_norm hz hp
  have hden : 1 - r ≠ 0 := by
    intro he
    have her : r = 1 := (sub_eq_zero.mp he).symm
    simp [her] at hr
  have hshift (e : ℕ) : weighted hz (p ^ (e + 1)) = ((factor p : ℂ) * r) * r ^ e := by
    change (weight (p ^ (e + 1)) : ℂ) *
        riemannZetaSummandHom (z_ne_zero hz) (p ^ (e + 1)) = _
    rw [weight_geometric hp (Nat.succ_ne_zero e), map_pow, pow_succ]
    change (factor p : ℂ) * (r ^ e * r) = _
    ring
  have htail : HasSum (fun e : ℕ => weighted hz (p ^ (e + 1)))
      (((factor p : ℂ) * r) * (1 - r)⁻¹) := by
    simpa only [hshift] using (hasSum_geometric_of_norm_lt_one hr).mul_left ((factor p : ℂ) * r)
  have hfull : Summable (fun e : ℕ => weighted hz (p ^ e)) :=
    (summable_nat_add_iff 1).mp htail.summable
  rw [hfull.tsum_eq_zero_add, pow_zero, (weighted_multiplicative hz).1, htail.tsum_eq]
  change 1 + (factor p : ℂ) * r * (1 - r)⁻¹ =
    (1 + ((factor p : ℂ) - 1) * r) * (1 - r)⁻¹
  field_simp
  ring

private noncomputable def correction (z : ℂ) (p : Nat.Primes) : ℂ :=
  1 + ((factor (p : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-z)

private lemma correction_multipliable {z : ℂ} (hz : 1 < z.re) :
    Multipliable (correction z) := by
  unfold correction
  apply multipliable_one_add_of_summable
  have hs := (summable_riemannZetaSummand hz).comp_injective
    (show Function.Injective (fun p : Nat.Primes => (p : ℕ)) from Subtype.val_injective)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  change ‖((factor (p : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-z)‖ ≤ ‖(p : ℂ) ^ (-z)‖
  have hf : ‖(factor (p : ℕ) : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (one_le_factor _))]
    linarith [factor_le_two (p : ℕ)]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hf

private lemma weighted_euler {z : ℂ} (hz : 1 < z.re) :
    (∑' n : ℕ, weighted hz n) = (∏' p : Nat.Primes, correction z p) * riemannZeta z := by
  have hprod := (correction_multipliable hz).hasProd.mul (riemannZeta_eulerProduct_hasProd hz)
  rw [← (weighted_multiplicative hz).eulerProduct_tprod (weighted_summable hz), ← hprod.tprod_eq]
  apply tprod_congr
  intro p
  exact local_series hz p.property

private noncomputable def base (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private lemma base_multipliable : Multipliable base := by
  let d : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0
  have hmaj : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
    apply (summable_nat_add_iff 1).mp
    simp
  have hsum : Summable d := by
    apply hmaj.of_norm_bounded
    intro p
    unfold d
    split_ifs with hp
    · have h : 1 ≤ p := by omega
      rw [Nat.cast_sub h]
      simp
    · simp
  exact (Real.multipliable_one_add_of_summable hsum).congr (fun p => by
    simp only [base, d]
    split_ifs <;> ring)

private noncomputable def eulerTerm (z : ℂ) (p : ℕ) : ℂ :=
  if p.Prime ∧ 2 < p then
    (1 - 1 / ((p : ℂ) - 1)^2) * (1 + (p : ℂ)^(-z) / ((p : ℂ) - 2)) else 1

private lemma combined_euler {z : ℂ} (hz : 1 < z.re) :
    ((∏' p : ℕ, base p : ℝ) : ℂ) * (∑' n : ℕ, weighted hz n) =
      (∏' p : ℕ, eulerTerm z p) * riemannZeta z := by
  let inc : Nat.Primes → ℕ := Subtype.val
  have hi : Function.Injective inc := Subtype.val_injective
  have hs (p : ℕ) (hp : p ∉ Set.range inc) : ¬ p.Prime := by
    intro h
    exact hp ⟨⟨p, h⟩, rfl⟩
  have hb : HasProd (fun p : Nat.Primes => base p) (∏' p : ℕ, base p) :=
    (hi.hasProd_iff (fun p hp => by simp [base, hs p hp])).mpr base_multipliable.hasProd
  have hbc := hb.map Complex.ofRealHom Complex.continuous_ofReal
  have hprod := hbc.mul (correction_multipliable hz).hasProd
  have hg (p : Nat.Primes) : (base (p : ℕ) : ℂ) * correction z p = eulerTerm z p := by
    simp only [base, correction, eulerTerm, p.property, true_and]
    by_cases hp : 2 < (p : ℕ)
    · simp only [hp, ite_true, factor, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      congr 1
      have he : (p : ℂ) - 2 ≠ 0 := by
        intro h
        have hh := congrArg Complex.re h
        simp at hh
        exact (ne_of_gt (by exact_mod_cast hp : (2 : ℝ) < (p : ℕ))) (sub_eq_zero.mp hh)
      have hv : ((p : ℂ) - 1) / ((p : ℂ) - 2) - 1 = 1 / ((p : ℂ) - 2) := by
        apply (eq_div_iff he).mpr
        rw [sub_mul, div_mul_cancel₀ _ he, one_mul]
        ring
      rw [hv]
      ring
    · simp [hp, factor]
  have hfun : (fun p : Nat.Primes => (base (p : ℕ) : ℂ) * correction z p) =
      eulerTerm z ∘ inc := funext hg
  have hres : HasProd (eulerTerm z) (((∏' p : ℕ, base p : ℝ) : ℂ) *
      (∏' p : Nat.Primes, correction z p)) :=
    (hi.hasProd_iff (fun p hp => by simp [eulerTerm, hs p hp])).mp
      (hfun ▸ hprod)
  rw [weighted_euler hz, ← mul_assoc, hres.tprod_eq]

private lemma weight_double (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [weight_apply (mul_ne_zero (by decide) hn), weight_apply hn,
    Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn, Nat.prime_two.primeFactors,
    Finset.singleton_union]
  by_cases h : 2 ∈ n.primeFactors
  · rw [Finset.insert_eq_of_mem h]
  · rw [Finset.prod_insert h]
    simp [factor]

private noncomputable def countSeries (z : ℂ) (h : ℕ) : ℂ :=
  if 0 < h ∧ Even h then
    ((2 * (∏' p : ℕ, base p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) : ℝ) : ℂ) *
      (h : ℂ)^(-z)
  else 0

private lemma countSeries_double {z : ℂ} (hz : 1 < z.re) (n : ℕ) :
    countSeries z (2 * n) = (2 : ℂ)^(1-z) * ((∏' p : ℕ, base p : ℝ) : ℂ) * weighted hz n := by
  by_cases hn : n = 0
  · simp [hn, countSeries]
  have hpos : 0 < 2 * n := Nat.pos_of_ne_zero (mul_ne_zero (by decide) hn)
  have he : Even (2 * n) := ⟨n, by omega⟩
  have hw : (∏ p ∈ (2 * n).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)) = weight n := by
    rw [← weight_double n, weight_apply hpos.ne', Finset.prod_filter]
    rfl
  have hmul := (riemannZetaSummandHom (z_ne_zero hz)).map_mul 2 n
  change ((2 * n : ℕ) : ℂ)^(-z) = (2 : ℂ)^(-z) * (n : ℂ)^(-z) at hmul
  unfold countSeries
  rw [ite_eq_left ⟨hpos, he⟩, hw, hmul, sub_eq_add_neg,
    Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  simp only [weighted, ArithmeticFunction.coe_mk, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change 2 * ((∏' p : ℕ, base p : ℝ) : ℂ) * (weight n : ℂ) *
      ((2 : ℂ)^(-z) * (n : ℂ)^(-z)) =
    (2 * (2 : ℂ)^(-z)) * ((∏' p : ℕ, base p : ℝ) : ℂ) * ((weight n : ℂ) * (n : ℂ)^(-z))
  ring

private theorem series_expansion {z : ℂ} (hz : 1 < z.re) :
    HasSum (countSeries z) ((2 : ℂ)^(1-z) * (∏' p : ℕ, eulerTerm z p) * riemannZeta z) := by
  let embed : ℕ → ℕ := fun n => 2 * n
  have hinj : Function.Injective embed := fun _ _ h => by dsimp [embed] at h; omega
  have hzero (h : ℕ) (hh : h ∉ Set.range embed) : countSeries z h = 0 := by
    have hne : ¬ Even h := by
      rintro ⟨m, hm⟩
      exact hh ⟨m, by dsimp [embed]; omega⟩
    simp [countSeries, hne]
  apply (hinj.hasSum_iff hzero).mp
  have hsum := (weighted_summable hz).of_norm.hasSum.mul_left
    ((2 : ℂ)^(1-z) * ((∏' p : ℕ, base p : ℝ) : ℂ))
  have hs (n : ℕ) : countSeries z (embed n) =
      ((2 : ℂ)^(1-z) * ((∏' p : ℕ, base p : ℝ) : ℂ)) * weighted hz n := countSeries_double hz n
  simp only [Function.comp_def, hs]
  simpa only [mul_assoc, combined_euler hz] using hsum

end LeeSingularExpansion

theorem GouFixed.series_expansion : (by
  classical
  exact let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ z : ℂ, 1<z.re →
      let rhs := (2:ℂ)^(1-z)*(∏' p : ℕ, if Nat.Prime p ∧ 2<p then
        (1-1/((p:ℂ)-1)^2)*(1+(p:ℂ)^(-z)/((p:ℂ)-2)) else 1)*riemannZeta z
      HasSum (fun h : ℕ => if 0<h ∧ Even h then (S h:ℂ)*(h:ℂ)^(-z) else 0) rhs) := by
  exact fun z hz => LeeSingularExpansion.series_expansion hz
