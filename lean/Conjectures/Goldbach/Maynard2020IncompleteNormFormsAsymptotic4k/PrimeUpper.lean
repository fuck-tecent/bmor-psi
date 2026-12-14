import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SelbergUpper
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PureDiscriminant

namespace MaynardPrimeUpper

open Polynomial Finset Filter NumberField MaynardPureNorm MaynardMaximal MaynardFrozenLocal
  MaynardPrimeSupport MaynardIdealMertens MaynardSelbergUpper
open scoped Classical

theorem finite_exceptions (E : Finset ℕ) (u v : ℕ → ℝ)
    (hE : ∀ p ∈ E, p.Prime) (hu : ∀ p : ℕ, p.Prime → 0 ≤ u p ∧ u p ≤ 1)
    (hv : ∀ p : ℕ, p.Prime → 0 < v p ∧ v p ≤ 1)
    (heq : ∀ p : ℕ, p.Prime → p ∉ E → u p = v p) :
    ∃ B : ℝ, 0 < B ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, u p ≤ B * ∏ p ∈ S, v p := by
  classical
  refine ⟨∏ p ∈ E, (v p)⁻¹, prod_pos (fun p h => inv_pos.mpr (hv p (hE p h)).1), ?_⟩
  intro S hS
  let w := fun p => if p ∈ E then (v p)⁻¹ else 1
  have hrow (p : ℕ) (hp : p ∈ S) : u p ≤ w p * v p := by
    by_cases h : p ∈ E
    · simp only [w, h, ite_true, inv_mul_cancel₀ (hv p (hS p hp)).1.ne']
      exact (hu p (hS p hp)).2
    · rw [heq p (hS p hp) h]; simp [w,h]
  have hprod : ∏ p ∈ S, w p ≤ ∏ p ∈ E, (v p)⁻¹ := by
    rw [show (∏ p ∈ S, w p) = ∏ p ∈ S ∩ E, (v p)⁻¹ from prod_ite_mem S E _]
    apply prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    · intro p hp
      exact inv_nonneg.mpr (hv p (hE p (mem_inter.mp hp).2)).1.le
    · intro p hp _
      exact (one_le_inv₀ (hv p (hE p hp)).1).mpr (hv p (hE p hp)).2
  calc
    _ ≤ ∏ p ∈ S, w p * v p := prod_le_prod₀ (fun p hp => (hu p (hS p hp)).1) hrow
    _ = (∏ p ∈ S, w p) * ∏ p ∈ S, v p := prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (prod_nonneg fun p hp => (hv p (hS p hp)).1.le)

theorem ideal_factor_bounds (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    0 < primeIdealEulerFactor K p ∧ primeIdealEulerFactor K p ≤ 1 := by
  rw [primeIdealEulerFactor_eq]
  have hJ (P : Ideal (𝓞 K)) (h : P ∈ above K p) : 2 ≤ (P.absNorm : ℝ) := by
    have hmem : P ∈ primeUnion K p :=
      mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, le_rfl⟩, hp⟩, h⟩
    exact_mod_cast primeUnion_norm_ge_two K hmem
  have hpos (P : Ideal (𝓞 K)) (h : P ∈ above K p) : 0 < 1 - (P.absNorm:ℝ)⁻¹ := by
    have hgt : (1:ℝ) < P.absNorm := by linarith [hJ P h]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)
  exact ⟨prod_pos hpos, prod_le_one₀ (fun P h => (hpos P h).le)
    (fun P _ => sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg _)))⟩

theorem full_factor_away {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ l : ℕ, l.Prime ∧ l ∣ θ ∧ ¬ l^2 ∣ θ)
    {K : Type*} [Field K] [NumberField K] (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {p : ℕ} (hp : p.Prime) (hgood : ¬p ∣ n*θ) :
    1 - gridDensity n θ n p = primeIdealEulerFactor K p := by
  let : Fact p.Prime := ⟨hp⟩
  let B := MaynardLocalDensity.badVectors n (MaynardPureNorm.purePolynomial n (θ : ZMod p))
  have hc : ((Bᶜ.card : ℕ) : ℝ) + (B.card : ℝ) = (p : ℝ)^n := by
    exact_mod_cast (by simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using B.card_compl_add_card : Bᶜ.card+B.card=p^n)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  calc
    _ = 1 - (B.card : ℝ)/(p:ℝ)^n := by rw [gridDensity, grid_bad_count p hn le_rfl]
    _ = (Bᶜ.card : ℝ)/(p:ℝ)^n := by
      apply (eq_div_iff (pow_ne_zero n hp'.ne')).mpr
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero n hp'.ne'), one_mul]
      linarith
    _ = _ := by
      rw [primeIdealEulerFactor_eq_prod]
      exact MaynardConductor.pure_full_density_away hn hθ e p hgood

theorem local_product_bound {n m θ : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ l : ℕ, l.Prime ∧ l ∣ θ ∧ ¬ l^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∏ p ∈ (Icc 2 X).filter Nat.Prime, (1-gridDensity n θ m p) ≤ C / Real.log (X : ℝ) := by
  let hn' : 0<n := by omega
  let := radicalField hn' hθ
  let := radical_number_field hn' hθ
  let K := RadicalAlgebra n θ
  let e : RationalOrder n θ ≃ₐ[ℚ] K := AlgEquiv.refl
  let E := (n*θ).primeFactors
  let u := fun p => 1 - gridDensity n θ n p
  let v := primeIdealEulerFactor K
  have hE : ∀ p ∈ E, p.Prime := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hu (p : ℕ) (hp : p.Prime) : 0 ≤ u p ∧ u p ≤ 1 := by
    refine ⟨(goodFactor_pos hn' hn' le_rfl hp θ).le, sub_le_self 1 ?_⟩
    unfold gridDensity
    positivity
  have hEq (p : ℕ) (hp : p.Prime) (he : p ∉ E) : u p = v p := by
    apply full_factor_away hn' hθ e hp
    exact fun hd => he (Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.mul_pos hn' hθpos).ne'⟩)
  obtain ⟨B, hB, HB⟩ := finite_exceptions E u v hE hu (fun _ hp => ideal_factor_bounds K hp) hEq
  obtain ⟨D, hD, HD⟩ := grid_product_comparison hn hm hmn θ
  obtain ⟨A, hA, T, HT⟩ := rational_prime_euler_bound K
  refine ⟨D*B*A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T] with X hX
  let S := (Icc 2 X).filter Nat.Prime
  have hpS : ∀ p ∈ S, p.Prime := fun _ h => (mem_filter.mp h).2
  calc
    _ ≤ D * ∏ p ∈ S, u p := HD S hpS
    _ ≤ D * (B * ∏ p ∈ S, v p) := mul_le_mul_of_nonneg_left (HB S hpS) hD.le
    _ ≤ D * (B * (A / Real.log (X : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (HT X hX) hB.le) hD.le
    _ = _ := by ring

theorem prime_count_upper {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ((positivePrimeBox n (n-k) θ N).card:ℝ) ≤ C*(N:ℝ)^(n-k)/Real.log (N:ℝ) :=
  frozen_prime_upper_of_euler (by omega) (local_product_bound (by omega) (by omega) (Nat.sub_le ..) (by omega) hθ)

end MaynardPrimeUpper
