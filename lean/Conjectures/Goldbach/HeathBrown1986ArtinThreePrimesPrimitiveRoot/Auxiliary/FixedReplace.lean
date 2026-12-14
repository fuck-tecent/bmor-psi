import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedRows

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedReplace.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Replacing the rectangular sum by an average over auxiliary primes

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part011
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The residue is one while the physical support and modulus bounds use H.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

private def fixedModuli (H Q D R : ℕ) :=
  artinBand Q ×ˢ artinDs H D ×ˢ r4Rs H R

private theorem fixedModuli_sub (H Q D R : ℕ) :
    fixedModuli H Q D R ⊆ r4Moduli H Q D R :=
  product_subset_product (filter_subset _ _) (product_subset_product
    (filter_subset _ _) (Subset.refl _))

private theorem support_avoid_one {H P M N : ℕ} {B A : ℕ → ℝ}
    (hp : R4Physical H P M N B A) {p : ℕ × ℕ} (hm : p ∈ r4Support H M N) :
    p.1 * p.2 ∈ (Ioc 0 H).erase 1 := by
  obtain ⟨hm₁, hm₂⟩ := mem_product.mp (mem_filter.mp hm).1
  have h₁ := (mem_Ioc.mp (mem_filter.mp hm₁).1).1
  have h₂ := (mem_Ioc.mp hm₂).1
  have hs := hp.short
  have hlt : 1 < p.1 * p.2 :=
    lt_of_lt_of_le (show 1 < p.2 by omega) (Nat.le_mul_of_pos_left _ (by omega))
  exact mem_erase.mpr ⟨hlt.ne', (mem_erase.mp (r4_support_mem hm)).2⟩

private theorem support_sum {H P M N : ℕ} {B A : ℕ → ℝ}
    (hp : R4Physical H P M N B A) (γ ell : ℕ → ℕ → ℂ)
    (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)) :
    (∑ p ∈ r4MN M N, ∑ t ∈ T p, r4Entry 1 B A γ ell p t) =
      ∑ p ∈ r4Support H M N, ∑ t ∈ T p, r4Entry 1 B A γ ell p t := by
  symm
  refine sum_subset (filter_subset _ _) fun p hm hn => sum_eq_zero fun t _ => ?_
  by_cases ha : A p.2 = 0
  · simp [r4Entry,r4Weight,ha]
  have hb : B p.1 = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hm,hp.inside _ _ ha hne⟩)
  simp [r4Entry,r4Weight,hb]

private theorem fixed_form_rows {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    artinForm H Q D R γ ell (r4Rect 1 M N B A) =
      ∑ p ∈ r4Support H M N, ∑ t ∈ fixedModuli H Q D R, r4Entry 1 B A γ ell p t := by
  rw [← support_sum hp γ ell (fun _ => fixedModuli H Q D R), sum_comm]
  simp only [artinForm,r4Rect,fixedModuli,r4MN,sum_product,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum,r3_hbKernel_cast,r4Entry,r4Weight,ablTripleModulus,
    mul_assoc]

private theorem fixed_reorder (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    artinAverage H M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4MN M N,
        ∑ t ∈ (fixedModuli H Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry 1 B A γ ell p t := by
  symm
  unfold artinAverage artinOuter
  rw [sum_product,sum_sigma]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have he₀ := r4_aux_pos he
  simp only [r4Left,artinRight,artinInner,r4MN,fixedModuli,r4MS,sum_filter,sum_product,mul_sum]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hom : Odd m
  case neg => simp [hom]
  simp only [ite_eq_left hom]
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun r _ => ?_
  simp only [r4Entry,r4Weight,ablTripleModulus,mul_ite,mul_zero,sum_ite_eq,
    mem_range,Nat.mod_lt n he₀,ite_true,Complex.ofReal_mul]
  split <;> ring

private theorem fixed_average_eq {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    artinAverage H M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4Support H M N,
        ∑ t ∈ (fixedModuli H Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry 1 B A γ ell p t := by
  rw [fixed_reorder]
  congr 1
  exact sum_congr rfl fun e _ => support_sum hp γ ell
    (fun p => (fixedModuli H Q D R).filter
      (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e))

theorem artin_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖artinAverage H M N Q D R B A γ ell - artinForm H Q D R γ ell (r4Rect 1 M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r4_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh P M N Q D R B A γ ell hp hs hg he
  rw [fixed_form_rows hp,fixed_average_eq hp]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := fixedModuli_sub H Q D R
    have he' := ha 1 H (r4E H) hh hh (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support H M N) (fun _ => fixedModuli H Q D R)
      (fun _ h => support_avoid_one hp h) (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he h₁ (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem artin_cauchy (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    ‖artinAverage H M N Q D R B A γ ell‖^2 ≤
      r4OuterCost H M N Q D B γ * artinVariance H M N Q D R A ell := by
  rw [artinAverage,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,r4OuterCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun w => ‖r4Left B γ w‖)
    (fun w => ‖artinRight H N R A ell w‖)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (artin_outer_sub H M N Q D) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

end HBFixedSieve
