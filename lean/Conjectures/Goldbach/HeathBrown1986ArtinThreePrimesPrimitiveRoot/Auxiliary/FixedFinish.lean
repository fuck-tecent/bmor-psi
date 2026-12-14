import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedExpansion
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedZero
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedReplace
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedBad
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedMixed
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedPP

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedFinish.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# From the off-diagonal estimate to fixed residue classes

The uncut short sequence supplies a variance bound at moduli enlarged by
120. Its restriction to a single reduced class is used in the second
moment. We charge the stationary contribution and the error terms to one
additional power of the logarithm.

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure Parts 011–012
(Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

def shortBudget (J a : ℕ) : R4Condition := fun H N A =>
  R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J (a+1)) (1/2000000) (fun n => (A n:ℂ))

theorem short_available (h : DirichletGRH) (J a : ℕ) : R4Available (shortBudget J a) := by
  filter_upwards [r4_short_bdh.{0} h 8 (2*J+2) (r4ZeroBudget J (a+1)) (by decide)
    (η := 1/2000000) (by norm_num)] with H hH d P p t j hg g hk
  exact hH (Fin d) P univ t p j hg g (fun i _ => hk i)

theorem artin_variance_bound (h : FixedBound artinRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → shortBudget J a H N A →
      ∀ j : ℕ, j < 120 → Nat.Coprime j 120 →
      ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
      (R:ℝ) ≤ (H:ℝ)^(55/100-r4X H N) →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      artinVariance H M N Q D R (onClass j A) ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1), ht.eventually (r5_replacement J (a+1)),
    ht.eventually artin_zero_sum,hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hz hl
  dsimp only
  intro M N B A hp ha j hj hj' Q D R hs hr ell hℓ
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hf := restricted_physical hp j
  have hu := hb M N B (onClass j A) hf Q D R hs hr ell hℓ
  unfold artinRemainder at hu
  have hm := artin_smooth H M N Q D R (onClass j A) ell
  have hv := he _ _ _ _ _ _ _ _ _ hf hs hℓ
  have h₀ := (artin_zero_main_le H N Q D R ell (fun n => (onClass j A n : ℂ))).trans
    (hz J (a+1) P M N Q D R B A hp hs ell hℓ ha j hj hj')
  have h₁ : r5Integral * M * artinZeroMain H N Q D R ell (fun n => (onClass j A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (artin_split _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht']

theorem fixed_of_remainder (h : FixedBound artinRemainder) : FixedW := by
  intro hgrh J P a
  let b := r4CostPow J+2*a+2
  refine ⟨shortBudget J b,short_available hgrh J b,?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [artin_variance_bound h J P b,ht.eventually (r4_outer_bound J),
    ht.eventually (artin_replacement J a),hlog.eventually_ge_atTop 2] with k hv hc he hl
  dsimp only [FixedWAt]
  intro M N B A hp ha j hj hj' Q D R hs hr γ ell hg hℓ
  have hf := restricted_physical hp j
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ := Real.log_natCast_nonneg (2^k)
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖artinAverage (2^k) M N Q D R B (onClass j A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^a)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (artin_cauchy _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv M N B A hp ha j hj hj' Q D R hs hr ell hℓ)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he P M N Q D R B (onClass j A) γ ell hf hs hg hℓ
  have h₃ := norm_sub_le (artinAverage (2^k) M N Q D R B (onClass j A) γ ell)
    (artinAverage (2^k) M N Q D R B (onClass j A) γ ell -
      artinForm (2^k) Q D R γ ell (r4Rect 1 M N B (onClass j A)))
  rw [sub_sub_cancel] at h₃
  exact h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

theorem fixed_of_good (hj : FixedBound HBFixedSieve.r5GoodCost) : FixedW :=
  fixed_of_remainder (artin_bound_of_four hj artin_bad_bound artin_mixed_bound artin_pp_bound)

end HBFixedSieve
