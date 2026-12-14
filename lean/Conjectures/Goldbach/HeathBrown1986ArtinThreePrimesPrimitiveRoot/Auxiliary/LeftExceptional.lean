import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LeftSum
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.ArtinExc

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LeftExceptional.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure
(Apache 2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped UpperHalfPlane
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open R15 R15Gram R13Mass

namespace HBFixedSieve.Left

open R15Spec
open scoped ComplexConjugate

variable {P : ℕ} [NeZero P] {ι : Type} [Fintype ι]
  {g : ι → ℍ → ℂ} {ε : ℤ} {B : ι → ℕ → ℂ} {a : ι → ℝ}
  {J : ℝ} {S : Finset ℕ} {e k : ℕ}

theorem low (P : ℕ) [NeZero P] {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/3) :
    exceptionalMinimum * (P:ℝ)^σ ≤ ‖transform (profile 0 (height P)) (exceptionalK σ)‖ := by
  have hd := height_pos P
  have hP : 1 ≤ (P:ℝ) := by exact_mod_cast NeZero.pos P
  refine positive_transform hd (mul_nonneg exceptionalMinimum_pos.le (by positivity)) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun s => ?_
    have hsq : |σ| ≤ 1 := by rw [abs_of_nonneg hσ]; linarith
    have hp : 0 < height P * Real.exp s := by positivity
    exact continuousAt_const.mul ((R13Mass.realOrderBesselKDerivative_hasDerivAt hsq 0 hp).continuousAt.comp
      (f:=fun x => height P*Real.exp x) (by fun_prop))
  intro s hs
  refine exceptionalK_weight_lower hσ hσ' hP (by positivity) ?_
  have hx := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) small_pos.le).trans small_bound
  rw [height,div_mul_eq_mul_div,← one_div]
  exact div_le_div_of_nonneg_right hx (by positivity)

omit [Fintype ι] in
theorem amp (B : ι → ℕ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (W : ι → ℝ) (j : ι)
    (hW : 0 ≤ W j) :
    ‖amplitude (fun j n => ((W j:ℝ):ℂ) * B j n) S c j‖ =
      W j * ‖amplitude B S c j‖ := by
  have h : amplitude (fun i n => ((W i:ℝ):ℂ) * B i n) S c j =
      (W j:ℂ) * amplitude B S c j := by
    rw [amplitude,amplitude,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg hW]

theorem scaled (hg : maassFamily P g) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1/3)
    (ht : ∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i)))
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    amplitudeSq (fun j n => (((P:ℝ)^(a j):ℝ):ℂ) * B j n) S c ≤
      (exceptionalMinimum^2)⁻¹ * positiveCost P (-ε) (profile 0 (height P)) S c := by
  have hd := height_pos P
  rw [le_inv_mul_iff₀ (pow_pos exceptionalMinimum_pos _),amplitudeSq,mul_sum]
  refine le_trans ?_ ((cost_positive P ε 0 hd hS (fun n => conj (c n))).trans_eq ?_)
  · refine (Finset.sum_le_sum ?_).trans (maass_packet hg ht (profile_smooth 0 hd).continuous
      (mul_pos hd (Real.exp_pos _)) (profile_support 0 hd) hS c)
    intro i _
    rw [amp B S c (fun j => (P:ℝ)^(a j)) i (by positivity),norm_mul,←mul_pow,←mul_assoc]
    rw [mul_comm ‖amplitude B S c i‖]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg exceptionalMinimum_pos.le
      (by positivity)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (low P (ha i).1 (ha i).2) (norm_nonneg _)) 2
  · rw [positive_conj,neg_zero]

theorem band_pos (hJ : 0 < J) : ∀ n ∈ leftBand J, 0 < n := by
  intro n hn
  exact Nat.cast_pos.mp ((show 0 < J/2 by positivity).trans_le ((mem_leftBand hJ).mp hn).1)

theorem short (hg : maassFamily P g) (he : ε ≠ 0)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1/3)
    (ht : ∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i)))
    (hJ : 1 ≤ J) (hj : J ≤ (e:ℝ)) (c : ℕ → ℂ) :
    amplitudeSq (fun j n => (((P:ℝ)^(a j):ℝ):ℂ) * B j n) (leftBand J) c ≤
      (e:ℝ)^2 * (excConst * (1 + J/P) * coeffSq (leftBand J) c) := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have h := exc_general hg he ha ht hJ₀ (band_pos hJ₀)
    (fun _ hn => ((mem_leftBand hJ₀).mp hn).2) c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [amplitudeSq,amplitudeSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let W := max 1 ((P:ℝ)/J)
  have hw : 1 ≤ W := le_max_left _ _
  have hw₀ := zero_lt_one.trans_le hw
  have hP : (P:ℝ) ≤ J*W := (div_le_iff₀' hJ₀).mp (le_max_right _ _)
  have hpow : (P:ℝ)^(a i) ≤ e * W^(a i) := by
    refine (Real.rpow_le_rpow (by positivity) hP (ha i).1).trans ?_
    rw [Real.mul_rpow hJ₀.le hw₀.le]
    have h₁ : J^(a i) ≤ J := Real.rpow_le_self_of_one_le hJ (by linarith [(ha i).2])
    exact mul_le_mul_of_nonneg_right (h₁.trans hj) (by positivity)
  rw [amp B _ c (fun j => (P:ℝ)^(a j)) i (by positivity),
    amp B _ c (fun j => W^(a j)) i (by positivity),←mul_pow,←mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) 2

end HBFixedSieve.Left

namespace HBFixedSieve
open HBFixedSieve.Left
theorem exc_left_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∀ {P : ℕ} [NeZero P] {ι : Type} [Fintype ι] {g : ι → ℍ → ℂ}
      {ε : ℤ} {B : ι → ℕ → ℂ} {a : ι → ℝ},
      maassFamily P g → |ε| = 1 → (∀ i, 0 ≤ a i ∧ a i ≤ 1/3) →
      (∀ i, whittakerTable (g i) ε (B i) (exceptionalK (a i))) →
      ∀ (e i σ : ℕ) [NeZero e] (t : ℤ) (ξ : ℝ), e < P → P ≤ 2^k → i ≤ k →
      amplitudeSq (fun j n => (((P:ℝ)^(a j):ℝ):ℂ) * B j n)
        (leftBand (2^i)) (r16Left e σ t i ξ) ≤
      C * (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) * (e:ℝ)^6 *
        (1+|ξ|)^6 * 2^i * (1+2^i/(P:ℝ)) := by
  obtain ⟨C,_ ,h⟩ := positive_price
  obtain ⟨A,_,hA⟩ := left_cutoff_bound r16_band.continuous r16_band_support
  let C₁ := (exceptionalMinimum^2)⁻¹ * C
  let C₂ := 3 * excConst * A^2
  refine ⟨max 1 (max C₁ C₂),le_max_left _ _,?_⟩
  filter_upwards [eventually_ready] with k hk
  intro P _ ι _ g ε B a hg hε ha ht e i σ _ t ξ hep hp hi
  let J := (2:ℝ)^i
  have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
  have hJ₀ := zero_lt_one.trans_le hJ
  have hj : J ≤ 2^k := pow_le_pow_right₀ (by norm_num) hi
  have he := NeZero.pos e
  have hw : 0 ≤ weight k e P J ξ := le_trans (by positivity) (weight_ge k P he hJ₀.le ξ)
  have hfinal (D : ℝ) (hd : D ≤ max C₁ C₂) :
      D * weight k e P J ξ ≤ max 1 (max C₁ C₂) * (((1+(k:ℝ)) * (r3Tau ((2^k)^128):ℝ))^6) *
        (e:ℝ)^6 * (1+|ξ|)^6 * 2^i * (1+2^i/(P:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (hd.trans (le_max_right 1 _)) hw).trans_eq ?_
    simp only [weight,tau,J,mul_assoc]
  rcases le_total (e:ℝ) J with heJ|heJ
  · refine (scaled hg ha ht (band_pos hJ₀) (r16Left e σ t i ξ)).trans ?_
    refine le_trans ?_ (hfinal C₁ (le_max_left _ _))
    unfold C₁
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h hk he hep hp heJ hj (by rw [abs_neg,hε]) ξ
      (r16Residue e σ t)) (by positivity)
  · have hε' : ε ≠ 0 := fun h => by simp [h] at hε
    refine (short hg hε' ha ht hJ heJ (r16Left e σ t i ξ)).trans ?_
    have hx := excConst_pos
    refine le_trans ?_ (hfinal C₂ (le_max_right _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_ge k P he hJ₀.le ξ)
      (by unfold C₂; positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mass_bound hA hJ ξ (r16Residue e σ t) e) (by positivity)) (sq_nonneg _)).trans_eq ?_
    unfold C₂
    ring

end HBFixedSieve
