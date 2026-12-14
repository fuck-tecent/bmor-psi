import Conjectures.Goldbach.RefinedChenCount17693.WangBaseSieve
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseUpperWeights
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Windows
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Progressions
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseExpansion
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Exponents
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseRepair

/- SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from nnzphy, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/PortWangSieveS1BaseCountLowerPremise/Combination.lean
Use the compatible Suzuki lemmas alongside the required Chen G3 proof.
-/


section

/-!
Divisor bounds and the progression identity for the corrected lower sieve.
We use the dyadic block, partition and scale inequalities of logtrusoul's
FouvryIwaniec1983GoldbachUpperBound34over9.UpperBlock (Apache-2.0).
The modulus sum is extended by zero from exponent .54635 to .56.
-/
noncomputable section
namespace WangSieve
open Finset Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError
open FIGold (smallMods largeMods upperT upperSum)
open private FIGold.upper_split_error from Conjectures.Goldbach.RefinedChenCount17693.WangBaseUpperWeights

namespace AP

variable {η : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem tau_bound {w : ArithmeticFunction ℝ} {j J : ℕ} (hj : j ≤ J)
    (h : ∀ d, |w d| ≤ (d.divisors.card : ℝ)^j) (d : ℕ) :
    |w d| ≤ ((J:ℝ)+1) * (d.divisors.card : ℝ)^J := by
  by_cases hd : d = 0
  · subst d
    simp only [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  exact (h d).trans ((pow_le_pow_right₀ hc hj).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

theorem good_bound (h : Seed η N aU) (k d : ℕ) :
    |(aU * largeLower η k N) d| ≤ (d.divisors.card:ℝ)^1 :=
  convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun n => by simpa only [pow_zero] using h.bounded n)
    (fun n => by rw [pow_zero]; exact goodLower_abs_le_one _ _ _ _) d

theorem repair_bound (h : Seed η N aU) (k : ℕ) (i : Fin 4) (d : ℕ) :
    |repairWeight η i k N aU d| ≤ (d.divisors.card:ℝ)^2 := by
  unfold repairWeight
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun n => by simpa only [pow_zero] using h.bounded n) ?_ d
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_
  · intro n
    rw [pow_zero]
    exact marked_bounded (fun _ hp => band_info hp) n
  · intro n
    rw [pow_zero]
    exact rosserArithmeticWeight_abs_le_one _ _ _ _

theorem final_bound (hl : Seed η N aL) (hr : Seed η N aU) (k d : ℕ) :
    |finalWeight η k N aL aU d| ≤ ((6:ℕ)+1:ℝ) * (d.divisors.card:ℝ)^6 := by
  by_cases hd : d = 0
  · subst d
    simp
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  have hm : |mainWeight η k N aL aU d| ≤ 3 * (d.divisors.card:ℝ) :=
    (presievedRosser_abs_bounds _ _ (largeLower η k N) (largeUpper η N)
      hl.bounded hr.bounded (goodLower_abs_le_one _ _ _) (rosserArithmeticWeight_abs_le_one _ _ _) d).1
  rw [finalWeight, sub_apply, arith_sum_apply]
  refine (abs_sub _ _).trans (le_trans (add_le_add hm
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => repair_bound hr k i d)))) ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₂ := pow_le_pow_right₀ hc (by decide : 2 ≤ 6)
  have h₁ := le_self_pow₀ hc (by decide : 6 ≠ 0)
  norm_num
  linarith only [h₁,h₂]

theorem progression (hk : 0 < k) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    let w := finalWeight η k N aL aU
    upperSum N w = (N:ℝ) * oddTotientMass (totalLevel k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (largeMods k N) w (progressionError N)) := by
  let w := finalWeight η k N aL aU
  have hsup : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ totalLevel k := finalWeight_support hk hN hu hl hr
  have hc : ∀ d, w d ≠ 0 → Nat.Coprime N d := fun _ hd => finalWeight_coprime hN hl hr hd
  have hD : totalLevel k ≤ upperT k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num))
  have ht : weightedError (oddModuli (totalLevel k)) w (progressionError N) =
      weightedError (oddModuli (upperT k)) w (progressionError N) := by
    unfold weightedError
    apply sum_subset
    · exact filter_subset_filter Odd (Icc_subset_Icc le_rfl hD)
    · intro d hd hn
      have hz : w d = 0 := by
        by_contra hne
        exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
          (hsup d hne).2⟩, (hsup d hne).1⟩)
      rw [hz,zero_mul]
  dsimp only
  rw [← FIGold.upper_split_error k N _ hc, ← ht]
  exact FIGold.upper_expansion N _ _ hsup

theorem upper_budget (hu : N ≤ 2^k) :
    smallLevel N * upperLevel N ≤ lowCutoff k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(49/100:ℝ) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem high_main (hu : N ≤ 2^k) (hl : Seed η N aL) (hr : Seed η N aU)
    {r : ℕ} (hd : r ∈ largeMods k N) :
    mainWeight η k N aL aU r = (aU * largeLower η k N) r := by
  have ha : Supported (smallLevel N) (aL-aU) := by
    intro n hn
    rw [sub_apply,hl.support n hn,hr.support n hn,sub_zero]
  have hb : Supported (upperLevel N) (largeUpper η N) :=
    rosser_support (fun _ hp => band_info hp) le_rfl
  have hgt : lowCutoff k < r := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  rw [mainWeight,presievedLower,add_apply,
    oddSupport_convolution (upper_budget hu) ha hb r (fun h => hgt.not_ge h.2),add_zero]

theorem dyadic_scale (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) :
    scale k ≤ 4 * base N := by
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg N (α := ℝ))
  refine (FIGold.upper_scale_le hN hl hu).trans ?_
  unfold base
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le

end AP
end WangSieve

end
end

section

/-!
One low-modulus estimate and five high-modulus estimates suffice.
The two sorts of high-modulus coefficients can have different splitting
parameters. The small-prime upper-minus-lower correction requires no
high-modulus estimate at all, by its support.
-/
noncomputable section
namespace WangSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus
open FIGold (largeMods smallMods upperSum)
open WangS1 (WindowHigh FlexSplit)

namespace AP

def Repairs : Prop :=
  ∀ {η : ℝ}, 0 < η → ∃ J : ℕ, 1 ≤ J ∧
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
    (∀ n, |seed n| ≤ 1) → ∀ i : Fin 4,
    FlexSplit J k (↑(repairWeight η i k L seed) : ℕ → ℝ)

variable {η : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem high_identity (hu : N ≤ 2^k) (hl : Seed η N aL) (hr : Seed η N aU) :
    weightedError (largeMods k N) (finalWeight η k N aL aU) (progressionError N) =
      weightedError (largeMods k N) (↑(aU * largeLower η k N) : ℕ → ℝ) (progressionError N) -
        ∑ i, weightedError (largeMods k N) (repairWeight η i k N aU) (progressionError N) := by
  unfold weightedError
  rw [sum_comm (s := univ), ← sum_sub_distrib]
  refine sum_congr rfl (fun d hd => ?_)
  rw [finalWeight,sub_apply,high_main hu hl hr hd,arith_sum_apply,sub_mul,sum_mul]

def budget (k : ℕ) : ℝ := (1/120000000) * scale k

theorem combine (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    {x m u v : ℝ} {w : Fin 4 → ℝ} (h : x = (N:ℝ) * m + (u + (v - ∑ i, w i)))
    (hu' : |u| ≤ budget k) (hv : |v| ≤ budget k) (hw : ∀ i, |w i| ≤ budget k) :
    (N:ℝ) * m - (2/10000000) * base N ≤ x := by
  have hsum : (∑ i, w i) ≤ 4 * budget k := by
    refine (sum_le_sum (s := univ) (fun i _ => (le_abs_self _).trans (hw i))).trans_eq ?_
    simp
  have hu₀ := (abs_le.mp hu').1
  have hv₀ := (abs_le.mp hv).1
  unfold budget at hu₀ hv₀ hsum
  linarith only [dyadic_scale hN hl hu, h, hsum, hu₀, hv₀]

end AP
open AP

theorem distribution_of_split (hgrh : DirichletGRH) (high : WindowHigh)
    (repair : AP.Repairs) : Distribution := by
  intro η hη _
  obtain ⟨J,_,hgood⟩ := WangS1.good_raw_split hη
  obtain ⟨K,_,hfix⟩ := repair hη
  have he : (0:ℝ) < 1/120000000 := by norm_num
  filter_upwards [hgood, hfix, FIGold.low_estimate hgrh 6 _ he,
    high hgrh (J+J+4) _ he, high hgrh (K+K+4) _ he,
    eventually_ge_atTop 200] with k hgood' hfix' hlo hhg hhr hk
  intro N heven hl hu aL aU hl' hr'
  have hN : 2 ≤ N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have ha : ∀ n, smallLevel N < n → aU n = 0 :=
    fun n hn => hr'.support n (fun h => hn.not_ge h.2)
  have hg := hgood' N hN hl hu aU ha hr'.bounded
  have hf := hfix' N hN hl hu aU ha hr'.bounded
  refine AP.combine hN hl hu (w := fun i =>
      weightedError (largeMods k N) (repairWeight η i k N aU) (progressionError N))
    (u := weightedError (smallMods k N) (finalWeight η k N aL aU) (progressionError N))
    (v := weightedError (largeMods k N) (↑(aU * largeLower η k N) : ℕ → ℝ) (progressionError N)) ?_ ?_ ?_ ?_
  · rw [AP.progression (by omega : 0 < k) (by omega : 1 ≤ N) hu hl' hr']
    rw [AP.high_identity hu hl' hr']
  · exact hlo N heven hl hu _ (fun r _ => AP.final_bound hl' hr' k r)
  · exact hhg N heven hl hu _ ⟨(fun r _ => AP.tau_bound (by omega : 1 ≤ J+J+4)
      (AP.good_bound hr' k) r),hg.flex.window hk⟩
  · intro i
    exact hhr N heven hl hu _ ⟨(fun r _ => AP.tau_bound (by omega : 2 ≤ K+K+4)
      (AP.repair_bound hr' k i) r),(hf i).window hk⟩

end WangSieve

end
end

section

/-! Distribution for the corrected lower-sieve coefficients in the full dyadic range. -/
namespace WangSieve
open Goldbach.Dyadic2k.HighModulus

theorem distribution (hgrh : DirichletGRH) : Distribution :=
  distribution_of_split hgrh WangS1.Pay.high (fun {_} hη => WangS1.repair_flex_split hη)

end WangSieve

end
