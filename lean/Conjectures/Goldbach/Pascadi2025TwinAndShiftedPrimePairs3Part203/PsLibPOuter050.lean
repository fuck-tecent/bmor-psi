import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchDispIntegral
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS1Final

section PsLibPSieve043Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve043
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of BDWeighted.
noncomputable section
namespace DistributionSieve.BD

open Finset Filter
open Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem norm_weighted_sq {ι : Type} (T : Finset ι) (w f : ι → ℂ) :
    ‖∑ t ∈ T, w t*f t‖^2 ≤
      (∑ t ∈ T, ‖w t‖)*(∑ t ∈ T, ‖w t‖*‖f t‖^2) := by
  let e (t : ι) := Real.sqrt ‖w t‖
  have he (t : ι) : e t ^ 2 = ‖w t‖ := Real.sq_sqrt (norm_nonneg _)
  have hs := sum_mul_sq_le_sq_mul_sq T e (fun t => e t * ‖f t‖)
  have ht (t : ι) : e t * (e t * ‖f t‖) = ‖w t‖ * ‖f t‖ := by
    rw [← mul_assoc, ← pow_two, he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  simpa only [ht, mul_pow, he] using hs

theorem variance_sum_le {ι : Type} (T : Finset ι) (I : Finset ℕ) (m : ℕ)
    (w : ι → ℂ) (a : ι → ℕ → ℂ) :
    hbClassVar m I (fun n => ∑ t ∈ T, w t*a t n) ≤
      (∑ t ∈ T, ‖w t‖) * ∑ t ∈ T, ‖w t‖ * hbClassVar m I (a t) := by
  classical
  by_cases hm : 0 < m
  · let : NeZero m := ⟨hm.ne'⟩
    simp only [hbClassVar,dite_eq_left hm]
    let V (t : ι) (u : (ZMod m)ˣ) := ablUnitClassMass I (a t) u
    let U := ablUnitClassMass (s := m) I (fun n => ∑ t ∈ T, w t*a t n)
    have hU (u : (ZMod m)ˣ) : U u = ∑ t ∈ T, w t*V t u := by
      unfold U V ablUnitClassMass
      simp only [← sum_filter,mul_sum]
      rw [sum_comm]
    have hmU : ablClassMean U = ∑ t ∈ T, w t*ablClassMean (V t) := by
      unfold ablClassMean
      simp only [hU, sum_div, ← mul_div_assoc, mul_sum]
      exact sum_comm
    have hdiff (u : (ZMod m)ˣ) :
        U u-ablClassMean U = ∑ t ∈ T, w t*(V t u-ablClassMean (V t)) := by
      simp only [hU,hmU,mul_sub,sum_sub_distrib]
    unfold ablClassVariance
    change (∑ u : (ZMod m)ˣ, ‖U u-ablClassMean U‖^2) ≤ _
    simp_rw [hdiff]
    refine (sum_le_sum (fun u _ => norm_weighted_sq T w (fun t => V t u-ablClassMean (V t)))).trans_eq ?_
    rw [← mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (ZMod m)ˣ)) (t := T)]
    congr 1
    exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
  · simp [hbClassVar,hm]

set_option maxHeartbeats 1000000 in

 
theorem sum_weighted_aux_variance {H N E Q A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 A η a)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (w : ℕ → ℂ) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t * hbMasked t a n)) ≤
        (∑ t ∈ T, ‖w t‖)^2 * ((N:ℝ)^2/Real.log H^A) := by
  let B := ∑ t ∈ T, ‖w t‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  let R (e : ℕ) := S.filter (fun q => q.Coprime e)
  let V (e q t : ℕ) := hbClassVar (q*e) (Ioc N (2*N)) (hbMasked t a)
  have hV (e q t : ℕ) : 0 ≤ V e q t := hbClassVar_nonneg _ _ _
  have hrow (e q : ℕ) :
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t*hbMasked t a n) ≤
      B * ∑ t ∈ T, ‖w t‖*V e q t := by
    have hw := variance_sum_le (T.filter (fun t => t.Coprime e)) (Ioc N (2*N)) (q*e)
      w (fun t => hbMasked t a)
    change _ ≤ (∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖) *
      ∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖*V e q t at hw
    refine hw.trans ?_
    apply mul_le_mul
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        mul_nonneg (norm_nonneg _) (hV e q t))
    · exact sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (hV e q t)
    · exact hB
  refine (sum_le_sum (fun e _ => sum_le_sum fun q _ => hrow e q)).trans ?_
  have heq :
      (∑ e ∈ auxModuli E, ∑ q ∈ R e, B * ∑ t ∈ T, ‖w t‖ * V e q t) =
        B * ∑ t ∈ T, ‖w t‖ * ∑ e ∈ auxModuli E, ∑ q ∈ R e, V e q t := by
    simp only [← mul_sum]
    congr 1
    have hflip (e : ℕ) :
        (∑ q ∈ R e, ∑ t ∈ T, ‖w t‖ * V e q t) =
        ∑ t ∈ T, ∑ q ∈ R e, ‖w t‖ * V e q t := sum_comm
    simp_rw [hflip]
    rw [sum_comm (s := auxModuli E) (t := T)]
    simp only [← mul_sum]
  rw [heq]
  calc
    _ ≤ B * ∑ t ∈ T, ‖w t‖*((N:ℝ)^2/Real.log H^A) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) hB
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact sum_aux_variance hE hQ S hS hgeom hBDH (mem_Ioc.mp (hT ht)).1 (mem_Ioc.mp (hT ht)).2
    _ = _ := by
      rw [← sum_mul]
      dsimp [B]
      ring

theorem divisor_reciprocal_budget {H J : ℕ} (hH : 0 < H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ t ∈ T, ‖β t/(t:ℂ)‖) ≤ (1+Real.log H)^(2^J) := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ ∑ t ∈ T, (fouvryTau (2^J) t : ℝ)/(t:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (hβ t ht).trans (by
        rw [← fouvryTau_two]
        exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp (hT ht)).1.ne')
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans (by
      simpa only [Nat.floor_natCast] using sum_fouvryTau_div_le_real (2^J) hH')

 
theorem sum_divisor_aux_variance {H N E Q A J : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hH : 0 < H) (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q) (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 (A+2*2^J+1) η a)
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), β t/(t:ℂ) * hbMasked t a n)) ≤
      (N:ℝ)^2 / Real.log H^A := by
  have hl : 1 ≤ Real.log H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlog
  have hbase := divisor_reciprocal_budget hH T hT β hβ
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log H)
    (by linarith : 1+Real.log H ≤ 2*Real.log H) (2^J)
  have hL₁ : 0 ≤ ∑ t ∈ T, ‖β t/(t:ℂ)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsq := pow_le_pow_left₀ hL₁ (hbase.trans hp) 2
  rw [← pow_mul, Nat.mul_comm (2^J) 2, mul_pow] at hsq
  have hsq' := hsq.trans (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ Real.log H^(2*2^J : ℕ)))
  refine (sum_weighted_aux_variance hE hQ S hS hgeom hBDH T hT (fun t => β t/(t:ℂ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hsq' (by positivity)).trans_eq ?_
  simp only [pow_add, pow_one]
  field_simp [show Real.log H ≠ 0 by linarith]

end DistributionSieve.BD
end

end PsLibPSieve043Scope

section PsLibPZero035Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero035
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ZeroCompare.
noncomputable section
open Finset SwitchSqrt TwinSwitch.ETwo TwinSwitch.Disp
open Goldbach.Dyadic2k.HighModulus
open scoped Classical ComplexConjugate

namespace Pascal.Zero

def goodZero (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (fun q t u _ _ => jointZero M q t u)

theorem full_sub_mean {q : ℕ} (hq : 0 < q) (M N : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) :
    fullZero M N T β F q - mean M N T β F q =
      ((M:ℂ)/q*bumpHat 0)*r4ZeroPair q 1 (Ioc N (2*N)) (link T β F) := by
  rw [DistributionSieve.BD.zeroPair_sub hq (by decide : 0 < (1:ℕ))]
  simp only [mul_one,Nat.mod_one,true_and,range_one,sum_singleton,filter_true,
    Complex.star_def]
  simp only [fullZero,mean,expected,mul_sub,mul_assoc]

theorem full_sub_mean_le {q : ℕ} (hq : 0 < q) (M N : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) :
    (fullZero M N T β F q - mean M N T β F q).re ≤
      (2*(M:ℝ)/q) * hbClassVar q (Ioc N (2*N)) (link T β F) := by
  obtain ⟨b,hb₁,hb₂,hb⟩ := bumpHat_zero_real
  have hb₀ : 0 ≤ b := by linarith
  have hV := DistributionSieve.BD.hbClassVar_nonneg q (Ioc N (2*N)) (link T β F)
  have hpair := r4_zero_pair_le hq (by decide : 0 < (1:ℕ)) (Nat.coprime_one_right q)
    (Ioc N (2*N)) (link T β F)
  rw [mul_one] at hpair
  rw [full_sub_mean hq,hb]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine (mul_le_mul_of_nonneg_left hpair (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hV
  calc
    _ ≤ (M:ℝ)/q*2 := mul_le_mul_of_nonneg_left hb₂ (by positivity)
    _ = _ := by ring

open DistributionSieve.High.Zero in
theorem full_expand (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    fullZero M N T β F q = ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      ∑ t ∈ T, ∑ u ∈ T, atom false M q 1 β F i j t u := by
  unfold fullZero Pascal.link
  simp only [sum_filter,map_sum,sum_mul,mul_sum,if_sum]
  have hswap (i j : ℕ) : (∑ t ∈ T,∑ u ∈ T,atom false M q 1 β F i j t u) =
      ∑ t ∈ T,∑ u ∈ T,atom false M q 1 β F i j u t := sum_comm
  simp_rw [hswap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun u _ => ?_
  have hc : (M:ℂ)/q * bumpHat 0 *
      (β u/(u:ℂ)*(F i:ℂ)*conj (β t/(t:ℂ)*(F j:ℂ))) =
      DistributionSieve.High.Zero.coeff M q β F i j u t := by simp [DistributionSieve.High.Zero.coeff,jointZero]; ring
  simp only [atom,related,mul_one,Nat.ModEq,Bool.false_eq_true,false_implies,and_true,
    ite_and,mul_ite,mul_zero,apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul,hc]
  split_ifs <;> rfl

open DistributionSieve.High.Zero in
theorem good_expand {N : ℕ} (hN : 0 < N) (M : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) (hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t) :
    goodZero M N T β F q = ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      ∑ t ∈ T, ∑ u ∈ T, atom true M q 1 β F i j t u := by
  unfold goodZero weightedPairs
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have hi' : 1 < i := lt_of_le_of_lt hN (mem_Ioc.mp hi).1
  have hcond : pairCond q i j ↔ related (q*1) false i j ∧ i.Coprime j := by
    simpa [Nat.mod_one] using good_iff (i:=i) (j:=j) (Nat.coprime_one_right q) hi'
  simp only [hcond,mul_sum,if_sum]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  by_cases hbt : β t = 0
  · simp [atom,DistributionSieve.High.Zero.coeff,hbt]
  by_cases hbu : β u = 0
  · simp [atom,DistributionSieve.High.Zero.coeff,hbu]
  simp only [atom,DistributionSieve.High.Zero.coeff,modCond,forall_const,mul_ite,mul_zero,
    hOdd t ht hbt,hOdd u hu hbu,true_and]
  split_ifs <;> first | rfl | tauto

open DistributionSieve.High.Zero in
theorem trim_le {N : ℕ} (hN : 0 < N) (M : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) (hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t) :
    ‖fullZero M N T β F q - goodZero M N T β F q‖ ≤
    2*M/q * (rowMass (Ioc N (2*N)) (left F) q true * rowMass T (right β) 1 false +
      rowMass (Ioc N (2*N)) (left F) q false * rowMass T (right β) 1 true) := by
  rw [full_expand,good_expand hN M T β F q hOdd]
  simp only [← sum_sub_distrib,rowMass,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  simpa only [mul_one,pair] using atom_bound M q 1 β F i j t u

end Pascal.Zero
end

end PsLibPZero035Scope

section PsLibPPoisson036Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson036
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PoissonDefs.
namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

def mainPhase (a q t u i j : ℕ) (h : ℤ) : ℂ :=
  phaseInv (j*t) (i*u) ((a:ℤ)*h*compDiv q i j)

def smallPhase (a q t u i : ℕ) (h : ℤ) : ℂ :=
  eC ((a:ℝ)*h/((q:ℝ)*t*u*i))

def freqTerm (a M q t u i j : ℕ) (h : ℤ) : ℂ :=
  bumpHat ((h:ℝ)*M/((q:ℝ)*t*u)) * mainPhase a q t u i j h

def fullKernel (a M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q t u i j : ℕ) : ℂ :=
  ∑ h ∈ freq,
    cut h * freqTerm a M q t u i j h * smallPhase a q t u i h / ((q:ℂ)*t*u)

def cutJointNZ (a M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q t u i j : ℕ) : ℂ :=
  ∑ h ∈ freq, cut h * bumpHat ((h:ℝ)*M/((q:ℝ)*t*u)) /
    ((q:ℂ)*t*u) * phaseInv (j*t) (i*u) ((a:ℤ)*h*compDiv q i j)

def kernel (a M H q t u i j : ℕ) : ℂ :=
  cutJointNZ a M (freqs (2*H)) (cutoffWeight H) q t u i j

def rawNonzero (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (kernel a M H)

def orientedRaw (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (fun q t u i j => if j < i then kernel a M H q t u i j else 0)

def residual (a M H q t u i j : ℕ) : ℂ :=
  pairCount a M q t u i j - (jointZero M q t u + (M:ℂ)*kernel a M H q t u i j)

end

end Pascal.Poisson

end PsLibPPoisson036Scope

section PsLibPZero044Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero044
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ZeroAggregate, ZeroTrim.
section SourceZeroAggregate

noncomputable section
open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Zero

private theorem link_eq (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (n : ℕ) :
    Pascal.link T β F n =
      ∑ t ∈ T, β t/(t:ℂ)*hbMasked t (fun i => (F i:ℂ)) n := rfl

private theorem variance_row_le {J N q : ℕ} (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
    hbClassVar q (Ioc N (2*N)) (Pascal.link T β F) ≤
      (∑ t ∈ T,w t) * ∑ t ∈ T,w t*hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ))) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let V := fun t : ℕ => hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ)))
  have hu (t : ℕ) (ht : t ∈ T) : ‖β t/(t:ℂ)‖ ≤ w t := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hβ t ht) (Nat.cast_nonneg t)
  change hbClassVar q (Ioc N (2*N)) (Pascal.link T β F) ≤ _
  rw [show Pascal.link T β F =
    (fun n => ∑ t ∈ T, β t/(t:ℂ)*hbMasked t (fun i => (F i:ℂ)) n) from funext (link_eq T β F)]
  refine (DistributionSieve.BD.variance_sum_le T (Ioc N (2*N)) q (fun t => β t/(t:ℂ))
    (fun t => hbMasked t (fun i => (F i:ℂ)))).trans ?_
  change (∑ t ∈ T, ‖β t/(t:ℂ)‖)*(∑ t ∈ T, ‖β t/(t:ℂ)‖*V t) ≤ _
  exact mul_le_mul (sum_le_sum hu)
    (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hu t ht) (DistributionSieve.BD.hbClassVar_nonneg ..))
    (sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (DistributionSieve.BD.hbClassVar_nonneg ..))
    (sum_nonneg fun t _ => by positivity)

private theorem grouped_bound {ι : Type} [DecidableEq ι] {H N Q A J B : ℕ} {η : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hQ : 0 < Q) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hgeom : (Q:ℝ)*(H:ℝ)^η ≤ N) (F : ℕ → ℝ)
    (hBDH : R4BDHAt H N 2 B A η (fun n => (F n:ℂ)))
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ι → ℕ → ℂ)
    (hβ : ∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) :
    let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
    (∑ b ∈ I,∑ q ∈ mods b,hbClassVar q (Ioc N (2*N)) (Pascal.link T (β b) F)) ≤
      (∑ t ∈ T,w t)^2 * ((N:ℝ)^2/(log H)^A) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let W := ∑ t ∈ T,w t
  let V (q t : ℕ) := hbClassVar q (Ioc N (2*N)) (hbMasked t (fun i => (F i:ℂ)))
  change _ ≤ W^2 * ((N:ℝ)^2/(log H)^A)
  have hW₀ : 0 ≤ W := sum_nonneg fun t _ => by positivity
  have hV (q t : ℕ) : 0 ≤ V q t := DistributionSieve.BD.hbClassVar_nonneg _ _ _
  have hmerge (t : ℕ) (ht : t ∈ T) :
      (∑ b ∈ I,∑ q ∈ mods b,V q t) ≤ (N:ℝ)^2/(log H)^A := by
    calc
      _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q),if q ∈ mods b then V q t else 0 := by
        apply sum_congr rfl
        intro b hb
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
      _ = ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ)*V q t := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ Icc Q (2*Q), (q.divisors.card:ℝ)^B*V q t :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hmult q hq) (hV q t)
      _ ≤ _ := hBDH Q t hQ hgeom (mem_Ioc.mp (hT ht)).1 (mem_Ioc.mp (hT ht)).2 _
        (fun q hq => mem_Icc.mp hq)
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b,W*∑ t ∈ T,w t*V q t :=
      sum_le_sum fun b hb => sum_le_sum fun q _ => variance_row_le T (β b) F (hβ b hb)
    _ = W * ∑ t ∈ T,w t * ∑ b ∈ I,∑ q ∈ mods b,V q t := by
      have hswap (b : ι) :
          (∑ q ∈ mods b,∑ t ∈ T,w t*V q t) =
            ∑ t ∈ T,∑ q ∈ mods b,w t*V q t := sum_comm
      simp only [← mul_sum]
      congr 1
      simp_rw [hswap]
      rw [sum_comm (s:=I) (t:=T)]
      simp only [← mul_sum]
    _ ≤ W*∑ t ∈ T,w t*((N:ℝ)^2/(log H)^A) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_left (hmerge t ht) (by positivity)) hW₀
    _ = _ := by rw [← sum_mul,pow_two]; dsimp [W]; ring

theorem sum_full_mean_le {ι : Type} [DecidableEq ι] {H M N Q A J B : ℕ} {η : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hH : 0 < H) (hQ : 0 < Q) (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hgeom : (Q:ℝ)*(H:ℝ)^η ≤ N) (F : ℕ → ℝ)
    (hBDH : R4BDHAt H N 2 B (A+2*2^J+1) η (fun n => (F n:ℂ)))
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ι → ℕ → ℂ)
    (hβ : ∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ b ∈ I,∑ q ∈ mods b,(fullZero M N T (β b) F q - mean M N T (β b) F q).re) ≤
      (2*(M:ℝ)/Q)*((N:ℝ)^2/(log H)^A) := by
  let w := fun t : ℕ => (t.divisors.card:ℝ)^J / t
  let W := ∑ t ∈ T,w t
  have hW₀ : 0 ≤ W := sum_nonneg fun t _ => by positivity
  have hl : 1 ≤ log H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlog
  have hw : W ≤ (1+log H)^(2^J) := by
    have he : ∀ t : ℕ, w t = ‖(((t.divisors.card:ℝ)^J:ℝ):ℂ)/(t:ℂ)‖ := by
      intro t
      rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (t.divisors.card:ℝ)^J)]
    simp_rw [W,he]
    apply DistributionSieve.BD.divisor_reciprocal_budget hH T hT
    intro t _
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (t.divisors.card:ℝ)^J)]
  have hh := (pow_le_pow_left₀ hW₀ (hw.trans (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+log H ≤ 2*log H) (2^J))) 2)
  rw [← pow_mul,Nat.mul_comm (2^J) 2,mul_pow] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hlog (by positivity :
    0 ≤ log H^(2*2^J:ℕ)))
  have hbd := grouped_bound I mods hQ hW hmult hgeom F hBDH T hT β hβ
  change _ ≤ W^2*((N:ℝ)^2/(log H)^(A+2*2^J+1)) at hbd
  have hrows : (∑ b ∈ I,∑ q ∈ mods b,
      (fullZero M N T (β b) F q - mean M N T (β b) F q).re) ≤
        (2*(M:ℝ)/Q)*∑ b ∈ I,∑ q ∈ mods b,hbClassVar q (Ioc N (2*N)) (Pascal.link T (β b) F) := by
    simp only [mul_sum]
    refine sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
    have hq' := (mem_Icc.mp (hW b hb hq)).1
    have hf : (2*(M:ℝ)/q) ≤ 2*(M:ℝ)/Q := div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr hQ) (Nat.cast_le.mpr hq')
    exact (full_sub_mean_le (hQ.trans_le hq') M N T (β b) F).trans
      (mul_le_mul_of_nonneg_right hf (DistributionSieve.BD.hbClassVar_nonneg ..))
  refine hrows.trans (mul_le_mul_of_nonneg_left (hbd.trans ?_) (by positivity))
  refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
  simp only [pow_add,pow_one]
  field_simp [show log H ≠ 0 by linarith]

end Pascal.Zero
end

end SourceZeroAggregate

section SourceZeroTrim

noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

def shortLogCost : ℕ := 12 + logCost 6

theorem left_energy_six {H N K : ℕ} {F : ℕ → ℝ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hN : 0 < N) (hNH : N ≤ H) (hF : Pascal.ShortWeight H N K F) :
    energy (Ioc N (2*N)) (left F) ≤ 2*N * log H ^ shortLogCost := by
  have hs : Ioc N (2*N) ⊆ Icc 1 (2*N) := fun i hi =>
    mem_Icc.mpr ⟨(show 1 ≤ N from hN).trans (mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  have h := energy_estimate (f := left F) 6 (log H ^ 6) hH hl (by omega : 0 < 2*N)
    (by nlinarith) hs (fun i hi => ⟨left_nonneg _ _,by rw [← mul_pow]; exact hF.size i hi⟩)
  refine h.trans_eq ?_
  rw [shortLogCost,pow_add]
  push_cast
  ring

private theorem right_energy_general {H D J : ℕ} {T : Finset ℕ} {β : ℕ → ℂ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hD : 0 < D) (hDH : D ≤ H*H)
    (hT : T ⊆ Icc D (4*D)) (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    energy T (right β) ≤ 4 * log H ^ logCost J / D := by
  have h := energy_estimate (I:=T) (f:=right β) J (1/(D:ℝ))
    hH hl (by omega : 0 < 4*D) (by omega)
    (fun t ht => mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2⟩)
    (fun t ht => ⟨right_nonneg _ _,by
      rw [one_div,inv_mul_eq_div]
      exact div_le_div₀ (by positivity) (hβ t ht)
        (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr (mem_Icc.mp (hT ht)).1)⟩)
  refine h.trans_eq ?_
  push_cast
  field_simp

theorem trim_row_le {H M N D q J K L : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hN : 0 < N) (hNH : N ≤ H)
    (hD : 0 < D) (hDH : D ≤ H*H) (hq : 0 < q) (hQL : (q:ℝ)*log H^L ≤ N)
    (hL : 0 < L) (hK : L ≤ K) (hT : T ⊆ Icc D (4*D))
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J)
    (hβR : ∀ t ∈ T, β t ≠ 0 → Pascal.RoughAt (log H^K) t)
    (hF : Pascal.ShortWeight H N K F) :
    ‖fullZero M N T β F q - goodZero M N T β F q‖ ≤
      1024*(M:ℝ)*(N:ℝ)^2*log H^(shortLogCost+logCost J)/((q:ℝ)^2*log H^L) := by
  have hlog : 1 ≤ log H := by linarith
  have hw : 0 < log H^L := by positivity
  have hw1 := one_le_pow₀ hlog (n:=L)
  have hwK := pow_le_pow_right₀ hlog hK
  have hI (i : ℕ) (hi : i ∈ Ioc N (2*N)) : 0 < i ∧ i ≤ 2*N :=
    ⟨hN.trans (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
  have hJ (t : ℕ) (ht : t ∈ T) : 0 < t ∧ t ≤ 4*D :=
    ⟨hD.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2⟩
  have hdn : (q:ℝ)*log H^L ≤ (↑(2*N:ℕ):ℝ) :=
    hQL.trans (Nat.cast_le.mpr (by omega))
  have hdn' : q ≤ 2*N :=
    Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) hw1).trans hdn)
  have hleft : ∀ i ∈ Ioc N (2*N), left F i ≠ 0 → DistributionSieve.High.RoughAt (log H^L) i := by
    intro i hi hv p hp hd
    exact hwK.trans (hF.rough i hi (fun h => hv (by simp [left,h])) p hp hd)
  have hright : ∀ t ∈ T, right β t ≠ 0 → DistributionSieve.High.RoughAt (log H^L) t := by
    intro t ht hv p hp hd
    exact hwK.trans (hβR t ht (fun h => hv (by simp [right,h])) p hp hd)
  have hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t := by
    intro t ht hn
    by_contra he
    have hd : 2 ∣ t := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
    have hh : log H^K ≤ (2:ℝ) := hβR t ht hn 2 Nat.prime_two hd
    have hh' : log H ≤ log H^K := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog (show 1 ≤ K by omega)
    linarith
  have he₁ := left_energy_six hH hl hN hNH hF
  have he₂ := right_energy_general hH hl hD hDH hT hβ
  have h₁ := (mass_bad hq hw (Or.inl hdn) hI hleft).trans
    (mul_le_mul_of_nonneg_right he₁ (by positivity))
  have h₂ := (mass_all (Nat.zero_lt_one) (by omega : 1 ≤ 4*D) hJ).trans
    (mul_le_mul_of_nonneg_right he₂ (by positivity))
  have h₃ := (mass_all hq hdn' hI).trans
    (mul_le_mul_of_nonneg_right he₁ (by positivity))
  have h₄ := (mass_bad Nat.zero_lt_one hw (Or.inr rfl) hJ hright).trans
    (mul_le_mul_of_nonneg_right he₂ (by positivity))
  refine (trim_le hN M T β F q hOdd).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul h₁ h₂ (rowMass_nonneg _ _ (right_nonneg β)) (by positivity))
    (mul_le_mul h₃ h₄ (rowMass_nonneg _ _ (right_nonneg β)) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add]
  push_cast
  field_simp
  ring

end Pascal.Zero
end

end SourceZeroTrim

end PsLibPZero044Scope

section PsLibPOuter037Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer037
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of OuterDefs, OuterKernel, OuterRelabel, OuterColumns, OuterOpen, OuterExact, OuterNorm.
section SourceOuterDefs

/-! Complementary-factor labels and the unseparated positive orientation.
Adapted from the DistributionSwitch DispFourier labels and raw sum, Apache-2.0. -/

open Finset SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

structure DispLabel where
  q : ℕ
  f : ℕ
  i : ℕ
  r₁ : ℕ
  r₂ : ℕ
  s₂ : ℕ
  deriving DecidableEq

namespace DispLabel

def j (a : DispLabel) : ℕ := a.i - a.f*a.q

def b (a : DispLabel) : ℕ := a.j*a.r₁

def c (a : DispLabel) : ℕ := a.i*a.r₂*a.s₂

def key (a : DispLabel) : ℕ × ℕ × ℕ := (a.f,a.b,a.c)

private def tupleEmbedding : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ DispLabel where
  toFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩
  inj' := by
    rintro ⟨q,f,i,r₁,r₂,s₂⟩ ⟨q',f',i',r₁',r₂',s₂'⟩ h
    simpa only [DispLabel.mk.injEq, Prod.mk.injEq] using h

def window (N Q R S : ℕ) : Finset DispLabel :=
  let P := Icc Q (2*Q) ×ˢ
    (Icc 1 (2*N/Q) ×ˢ (Icc N (2*N) ×ˢ (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))
  (P.map tupleEmbedding).filter (fun a => N ≤ a.j)

lemma mem_window {N Q R S : ℕ} {a : DispLabel} :
    a ∈ window N Q R S ↔ a.q ∈ Icc Q (2*Q) ∧
      a.f ∈ Icc 1 (2*N/Q) ∧ a.i ∈ Icc N (2*N) ∧
      a.r₁ ∈ Icc R (2*R) ∧ a.r₂ ∈ Icc R (2*R) ∧
      a.s₂ ∈ Icc S (2*S) ∧ N ≤ a.j := by
  rcases a with ⟨q,f,i,r₁,r₂,s₂⟩
  simp only [window, mem_filter, mem_map, mem_product]
  constructor
  · rintro ⟨⟨⟨q',f',i',r₁',r₂',s₂'⟩,h,h'⟩,hj⟩
    change DispLabel.mk q' f' i' r₁' r₂' s₂' = _ at h'
    cases h'
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,hj⟩
  · rintro ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩
    refine ⟨⟨(q,f,i,r₁,r₂,s₂),?_,rfl⟩,hj⟩
    simpa only [mem_product] using And.intro hq (And.intro hf (And.intro hi (And.intro hr₁ (And.intro hr₂ hs₂))))

abbrev keyWindow := DistributionSwitch.DispLabel.keyWindow

end DispLabel

noncomputable section

def origWeight (N : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (a : DispLabel) : ℂ :=
  if a.i ∈ Ioc N (2*N) ∧ a.j ∈ Ioc N (2*N) ∧ Odd a.b ∧ Odd a.c then
    γ a.q * (F a.i:ℂ) * (F a.j:ℂ) * ρ a.r₁ * conj (ρ a.r₂) * conj (σ a.s₂)
  else 0

def localModulus (a : DispLabel) (s₁ : ℕ) : ℝ :=
  (a.q:ℝ)*a.r₁*s₁*a.r₂*a.s₂

def poissonCell (M : ℕ) (a : DispLabel) (s₁ : ℕ) (h : ℤ) : ℂ :=
  let D := localModulus a s₁
  bumpHat ((h:ℝ)*M/D) / (D:ℂ)

def wordRaw (a₀ M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ a ∈ DispLabel.window N Q R S,
    if a.b.Coprime a.c then origWeight N γ ρ σ F a *
      ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
        σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
          phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f)
      else 0
    else 0

lemma odd_of_origWeight {N : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {a : DispLabel}
    (h : origWeight N γ ρ σ F a ≠ 0) : Odd a.b ∧ Odd a.c := by
  unfold origWeight at h
  split at h
  · exact (by assumption : a.i ∈ Ioc N (2*N) ∧ a.j ∈ Ioc N (2*N) ∧ Odd a.b ∧ Odd a.c).2.2
  · contradiction

end
end Pascal.Outer

end SourceOuterDefs

section SourceOuterKernel

/-! Replace the complementary factor by its label inside the inverse phase.
Adapted from the DistributionSwitch DispFourier label computation, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma compDiv_label {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S) :
    compDiv a.q a.i a.j = (a.f:ℤ) := by
  obtain ⟨hq,_,_,_,_,_,hj⟩ := DispLabel.mem_window.mp ha
  have hq' : 0 < a.q := hQ.trans_le (mem_Icc.mp hq).1
  have hx : a.i-a.j = a.f*a.q := by
    unfold DispLabel.j at hj ⊢
    omega
  have hji : a.j ≤ a.i := Nat.sub_le _ _
  rw [compDiv,← Int.ofNat_sub hji,hx,Nat.cast_mul]
  exact Int.mul_ediv_cancel _ (by positivity)

lemma cutJointNZ_label {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (a₀ M s₁ : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    Poisson.cutJointNZ a₀ M freq cut a.q (a.r₁*s₁) (a.r₂*a.s₂) a.i a.j =
      ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
        phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f) := by
  refine sum_congr rfl fun h _ => ?_
  simp only [poissonCell,localModulus,compDiv_label hN hQ ha,
    DispLabel.b,DispLabel.c,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  ring

lemma origWeight_apply {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (hi : a.i ∈ Ioc N (2*N)) (hj : a.j ∈ Ioc N (2*N)) (γ : ℕ → ℂ) :
    origWeight N γ ρ σ F a =
      γ a.q * (F a.i:ℂ) * (F a.j:ℂ) * ρ a.r₁ * conj (ρ a.r₂) * conj (σ a.s₂) := by
  obtain ⟨_,_,_,hr₁,hr₂,hs₂,_⟩ := DispLabel.mem_window.mp ha
  by_cases h₁ : F a.i = 0
  · simp [origWeight,h₁]
  by_cases h₂ : F a.j = 0
  · simp [origWeight,h₂]
  by_cases h₃ : ρ a.r₁ = 0
  · simp [origWeight,h₃]
  by_cases h₄ : ρ a.r₂ = 0
  · simp [origWeight,h₄]
  by_cases h₅ : σ a.s₂ = 0
  · simp [origWeight,h₅]
  have hb : Odd a.b := (hF _ hj h₂).mul (hρ _ hr₁ h₃)
  have hc : Odd a.c := ((hF _ hi h₁).mul (hρ _ hr₂ h₄)).mul (hσ _ hs₂ h₅)
  exact ite_eq_left ⟨hi,hj,hb,hc⟩

end Pascal.Outer
end

end SourceOuterKernel

section SourceOuterRelabel

/-! Adapted from the DistributionSwitch DispFourier complementary-factor argument, Apache-2.0. -/

open Finset
open scoped Classical
namespace Pascal.Outer.DispLabel

private def pairWindow (N Q R S : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc Q (2*Q) ×ˢ (Icc N (2*N) ×ˢ (Icc N (2*N) ×ˢ
    (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))).filter
    (fun v => v.2.2.1 < v.2.1 ∧ v.2.1 ≡ v.2.2.1 [MOD v.1])

private def labelOfPair (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : DispLabel :=
  ⟨v.1,(v.2.1-v.2.2.1)/v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩

private def pairOfLabel (a : DispLabel) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (a.q,a.i,a.j,a.r₁,a.r₂,a.s₂)

private lemma labelOfPair_mem {N Q R S : ℕ} (hQ : 0 < Q)
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    labelOfPair v ∈ window N Q R S := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  simp only [pairWindow, mem_filter, mem_product] at hv
  obtain ⟨⟨hq,hi,hj,hr₁,hr₂,hs₂⟩,hji,hmod⟩ := hv
  have hq' : Q ≤ 2*q := (mem_Icc.mp hq).1.trans (by omega)
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  have hf : 1 ≤ (i-j)/q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,zero_mul] at he
    omega
  have hf' : (i-j)/q ≤ 2*N/Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    calc
      _ ≤ (i-j)/q*(2*q) := Nat.mul_le_mul_left _ hq'
      _ = 2*(i-j) := by rw [show (i-j)/q*(2*q) = 2*(((i-j)/q)*q) by ring, he]
      _ ≤ 2*N := by
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).1
        omega
  exact mem_window.mpr ⟨hq,mem_Icc.mpr ⟨hf,hf'⟩,hi,hr₁,hr₂,hs₂,
    by simpa only [labelOfPair,DispLabel.j,hj'] using (mem_Icc.mp hj).1⟩

private lemma pairOfLabel_mem {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q) {a : DispLabel}
    (ha : a ∈ window N Q R S) : pairOfLabel a ∈ pairWindow N Q R S := by
  obtain ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  have hq₀ : 0 < a.q := hQ.trans_le (mem_Icc.mp hq).1
  have hf₀ : 0 < a.f := (mem_Icc.mp hf).1
  have hp := Nat.mul_pos hf₀ hq₀
  have ha' : a.j < a.i := by
    unfold j at hj ⊢
    omega
  have hj' : a.j ∈ Icc N (2*N) :=
    mem_Icc.mpr ⟨hj, (Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
  have hmod : a.i ≡ a.j [MOD a.q] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' ha'.le).mpr
    exact ⟨a.f, by unfold j at hj ⊢; rw [Nat.mul_comm a.q]; omega⟩
  simp only [pairWindow,pairOfLabel,mem_filter,mem_product]
  exact ⟨⟨hq,hi,hj',hr₁,hr₂,hs₂⟩,ha',hmod⟩

private lemma pairOfLabel_labelOfPair {N Q R S : ℕ}
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    pairOfLabel (labelOfPair v) = v := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  obtain ⟨hji,hmod⟩ := (mem_filter.mp hv).2
  change j < i at hji
  change i ≡ j [MOD q] at hmod
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  simp only [pairOfLabel,labelOfPair,DispLabel.j,hj']

private lemma labelOfPair_pairOfLabel {N Q R S : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q) {a : DispLabel}
    (ha : a ∈ window N Q R S) : labelOfPair (pairOfLabel a) = a := by
  have ha' := mem_window.mp ha
  have hq : 0 < a.q := hQ.trans_le (mem_Icc.mp ha'.1).1
  have hj : 0 < a.j := hN.trans ha'.2.2.2.2.2.2
  have hh : a.i-a.j = a.f*a.q := by
    unfold j at hj ⊢
    omega
  simp only [labelOfPair,pairOfLabel,hh,Nat.mul_div_cancel _ hq]

 
theorem sum_positive_eq {A : Type*} [AddCommMonoid A] {N Q R S : ℕ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A) :
    (∑ q ∈ Icc Q (2*Q), ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
      if j < i ∧ i ≡ j [MOD q] then
        ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), G q i j r₁ r₂ s₂
      else 0) =
    ∑ a ∈ window N Q R S, G a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  calc
    _ = ∑ v ∈ pairWindow N Q R S,
        G v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 := by
      simp only [pairWindow, sum_filter, sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    _ = _ := by
      apply sum_nbij' labelOfPair pairOfLabel (fun _ => labelOfPair_mem hQ)
        (fun _ => pairOfLabel_mem hN hQ)
        (fun _ => pairOfLabel_labelOfPair) (fun _ => labelOfPair_pairOfLabel hN hQ)
      intro v hv
      have h := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1)
        (pairOfLabel_labelOfPair hv)
      simpa only [pairOfLabel,labelOfPair] using congrArg
        (fun j => G v.1 v.2.1 j v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) h.symm

end Pascal.Outer.DispLabel

end SourceOuterRelabel

section SourceOuterColumns

/-! Expand both secondary columns in the positive orientation.
Adapted from DistributionSwitch DispFourier, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma splitWeight_bulk_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), (ρ r*σ s) * g (r*s) := by
  simp only [splitWeight, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  by_cases hro : Odd r
  · by_cases hso : Odd s
    · have hrs : r*s ∈ bulkT R S := by
        obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
        obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
          (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩,hro.mul hso⟩
      rw [sum_eq_single_of_mem (r*s) hrs]
      · simp
      · intro t _ hne
        simp [hne]
    · simp [not_ne_iff.mp (mt (hσ s hs) hso)]
  · simp [not_ne_iff.mp (mt (hρ r hr) hro)]

lemma splitWeight_bulk_conj_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, conj (splitWeight R S (fun r s => ρ r*σ s) t) * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), conj (ρ r*σ s) * g (r*s) := by
  have he := splitWeight_bulk_sum (R:=R) (S:=S) hρ hσ (fun t => conj (g t))
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) he

lemma positivePair_unfold {R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (g : ℕ → ℕ → ℂ) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if modCond i j t u then
      splitWeight R S (fun r s => ρ r*σ s) t *
        conj (splitWeight R S (fun r s => ρ r*σ s) u) * g t u else 0) =
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), ∑ s₁ ∈ Icc S (2*S),
        (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
          (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
            g (r₁*s₁) (r₂*s₂) else 0) := by
  let β := splitWeight R S (fun r s => ρ r*σ s)
  let G (t u : ℕ) := if t.Coprime u ∧ i.Coprime t ∧ j.Coprime u then g t u else 0
  calc
    _ = ∑ t ∈ bulkT R S, β t * ∑ u ∈ bulkT R S, conj (β u)*G t u := by
      refine sum_congr rfl fun t ht => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      simp only [modCond,(mem_filter.mp ht).2,(mem_filter.mp hu).2,true_and,G]
      split <;> simp [β,mul_assoc]
    _ = ∑ r₁ ∈ Icc R (2*R), ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁) *
        ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S),
          conj (ρ r₂*σ s₂) * G (r₁*s₁) (r₂*s₂) := by
      unfold β
      rw [splitWeight_bulk_sum hρ hσ]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
        congrArg _ (splitWeight_bulk_conj_sum hρ hσ (G (r*s)))
    _ = _ := by
      refine sum_congr rfl fun r₁ _ => ?_
      simp only [mul_sum,← mul_assoc, G]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

end Pascal.Outer
end

end SourceOuterColumns

section SourceOuterOpen

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

def labelledTerm (N S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (q i j r₁ r₂ s₂ : ℕ) : ℂ :=
  if i ∈ Ioc N (2*N) ∧ j ∈ Ioc N (2*N) ∧ i.Coprime j then
    γ q * ((F i:ℂ)*(F j:ℂ) * ∑ s₁ ∈ Icc S (2*S),
      (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
      (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
        g q (r₁*s₁) (r₂*s₂) i j else 0))
  else 0

lemma open_pair {N R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hi : i ∈ Ioc N (2*N)) (hj : j ∈ Ioc N (2*N))
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (γ : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (q : ℕ) :
    γ q * (if pairCond q i j then
      (F i:ℂ)*(F j:ℂ)*∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if modCond i j t u then
        splitWeight R S (fun r s => ρ r*σ s) t * conj (splitWeight R S (fun r s => ρ r*σ s) u) *
          (if j < i then g q t u i j else 0) else 0
      else 0) =
    if j < i ∧ i ≡ j [MOD q] then
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S),
        labelledTerm N S γ ρ σ F g q i j r₁ r₂ s₂
    else 0 := by
  by_cases hji : j < i
  · simp only [hji,ite_true,true_and,pairCond,Nat.ModEq,labelledTerm,hi,hj]
    by_cases hij : i.Coprime j
    · by_cases he : i % q = j % q
      · rw [ite_eq_left (show i ≠ j ∧ i.Coprime j ∧ i % q = j % q from ⟨hji.ne',hij,he⟩),ite_eq_left he]
        simp only [ite_eq_left hij]
        rw [positivePair_unfold hρ hσ]
        simp only [mul_sum]
      · simp [he]
    · simp [hij]
  · simp [hji]

theorem open_positive {N Q R S : ℕ} {ρ σ : ℕ → ℂ} (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (γ : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc Q (2*Q), γ q * weightedPairs N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q
        (fun q t u i j => if j < i then g q t u i j else 0)) =
      ∑ a ∈ DispLabel.window N Q R S,
        labelledTerm N S γ ρ σ F g a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  have hI : Ioc N (2*N) ⊆ Icc N (2*N) := Ioc_subset_Icc_self
  rw [← DispLabel.sum_positive_eq hN hQ]
  refine sum_congr rfl fun q _ => ?_
  rw [weightedPairs,mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
  · intro i hi
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
    · exact fun j hj => open_pair hi hj hρ hσ γ F g q
    · intro j _ hj
      simp [labelledTerm,hj]
  · intro i _ hi
    simp [labelledTerm,hi]

end Pascal.Outer
end

end SourceOuterOpen

section SourceOuterExact

/-! The positive orientation of the Poisson pair sum as a complementary-factor sum.
Adapted from the DistributionSwitch DispFourier positive orientation, Apache-2.0. -/

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Outer

lemma labelledTerm_eq {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (a₀ M : ℕ) (γ : ℕ → ℂ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    labelledTerm N S γ ρ σ F (Poisson.cutJointNZ a₀ M freq cut) a.q a.i a.j a.r₁ a.r₂ a.s₂ =
      if a.b.Coprime a.c then origWeight N γ ρ σ F a *
        ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
          σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
            phaseInv (a.b*s₁) a.c ((a₀:ℤ)*h*a.f)
        else 0
      else 0 := by
  by_cases hi : a.i ∈ Ioc N (2*N)
  · by_cases hj : a.j ∈ Ioc N (2*N)
    · by_cases hc : a.i.Coprime a.j
      · have he (s₁ : ℕ) :
            (a.r₁*s₁).Coprime (a.r₂*a.s₂) ∧ a.i.Coprime (a.r₁*s₁) ∧ a.j.Coprime (a.r₂*a.s₂) ↔
              a.b.Coprime a.c ∧ s₁.Coprime a.c := DistributionSwitch.coprime_label hc
        rw [labelledTerm,ite_eq_left ⟨hi,hj,hc⟩,origWeight_apply hρ hσ hF ha hi hj γ]
        by_cases hbc : a.b.Coprime a.c
        · rw [ite_eq_left hbc,mul_sum,mul_sum,mul_sum]
          refine sum_congr rfl fun s₁ _ => ?_
          by_cases hsc : s₁.Coprime a.c
          · rw [ite_eq_left ((he s₁).mpr ⟨hbc,hsc⟩),ite_eq_left hsc,
              cutJointNZ_label hN hQ ha,map_mul]
            ring
          · rw [ite_eq_right (fun h => hsc ((he s₁).mp h).2),ite_eq_right hsc]
            simp
        · rw [ite_eq_right hbc]
          have hz (s₁ : ℕ) := fun h => hbc ((he s₁).mp h).1
          simp only [ite_eq_right (hz _),mul_zero,sum_const_zero]
      · have hbc : ¬ a.b.Coprime a.c := fun h => hc (h.symm.of_dvd
          ((dvd_mul_right a.i a.r₂).trans (dvd_mul_right _ a.s₂)) (dvd_mul_right a.j a.r₁))
        simp [labelledTerm,hc,hbc]
    · simp [labelledTerm,origWeight,hj]
  · simp [labelledTerm,origWeight,hi]

theorem weightedPairs_eq_wordRaw {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M : ℕ) (γ : ℕ → ℂ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    (∑ q ∈ U, γ q * weightedPairs N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q
        (fun q t u i j => if j < i then Poisson.cutJointNZ a₀ M freq cut q t u i j else 0)) =
      wordRaw a₀ M N Q R S (fun q => if q ∈ U then γ q else 0) ρ σ F freq cut := by
  have he := open_positive hN hQ hρ hσ (fun q => if q ∈ U then γ q else 0)
    F (Poisson.cutJointNZ a₀ M freq cut)
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hU] at he
  rw [he,wordRaw]
  exact sum_congr rfl fun _ ha => labelledTerm_eq hN hQ hρ hσ hF ha a₀ M _ freq cut

theorem orientedRaw_eq_wordRaw {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M H : ℕ) (γ : ℕ → ℂ) :
    (∑ q ∈ U, γ q * Poisson.orientedRaw a₀ M H N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q) =
      wordRaw a₀ M N Q R S (fun q => if q ∈ U then γ q else 0) ρ σ F (freqs (2*H))
        (DistributionSwitch.cutoffWeight H) :=
  weightedPairs_eq_wordRaw hN hQ hρ hσ hF hU a₀ M γ _ _

end Pascal.Outer
end

end SourceOuterExact

section SourceOuterNorm

noncomputable section
open Finset TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical
namespace Pascal.Outer

lemma sum_norm_eq_phase (U : Finset ℕ) (g : ℕ → ℂ) :
    ∃ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧ (∑ q ∈ U, ‖g q‖) = ‖∑ q ∈ U, γ q * g q‖ := by
  let γ : ℕ → ℂ := fun q => (‖g q‖:ℂ) / g q
  have he (q : ℕ) : γ q * g q = (‖g q‖:ℂ) := by
    by_cases h : g q = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  refine ⟨γ,?_,?_⟩
  · intro q
    by_cases h : g q = 0
    · simp [γ,h]
    · simp only [γ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr le_rfl
  · simp_rw [he]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

theorem orientedRaw_norm_le {N Q R S : ℕ} {ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hρ : ∀ r ∈ Icc R (2*R), ρ r ≠ 0 → Odd r)
    (hσ : ∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s)
    (hF : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i)
    {U : Finset ℕ} (hU : U ⊆ Icc Q (2*Q))
    (a₀ M H : ℕ) {D : ℝ}
    (hw : ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*H)) (DistributionSwitch.cutoffWeight H)‖ ≤ D) :
    (∑ q ∈ U, ‖Poisson.orientedRaw a₀ M H N (bulkT R S)
      (splitWeight R S (fun r s => ρ r*σ s)) F q‖) ≤ D := by
  obtain ⟨γ,hγ,he⟩ := sum_norm_eq_phase U (Poisson.orientedRaw a₀ M H N (bulkT R S)
    (splitWeight R S (fun r s => ρ r*σ s)) F)
  rw [he,orientedRaw_eq_wordRaw hN hQ hρ hσ hF hU]
  apply hw
  intro q
  split
  · exact hγ q
  · simp

lemma odd_of_shortWeight {N X K : ℕ} {F : ℕ → ℝ} (hF : ShortWeight X N K F)
    (hK : 2 < Real.log X ^ K) : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i := by
  intro i hi hfi
  refine Nat.not_even_iff_odd.mp fun he => ?_
  have h := hF.rough i hi hfi 2 Nat.prime_two (even_iff_two_dvd.mp he)
  exact hK.not_ge (by simpa using h)

end Pascal.Outer
end

end SourceOuterNorm

end PsLibPOuter037Scope

section PsLibPPoisson038Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson038
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PoissonCutoff.
namespace Pascal.Poisson

noncomputable section
open DistributionSwitch

def truncationRadius (M Q R S : ℕ) (x δ : ℝ) : ℝ :=
  32*(Q:ℝ)*((R:ℝ)*S)^2*x^δ/(M:ℝ)

theorem truncation_choice {M Q R S : ℕ} (hM : 0 < M) {x δ : ℝ}
    (hScale : 1 ≤ truncationRadius M Q R S x δ) :
    let L := ⌊truncationRadius M Q R S x δ⌋₊
    let H := freqTop L
    0 < H ∧ 32*(Q:ℝ)*((R:ℝ)*S)^2*x^δ ≤ (H:ℝ)*M ∧
      (H:ℝ) ≤ 2*truncationRadius M Q R S x δ := by
  let L := ⌊truncationRadius M Q R S x δ⌋₊
  have hL : 0 < L := Nat.le_floor (by simpa using hScale)
  obtain ⟨hL₁,hL₂⟩ := freqTop_bounds hL
  have hH₁ : truncationRadius M Q R S x δ ≤ (freqTop L:ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (Nat.succ_le_of_lt hL₁))
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  change _ ∧ _ ∧ (freqTop L:ℝ) ≤ _
  refine ⟨hL.trans hL₁, (div_le_iff₀ hM').mp hH₁, ?_⟩
  exact (show (freqTop L:ℝ) ≤ 2*(L:ℝ) by exact_mod_cast hL₂).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hScale)) (by norm_num))

end

end Pascal.Poisson

end PsLibPPoisson038Scope

section PsLibPOuter050Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer050
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of OuterFiber.
/-! Adapted from the DistributionSwitch DispFourier complementary-factor argument, Apache-2.0. -/

open Finset
open scoped Classical
namespace Pascal.Outer.DispLabel

lemma card_window_le {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    (window N Q R S).card ≤ 96*N^2*R^2*S := by
  by_cases hQ : Q = 0
  · simp [window,hQ]
  have hq : (Icc Q (2*Q)).card ≤ 3*Q := by rw [Nat.card_Icc]; omega
  have hc (V : ℕ) (hV : 1 ≤ V) : (Icc V (2*V)).card ≤ 2*V := by
    simp only [Nat.card_Icc]
    omega
  calc
    _ ≤ (Icc Q (2*Q)).card * (Icc 1 (2*N/Q)).card *
        (Icc N (2*N)).card * (Icc R (2*R)).card^2 * (Icc S (2*S)).card := by
          apply (card_filter_le _ _).trans
          simp only [card_map,card_product]
          ring_nf
          rfl
    _ ≤ (3*Q)*(2*N/Q)*(2*N)*(2*R)^2*(2*S) := by
      gcongr
      · simp
      · exact hc N hN
      · exact hc R hR
      · exact hc S hS
    _ ≤ 96*N^2*R^2*S := by
      have h := Nat.div_mul_le_self (2*N) Q
      calc
        _ = (Q*(2*N/Q)) * (3*(2*N)*(2*R)^2*(2*S)) := by ring
        _ ≤ (2*N) * (3*(2*N)*(2*R)^2*(2*S)) := by
          apply Nat.mul_le_mul_right
          simpa only [mul_comm] using h
        _ = _ := by ring

lemma key_mem_window {N Q R S : ℕ} {a : DispLabel} (ha : a ∈ window N Q R S) :
    a.key ∈ keyWindow N Q R S := by
  obtain ⟨_,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hr₁,hr₁'⟩ := mem_Icc.mp hr₁
  obtain ⟨hr₂,hr₂'⟩ := mem_Icc.mp hr₂
  obtain ⟨hs₂,hs₂'⟩ := mem_Icc.mp hs₂
  have hj' : a.j ≤ 2*N := (Nat.sub_le a.i (a.f*a.q)).trans hi₂
  change (a.f,a.b,a.c) ∈ _
  unfold keyWindow DistributionSwitch.DispLabel.keyWindow
  rw [Finset.mem_product, Finset.mem_product]
  refine ⟨hf,mem_Icc.mpr ⟨Nat.mul_le_mul hj hr₁,?_⟩,
    mem_Icc.mpr ⟨Nat.mul_le_mul (Nat.mul_le_mul hi₁ hr₂) hs₂,?_⟩⟩
  · exact (Nat.mul_le_mul hj' hr₁').trans_eq (by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hi₂ hr₂') hs₂').trans_eq (by ring)

private lemma j_add {a : DispLabel} (h : 0 < a.j) : a.j + a.f*a.q = a.i := by
  unfold j
  have hpos : 0 < a.i-a.f*a.q := h
  omega

private lemma recode_injective {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    {k : ℕ × ℕ × ℕ} : Set.InjOn (fun a : DispLabel => (a.j,a.i,a.r₂))
      ↑((window N Q R S).filter (fun a => a.key = k)) := by
  intro x hx y hy h
  obtain ⟨hxWin,hxKey⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyWin,hyKey⟩ := mem_filter.mp (Finset.mem_coe.mp hy)
  have hk := hxKey.trans hyKey.symm
  have hf : x.f = y.f := congrArg Prod.fst hk
  have hb : x.j*x.r₁ = y.j*y.r₁ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) hk
  have hc : x.i*x.r₂*x.s₂ = y.i*y.r₂*y.s₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) hk
  have hj : x.j = y.j := congrArg Prod.fst h
  have hi : x.i = y.i := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h
  have hr₂ : x.r₂ = y.r₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
  obtain ⟨_,hfx,hix,_,hr₂x,_,hjx⟩ := mem_window.mp hxWin
  obtain ⟨_,_,_,_,_,_,hjy⟩ := mem_window.mp hyWin
  have hj₀ : 0 < x.j := hN.trans hjx
  have hi₀ : 0 < x.i := hN.trans (mem_Icc.mp hix).1
  have hfx₀ : 0 < x.f := (mem_Icc.mp hfx).1
  have hr₂₀ : 0 < x.r₂ := hR.trans (mem_Icc.mp hr₂x).1
  have h₁ : x.r₁ = y.r₁ := Nat.eq_of_mul_eq_mul_left hj₀ (by simpa only [← hj] using hb)
  have h₂ : x.s₂ = y.s₂ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hi₀ hr₂₀)
    (by simpa only [← hi,← hr₂] using hc)
  have hq : x.q = y.q := by
    apply Nat.eq_of_mul_eq_mul_left hfx₀
    have hx' := j_add hj₀
    have hy' := j_add (hN.trans hjy)
    rw [hf] at hx' ⊢
    omega
  cases x
  cases y
  simp only [DispLabel.mk.injEq]
  exact ⟨hq,hf,hi,h₁,hr₂,h₂⟩

lemma card_key_fiber_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S)
    {k : ℕ × ℕ × ℕ} (hb : k.2.1.divisors.card ≤ K) (hc : k.2.2.divisors.card ≤ K) :
    ((window N Q R S).filter (fun a => a.key = k)).card ≤ K^3 := by
  calc
    _ ≤ (k.2.1.divisors ×ˢ (k.2.2.divisors ×ˢ k.2.2.divisors)).card := by
      apply card_le_card_of_injOn (fun a : DispLabel => (a.j,a.i,a.r₂)) _ (recode_injective hN hR)
      intro a ha
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      obtain ⟨_,_,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
      have hb₀ : a.b ≠ 0 := (Nat.mul_pos (hN.trans hj) (hR.trans (mem_Icc.mp hr₁).1)).ne'
      have hc₀ : a.c ≠ 0 := (Nat.mul_pos
        (Nat.mul_pos (hN.trans (mem_Icc.mp hi).1) (hR.trans (mem_Icc.mp hr₂).1))
        (hS.trans (mem_Icc.mp hs₂).1)).ne'
      rw [← hak]
      change (a.j,a.i,a.r₂) ∈ a.b.divisors ×ˢ (a.c.divisors ×ˢ a.c.divisors)
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hb₀⟩, ?_,?_⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_right _ a.r₂).trans (dvd_mul_right _ a.s₂),hc₀⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left a.r₂ a.i).trans (dvd_mul_right _ a.s₂),hc₀⟩
    _ ≤ K^3 := by
      simp only [card_product, pow_succ, pow_zero, one_mul, mul_assoc]
      gcongr

noncomputable section

private lemma squared_sum_by_key {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (U : ℕ × ℕ × ℕ → ℂ)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    (∑ a ∈ window N Q R S, ‖U a.key‖^2) ≤
      (K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := window N Q R S) (t := keyWindow N Q R S) (g := key)
    (fun _ ha => key_mem_window ha)]
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hconst :
      ∑ a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U a.key‖^2 =
        ∑ _a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U k‖^2 := by
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [hconst, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_key_fiber_le hN hR hS (hdiv k hk).1 (hdiv k hk).2

 
theorem norm_sum_square_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (w : DispLabel → ℂ) (U : ℕ × ℕ × ℕ → ℂ) {A : ℝ}
    (hw : ∀ a ∈ window N Q R S, ‖w a‖ ≤ A)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    ‖∑ a ∈ window N Q R S, w a * U a.key‖^2 ≤
      (96*(N:ℝ)^2*R^2*S) * A^2 * (K:ℝ)^3 *
        ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  let z := window N Q R S
  have hnorm : ‖∑ a ∈ z, w a * U a.key‖ ≤ A * ∑ a ∈ z, ‖U a.key‖ := by
    refine (norm_sum_le z _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a ha => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw a ha) (norm_nonneg _)
  have hcard : (z.card:ℝ) ≤ 96*(N:ℝ)^2*R^2*S := by
    exact_mod_cast card_window_le hN hR hS
  have hW := squared_sum_by_key hN hR hS U hdiv
  calc
    _ ≤ (A * ∑ a ∈ z, ‖U a.key‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = A^2 * (∑ a ∈ z, ‖U a.key‖)^2 := by rw [mul_pow]
    _ ≤ A^2 * (z.card * ∑ a ∈ z, ‖U a.key‖^2) := by
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := z) (f := fun a => ‖U a.key‖))
        (sq_nonneg _)
    _ ≤ A^2 * ((96*(N:ℝ)^2*R^2*S) *
        ((K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul hcard hW (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end
end Pascal.Outer.DispLabel

end PsLibPOuter050Scope

section PsLibPOuter039Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer039
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of OuterScales.
noncomputable section
open Finset Filter Real TwinSwitch.Disp
open DistributionSwitch (baseModulus)
open scoped Classical
namespace Pascal.Outer

theorem q_le_n {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (g : Scales η P X M N Q R S) : Q ≤ N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hb : (X:ℝ)^(log N/log X) = (N:ℝ) :=
    rpow_logb (zero_lt_one.trans hX) hX.ne' hN
  refine Nat.cast_le.mp (g.Qle.trans ?_)
  exact (rpow_le_rpow_of_exponent_le hX.le (sub_le_self _ (by positivity))).trans_eq hb

theorem scale_separation {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (hl : log X ^ P ≤ (X:ℝ)^(η/10^6))
    (g : Scales η P X M N Q R S) :
    (Q:ℝ)*R*S*(X:ℝ)^(10*(η/10^6)) ≤ M := by
  have hx := zero_lt_one.trans hX
  have hp : 0 < log X := log_pos hX
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hQ := g.Qle
  have hR := g.Rle
  have hS := g.Sle
  have hu := g.upper
  apply le_of_mul_le_mul_right _ hN
  refine le_trans ((le_div_iff₀ (pow_pos hp P)).mpr ?_) g.close
  calc
    _ ≤ (X:ℝ)^(log N/log X-η/4)*(X:ℝ)^(3/8-log N/log X)*(X:ℝ)^(1/4-η/2)*
        (X:ℝ)^(10*(η/10^6))*(X:ℝ)^(3/8:ℝ)*(X:ℝ)^(η/10^6) := by gcongr
    _ ≤ _ := by
      simp only [← rpow_add hx]
      exact (rpow_le_rpow_of_exponent_le hX.le (by linarith : _ ≤ (1:ℝ))).trans_eq (rpow_one _)

theorem truncation_lower {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (g : Scales η P X M N Q R S) :
    1 ≤ Poisson.truncationRadius M Q R S X (η/10^6) := by
  have hx := zero_lt_one.trans hX
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr g.Mpos
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr g.Qpos
  have hhi := g.high
  push_cast at hhi
  have he : (X:ℝ) = ((X:ℝ)^(1/2-η/10^8))^2 * (X:ℝ)^(2*(η/10^8)) := by
    rw [← rpow_mul_natCast hx.le,← rpow_add hx,
      show (1/2-η/10^8)*(↑(2:ℕ):ℝ)+2*(η/10^8) = 1 by push_cast;ring,rpow_one]
  rw [Poisson.truncationRadius,le_div_iff₀ hm,one_mul]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (X:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left M (q_le_n hη hX g)).trans g.product
    _ = _ := he
    _ ≤ (8*(Q:ℝ)*R*S)^2 * (X:ℝ)^(2*(η/10^8)) := by gcongr
    _ = (32*(Q:ℝ)*((R:ℝ)*S)^2)*(2*(X:ℝ)^(2*(η/10^8)))*Q := by ring
    _ ≤ _ := by gcongr

theorem choose_frequency {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (h₃ : 32*(X:ℝ)^(η/10^6) ≤ dispY X (η/100))
    (g : Scales η P X M N Q R S) :
    ∃ j : ℕ, 32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^(η/10^6) ≤ ((2^j:ℕ):ℝ)*M ∧
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M := by
  obtain ⟨_,hlo,hhi⟩ := Poisson.truncation_choice g.Mpos (truncation_lower hη hX h₂ g)
  refine ⟨Nat.log 2 ⌊Poisson.truncationRadius M Q R S X (η/10^6)⌋₊ + 1,hlo,hhi.trans ?_⟩
  unfold Poisson.truncationRadius
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  calc
    _ = 2*(32*(X:ℝ)^(η/10^6))*baseModulus Q R S := by unfold baseModulus; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num))
      (by unfold baseModulus; positivity)

theorem eventual_cut_room (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) ∧ 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6) ∧
      32*(X:ℝ)^(η/10^6) ≤ dispY X (η/100) ∧
      4*(X:ℝ)^(η/10^8) ≤ (X:ℝ)^(η/10^6) := by
  have grow (a b c : ℝ) (hab : a < b) :
      ∀ᶠ X : ℕ in atTop, c*(X:ℝ)^a ≤ (X:ℝ)^b := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c]
      with X hX h
    exact (mul_le_mul_of_nonneg_right (show c ≤ (X:ℝ)^(b-a) from h)
      (by positivity : 0 ≤ (X:ℝ)^a)).trans_eq (by rw [← rpow_add (Nat.cast_pos.mpr hX),sub_add_cancel])
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1),
    grow (2*(η/10^8)) (η/10^6) 2 (by linarith),grow (η/10^6) ((η/100)/100) 32 (by linarith),
    grow (η/10^8) (η/10^6) 4 (by linarith)] with X h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Pascal.Outer
end

end PsLibPOuter039Scope
