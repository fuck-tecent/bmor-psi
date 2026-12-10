import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared27
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib

section

namespace B33RoughDivisorSource

open Finset ArithmeticFunction B33FrozenData B33MixedConductorForm
open B33BoundaryReindex B33FrozenGridMasks B33SelectorMaskSource
open B33RoughCommonOne B33RoughSourceReduction B33HighRankinReduction
open scoped Classical
noncomputable section

def rowMask (n q p u : ℕ) : Prop :=
  grid n (B33FrozenGridReduction.mesh n) q 1 p u ∧
    highChoice n 70 p.log2 u.log2

def row (n q e : ℕ) : ℂ :=
  ∑ p ∈ B33CenteredMixed.largePrimes n,∑ u ∈ (Ioc 0 n).filter (rowMask n q p),
    (vonMangoldt p:ℂ)*(indicator n u:ℂ)*
      B33CenteredRectangleKernel.error (q*e) n p (u:ℤ)

def divisorSource (n : ℕ) (choose : ℕ → ℕ → Prop) : ℂ :=
  (2:ℂ)*∑ q ∈ B33CenteredMixed.smallPrimes n,(vonMangoldt q:ℂ)*
    ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n ∧ choose q e),
      (moebius e:ℂ)*row n q e

def complete (n : ℕ) : ℂ := divisorSource n (fun _ _ => True)

def omitted (n : ℕ) : ℂ :=
  divisorSource n (fun q e => q*e ≤ B33LowConductorSum.cutoff n)

theorem common_of_indicator (n e u : ℕ) (he : e ∈ Ioc 0 (U n))
    (hw : indicator n (common n e*u) ≠ 0) : common n e=1 := by
  have hrough : primeRough (U n) (common n e*u) := by
    by_contra h
    exact hw (by simp only [indicator,h,ite_false])
  exact small_divisor_one _ _ _ hrough
    (Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1)
    (dvd_mul_right (common n e) u)
    ((Nat.gcd_le_right n (mem_Ioc.mp he).1).trans (mem_Ioc.mp he).2)

theorem row_eq (n q e : ℕ) (he : e ∈ Ioc 0 (U n)) :
    (∑ p ∈ B33CenteredMixed.largePrimes n,
      ∑ u ∈ (cofactors n e).filter (baseMask n q e p),
        B33WeightedKernelSource.weight n p q e u (indicator n))=
      if e.Coprime n ∧ B33LowConductorSum.cutoff n<q*e then row n q e else 0 := by
  by_cases hcop : e.Coprime n
  · have hg : common n e=1 := hcop.symm.gcd_eq_one
    have hg1 : common n 1=1 := Nat.gcd_one_right n
    unfold cofactors baseMask selectedMask B33WeightedKernelSource.weight modulus residue
    rw [hg]
    simp only [Nat.div_one,one_mul]
    by_cases hcut : B33LowConductorSum.cutoff n<q*e
    · rw [if_pos ⟨hcop,hcut⟩]
      unfold row
      apply sum_congr rfl
      intro p hp
      rw [sum_filter,sum_filter]
      apply sum_congr rfl
      intro u hu
      have hm : grid n (B33FrozenGridReduction.mesh n) q e p u=
          grid n (B33FrozenGridReduction.mesh n) q 1 p u := by
        unfold grid band
        rw [hg,hg1]
      simp only [hm,hcut,true_and,rowMask,hg,one_mul]
      split_ifs with hmask
      · exact (ite_eq_left hmask).symm
      · exact (ite_eq_right hmask).symm
    · rw [if_neg (fun h => hcut h.2)]
      simp only [hcut,false_and,and_false,filter_false,sum_empty,sum_const_zero]
  · rw [if_neg (fun h => hcop h.1)]
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro u hu
    have hz : indicator n (common n e*u)=0 := by
      by_contra hw
      exact hcop (Nat.coprime_iff_gcd_eq_one.mpr (common_of_indicator n e u he hw)).symm
    simp only [B33WeightedKernelSource.weight,hz,Complex.ofReal_zero,mul_zero,zero_mul]

theorem original_rows (n : ℕ) : globalRough n=
    divisorSource n (fun q e => B33LowConductorSum.cutoff n<q*e) := by
  rw [B33WeightedKernelSource.rough_kernel]
  unfold divisorSource
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  rw [sum_filter]
  apply sum_congr rfl
  intro e he
  rw [row_eq n q e he]
  by_cases h : e.Coprime n ∧ B33LowConductorSum.cutoff n<q*e
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,mul_zero]

theorem complete_split (n : ℕ) : globalRough n=complete n-omitted n := by
  rw [original_rows]
  unfold complete omitted divisorSource
  simp only [sum_filter,and_true]
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  apply sum_congr rfl
  intro e he
  by_cases hc : e.Coprime n
  · by_cases hcut : B33LowConductorSum.cutoff n<q*e
    · rw [if_pos ⟨hc,hcut⟩,if_pos hc,if_neg (fun h => (not_le.mpr hcut) h.2),sub_zero]
    · have hle : q*e ≤ B33LowConductorSum.cutoff n := Nat.le_of_not_gt hcut
      rw [if_neg (fun h => hcut h.2),if_pos hc,if_pos ⟨hc,hle⟩,sub_self]
  · rw [if_neg (fun h => hc h.1),if_neg hc,if_neg (fun h => hc h.1),sub_self]

end
end B33RoughDivisorSource

end

section

namespace B33HighPrimeRoughPrincipalFactor

open Finset ArithmeticFunction B33FrozenData B33RoughCommonOne B33RoughSourceReduction
open scoped Classical
noncomputable section

def coefficient (n : ℕ) : ℂ :=
  ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),(moebius e:ℂ)/(e.totient:ℂ)

theorem local_factor (n q e u : ℕ) (hq : q.Prime) (hqU : U n<q)
    (he : e ∈ Ioc 0 (U n)) (hu : primeRough (U n) u) :
    (if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ)=
      ((if u.Coprime q then (1:ℂ) else 0)/(q.totient:ℂ))/(e.totient:ℂ) := by
  have hqe : q.Coprime e := hq.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt hqU) ((Nat.le_of_dvd (mem_Ioc.mp he).1 h).trans (mem_Ioc.mp he).2))
  have heu : u.Coprime e := (small_coprime (U n) u e hu (mem_Ioc.mp he).1 (mem_Ioc.mp he).2).symm
  by_cases hc : u.Coprime q
  · have hce := hc.mul_right heu
    rw [if_pos hce,if_pos hc,Nat.totient_mul hqe,Nat.cast_mul,div_div]
  · have hce : ¬ u.Coprime (q*e) := fun h => hc (Nat.coprime_mul_iff_right.mp h).1
    rw [if_neg hce,if_neg hc]
    simp only [zero_div]

theorem principal_factor (n q u : ℕ) (hq : q.Prime) (hqU : U n<q) :
    (indicator n u:ℂ)*
      (∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
        (moebius e:ℂ)*(if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ))=
      coefficient n*((indicator n u:ℂ)*(if u.Coprime q then (1:ℂ) else 0)/(q.totient:ℂ)) := by
  by_cases hu : primeRough (U n) u
  · simp only [indicator,hu,ite_true,Complex.ofReal_one,one_mul]
    unfold coefficient
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    rw [mul_div_assoc,local_factor n q e u hq hqU (mem_filter.mp he).1 hu]
    ring
  · simp only [indicator,hu,ite_false,Complex.ofReal_zero,zero_mul,zero_div,mul_zero]

end
end B33HighPrimeRoughPrincipalFactor

end

section

namespace B33HighPrimeRoughPrincipalMass

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33RoughSourceReduction B33RoughDivisorSource B33FrozenGridMasks
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def innerMass (n q u : ℕ) : ℝ :=
  indicator n u*(if u.Coprime q then 1 else 0)*
    ∑ p ∈ largePrimes n,if rowMask n q p u then vonMangoldt p else 0

def mass (n : ℕ) : ℝ := ∑ q ∈ smallPrimes n,vonMangoldt q/(q.totient:ℝ)*
  ∑ u ∈ Ioc 0 n,innerMass n q u

theorem inner_nonneg (n q u : ℕ) : 0 ≤ innerMass n q u := by
  have hi : 0 ≤ indicator n u := by unfold indicator; split_ifs <;> norm_num
  unfold innerMass
  apply mul_nonneg (mul_nonneg hi (by split_ifs <;> norm_num))
  exact sum_nonneg (fun p hp => by split_ifs <;> positivity)

theorem inner_bound (n q u : ℕ) (hu : 0 < u) : innerMass n q u ≤ (n:ℝ)/(u:ℝ)*L n := by
  have htest : ∀ p ∈ largePrimes n,rowMask n q p u → p*u<n := by
    intro p hp hm
    simpa only [B33MixedConductorForm.common,Nat.gcd_one_right,one_mul] using sharp_lt (grid_sharp hm.1)
  have hb := B33RankinPrincipalRow.prime_mask_sum n u (largePrimes n) (fun p => rowMask n q p u)
    hu (fun p hp => (large_specs hp).1.pos) htest
  have hi : indicator n u*(if u.Coprime q then 1 else 0) ≤ 1 := by
    by_cases hc : u.Coprime q
    · rw [if_pos hc,mul_one]
      exact (le_abs_self _).trans (indicator_norm n u)
    · rw [if_neg hc,mul_zero]
      norm_num
  unfold innerMass
  exact (mul_le_mul_of_nonneg_right hi (sum_nonneg (fun p hp => by
    split_ifs <;> positivity))).trans (by simpa only [one_mul] using hb)

theorem inner_sum_bound (n q : ℕ) : (∑ u ∈ Ioc 0 n,innerMass n q u) ≤ (n:ℝ)*(L n)^2 := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ ∑ u ∈ Ioc 0 n,(n:ℝ)/(u:ℝ)*L n := sum_le_sum (fun u hu => inner_bound n q u (mem_Ioc.mp hu).1)
    _ = ((n:ℝ)*L n)*∑ u ∈ Ioc 0 n,(u:ℝ)⁻¹ := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ((n:ℝ)*L n)*L n := mul_le_mul_of_nonneg_left (by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
        show Icc (1:ℕ) n=Ioc 0 n by ext u; simp only [mem_Icc,mem_Ioc]; omega,L] using
        (harmonic_le_one_add_log n)) (by positivity)
    _ = _ := by ring

theorem q_mass (n : ℕ) (hn : 1 ≤ n) :
    (∑ q ∈ smallPrimes n,vonMangoldt q/(q.totient:ℝ)) ≤ 2*(L n)^2 := by
  have hsub : smallPrimes n ⊆ Icc 1 n := by
    intro q hq
    have hs := small_specs hq
    exact mem_Icc.mpr ⟨hs.1.pos,hs.2.2.1.trans (Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))⟩
  calc
    _ ≤ ∑ q ∈ smallPrimes n,2*(vonMangoldt q/(q:ℝ)) := by
      apply sum_le_sum
      intro q hq
      have hqp := (small_specs hq).1
      have hφ : (q:ℝ)/2 ≤ (q.totient:ℝ) := by
        rw [Nat.totient_prime hqp,Nat.cast_sub (show 1 ≤ q from hqp.pos),Nat.cast_one]
        have h₂ : (2:ℝ) ≤ q := by exact_mod_cast hqp.two_le
        linarith
      have hq₀ : (0:ℝ) < q := by exact_mod_cast hqp.pos
      calc
        _ ≤ vonMangoldt q/((q:ℝ)/2) := div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hφ
        _ = _ := by field_simp <;> ring
    _ = 2*∑ q ∈ smallPrimes n,vonMangoldt q/(q:ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (B33WeightedMain.prime_mass_bound hn _ hsub) (by norm_num)

theorem mass_bound (n : ℕ) (hn : 1 ≤ n) : 0 ≤ mass n ∧ mass n ≤ 2*(n:ℝ)*(L n)^4 := by
  constructor
  · exact sum_nonneg (fun q hq => mul_nonneg (by positivity)
      (sum_nonneg (fun u hu => inner_nonneg n q u)))
  · unfold mass
    calc
      _ ≤ ∑ q ∈ smallPrimes n,vonMangoldt q/(q.totient:ℝ)*((n:ℝ)*(L n)^2) :=
        sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (inner_sum_bound n q) (by positivity))
      _ = (∑ q ∈ smallPrimes n,vonMangoldt q/(q.totient:ℝ))*((n:ℝ)*(L n)^2) := (sum_mul _ _ _).symm
      _ ≤ (2*(L n)^2)*((n:ℝ)*(L n)^2) := mul_le_mul_of_nonneg_right (q_mass n hn) (by positivity)
      _ = _ := by ring

end
end B33HighPrimeRoughPrincipalMass

end

section

namespace B33HighPrimeRoughPrincipalSource

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33RoughDivisorSource B33RoughSourceReduction B33HighPrimeRoughPrincipalFactor
open B33HighPrimeRoughPrincipalMass
open scoped Classical
noncomputable section

private theorem weighted_exchange (E B : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℕ → ℂ) :
    (∑ e ∈ E,f e*∑ u ∈ B,g e u)=∑ u ∈ B,∑ e ∈ E,f e*g e u := by
  simp only [mul_sum]
  exact sum_comm

def source (n : ℕ) (Q : Finset ℕ) : ℂ :=
  2*∑ q ∈ Q,(vonMangoldt q:ℂ)*
    ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),(moebius e:ℂ)*row n q e

def hitRow (n q e : ℕ) : ℝ :=
  ∑ p ∈ largePrimes n,∑ u ∈ (Ioc 0 n).filter (rowMask n q p),
    vonMangoldt p*indicator n u*
      (if ((q*e:ℕ):ℤ) ∣ (n:ℤ)-(p:ℤ)*u then 1 else 0)

def principalRow (n q e : ℕ) : ℂ :=
  ∑ p ∈ largePrimes n,∑ u ∈ (Ioc 0 n).filter (rowMask n q p),
    (vonMangoldt p:ℂ)*(indicator n u:ℂ)*
      (if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ)

def geometry (n : ℕ) (Q : Finset ℕ) : ℝ :=
  2*∑ q ∈ Q,vonMangoldt q*
    ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),(moebius e:ℝ)*hitRow n q e

def principalMass (n : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q/(q.totient:ℝ)*∑ u ∈ Ioc 0 n,innerMass n q u

theorem row_split (n q e : ℕ) :
    row n q e=(hitRow n q e:ℂ)-principalRow n q e := by
  unfold row hitRow principalRow
  push_cast
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  simp only [B33CenteredRectangleKernel.error,Int.natAbs_natCast,Nat.cast_mul,
    apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
  split_ifs <;> ring

theorem principal_reorder (n q e : ℕ) :
    principalRow n q e=∑ u ∈ Ioc 0 n,
      ((indicator n u:ℂ)*(if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ))*
        ∑ p ∈ largePrimes n,if rowMask n q p u then (vonMangoldt p:ℂ) else 0 := by
  unfold principalRow
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro p hp
  split_ifs <;> ring

theorem principal_aggregate (n q : ℕ) (hq : q.Prime) (hqU : U n<q) :
    (∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
      (moebius e:ℂ)*principalRow n q e)=
      coefficient n*((∑ u ∈ Ioc 0 n,innerMass n q u:ℝ):ℂ)/(q.totient:ℂ) := by
  simp_rw [principal_reorder]
  rw [weighted_exchange]
  calc
    _ = ∑ u ∈ Ioc 0 n,coefficient n*
        (((indicator n u:ℂ)*(if u.Coprime q then (1:ℂ) else 0)/(q.totient:ℂ))*
          ∑ p ∈ largePrimes n,if rowMask n q p u then (vonMangoldt p:ℂ) else 0) := by
      apply sum_congr rfl
      intro u hu
      calc
        _ = (∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
              (moebius e:ℂ)*((indicator n u:ℂ)*
                (if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ)))*
            (∑ p ∈ largePrimes n,if rowMask n q p u then (vonMangoldt p:ℂ) else 0) := by
          rw [sum_mul]
          apply sum_congr rfl
          intros
          ring
        _ = ((indicator n u:ℂ)*
            ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
              (moebius e:ℂ)*(if u.Coprime (q*e) then (1:ℂ) else 0)/((q*e).totient:ℂ))*
            (∑ p ∈ largePrimes n,if rowMask n q p u then (vonMangoldt p:ℂ) else 0) := by
          apply congrArg (fun z : ℂ => z*
            (∑ p ∈ largePrimes n,if rowMask n q p u then (vonMangoldt p:ℂ) else 0))
          conv_rhs => rw [mul_sum]
          apply sum_congr rfl
          intros
          ring
        _ = _ := by rw [principal_factor n q u hq hqU]; ring
    _ = ∑ u ∈ Ioc 0 n,coefficient n*(innerMass n q u:ℂ)/(q.totient:ℂ) := by
      apply sum_congr rfl
      intro u hu
      unfold innerMass
      push_cast
      simp only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
      ring
    _ = _ := by rw [←sum_div,←mul_sum]; push_cast <;> rfl

theorem source_split (n : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ smallPrimes n) :
    source n Q=(geometry n Q:ℂ)-2*coefficient n*(principalMass n Q:ℂ) := by
  have hp : (∑ q ∈ Q,(vonMangoldt q:ℂ)*
      ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),(moebius e:ℂ)*principalRow n q e)=
      coefficient n*(principalMass n Q:ℂ) := by
    unfold principalMass
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [principal_aggregate n q (small_specs (hQ hq)).1 (small_specs (hQ hq)).2.1]
    push_cast
    ring
  unfold source geometry
  push_cast
  simp only [row_split,mul_sub,sum_sub_distrib]
  rw [hp]
  ring

theorem mass_bound (n : ℕ) (Q : Finset ℕ) (hn : 1 ≤ n) (hQ : Q ⊆ smallPrimes n) :
    0 ≤ principalMass n Q ∧ principalMass n Q ≤ 2*(n:ℝ)*(B33RHKernelMain.L n)^4 := by
  have hterm (q : ℕ) : 0 ≤ vonMangoldt q/(q.totient:ℝ)*∑ u ∈ Ioc 0 n,innerMass n q u :=
    mul_nonneg (by positivity) (sum_nonneg (fun u hu => inner_nonneg n q u))
  constructor
  · exact sum_nonneg (fun q hq => hterm q)
  · exact (sum_le_sum_of_subset_of_nonneg hQ (fun q hq hqQ => hterm q)).trans
      (B33HighPrimeRoughPrincipalMass.mass_bound n hn).2

theorem source_divisorSource (n : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ smallPrimes n) :
    source n Q=divisorSource n (fun q _ => q ∈ Q) := by
  unfold source divisorSource
  apply congrArg (fun z : ℂ => 2*z)
  symm
  calc
    _ = ∑ q ∈ smallPrimes n,if q ∈ Q then (vonMangoldt q:ℂ)*
        ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),(moebius e:ℂ)*row n q e else 0 := by
      apply sum_congr rfl
      intro q hq
      by_cases h : q ∈ Q <;> simp only [h,and_true,and_false,filter_false,sum_empty,mul_zero,ite_true,ite_false]
    _ = _ := by
      rw [←sum_filter]
      congr 1
      ext q
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hQ h,h⟩⟩

end
end B33HighPrimeRoughPrincipalSource

end

section

namespace B33MuPhiAlgebra
open ArithmeticFunction Finset
open scoped ArithmeticFunction Moebius
noncomputable section

def reciprocal : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv
    (ArithmeticFunction.id : ArithmeticFunction ℝ)

def muReciprocal : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

def totientReal : ArithmeticFunction ℝ := ⟨fun n => n.totient, by simp⟩

def restrictedMoebius (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime N then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

def muPhi (N : ℕ) : ArithmeticFunction ℝ := (restrictedMoebius N).pdiv totientReal

def correction (N : ℕ) : ArithmeticFunction ℝ := muPhi N*reciprocal

theorem reciprocal_apply (n : ℕ) : reciprocal n = (n : ℝ)⁻¹ := by
  by_cases h : n = 0
  · simp [h]
  · simp [reciprocal,Nat.cast_ne_zero.mpr h,zeta_apply_ne h,id_apply,one_div]

theorem muReciprocal_apply (n : ℕ) :
    muReciprocal n = (ArithmeticFunction.moebius n : ℝ)/(n : ℝ) := by
  simp [muReciprocal,id_apply]

theorem muPhi_apply (N n : ℕ) :
    muPhi N n = if n.Coprime N then
      (ArithmeticFunction.moebius n : ℝ)/(n.totient : ℝ) else 0 := by
  unfold muPhi
  rw [pdiv_apply]
  change (if n.Coprime N then (ArithmeticFunction.moebius n : ℝ) else 0)/
    (n.totient : ℝ) = _
  split_ifs <;> simp

theorem reciprocal_multiplicative : reciprocal.IsMultiplicative :=
  isMultiplicative_zeta.natCast.pdiv isMultiplicative_id.natCast

theorem restrictedMoebius_multiplicative (N : ℕ) :
    (restrictedMoebius N).IsMultiplicative := by
  have hμ : (μ : ArithmeticFunction ℝ).IsMultiplicative := isMultiplicative_moebius.intCast
  refine ⟨by simp [restrictedMoebius],?_⟩
  intro m n hmn
  have he : (ArithmeticFunction.moebius (m*n) : ℝ) =
      (ArithmeticFunction.moebius m : ℝ)*(ArithmeticFunction.moebius n : ℝ) :=
    hμ.map_mul_of_coprime hmn
  change (if (m*n).Coprime N then (ArithmeticFunction.moebius (m*n) : ℝ) else 0) =
    (if m.Coprime N then (ArithmeticFunction.moebius m : ℝ) else 0)*
    (if n.Coprime N then (ArithmeticFunction.moebius n : ℝ) else 0)
  split_ifs <;> simp_all [Nat.coprime_mul_iff_left]

theorem muPhi_multiplicative (N : ℕ) : (muPhi N).IsMultiplicative := by
  have hφ : totientReal.IsMultiplicative := by
    refine ⟨by simp [totientReal],?_⟩
    intro m n h
    simp [totientReal,Nat.totient_mul h]
  exact (restrictedMoebius_multiplicative N).pdiv hφ

theorem correction_multiplicative (N : ℕ) : (correction N).IsMultiplicative :=
  (muPhi_multiplicative N).mul reciprocal_multiplicative

theorem product_pdiv_id (f g : ArithmeticFunction ℝ) :
    f.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)*
      g.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) =
      (f*g).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
  ext n
  rw [ArithmeticFunction.mul_apply,pdiv_apply,ArithmeticFunction.mul_apply,sum_div]
  apply sum_congr rfl
  intro m hm
  have h := (Nat.mem_divisorsAntidiagonal.mp hm).1
  simp only [pdiv_apply,natCoe_apply,id_apply,div_mul_div_comm]
  rw [← Nat.cast_mul,h]

theorem reciprocal_mul_muReciprocal : reciprocal*muReciprocal = 1 := by
  rw [reciprocal,muReciprocal,product_pdiv_id,coe_zeta_mul_coe_moebius]
  ext n
  by_cases hn : n = 1
  · simp [hn,id_apply]
  · simp [ArithmeticFunction.one_apply_ne hn]

theorem muPhi_eq_convolution (N : ℕ) : muPhi N = muReciprocal*correction N := by
  rw [correction]
  calc
    _ = (reciprocal*muReciprocal)*muPhi N := by rw [reciprocal_mul_muReciprocal,one_mul]
    _ = _ := by ac_rfl

theorem mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f*g) (p^k) = ∑ i ∈ range (k+1), f (p^i)*g (p^(k-i)) := by
  let e : ℕ ↪ ℕ := ⟨(p^·),Nat.pow_right_injective hp.one_lt⟩
  have he : (antidiagonal k).map (e.prodMap e) = (p^k).divisorsAntidiagonal := by
    apply le_antisymm (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k)
    intro m hm
    obtain ⟨hmul,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    obtain ⟨i,hi,he1⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro m.2 hmul)
    obtain ⟨j,hj,he2⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left m.1 hmul)
    have hk : i+j = k := (Nat.pow_right_injective hp.one_lt)
      (by change p^(i+j) = p^k; rw [pow_add,← he1,← he2,hmul])
    exact mem_map.mpr ⟨(i,j),mem_antidiagonal.mpr hk,Prod.ext he1.symm he2.symm⟩
  rw [ArithmeticFunction.mul_apply,← he,sum_map,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem muPhi_one (N : ℕ) : muPhi N 1 = 1 := (muPhi_multiplicative N).map_one

theorem muPhi_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    muPhi N p = if p ∣ N then 0 else -1/((p : ℝ)-1) := by
  rw [muPhi_apply,Nat.totient_prime hp,ArithmeticFunction.moebius_apply_prime hp,
    Nat.cast_sub hp.one_le]
  simp only [Nat.cast_one,Int.cast_neg,Int.cast_one,hp.coprime_iff_not_dvd]
  split_ifs <;> simp_all

theorem muPhi_large_prime_pow (N : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    muPhi N (p^k) = 0 := by
  rw [muPhi_apply,ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp only [if_neg (by omega : k ≠ 1),Int.cast_zero,zero_div,ite_self]

theorem correction_prime_pow_step (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    correction N (p^(k+1)) =
      reciprocal (p^(k+1))+muPhi N p*reciprocal (p^k) := by
  rw [correction,mul_apply_prime_pow _ _ hp,sum_range_succ']
  simp only [pow_zero,muPhi_one,one_mul,Nat.sub_zero]
  rw [sum_range_succ']
  have hz : (∑ i ∈ range k,
      muPhi N (p^(i+1+1))*reciprocal (p^(k-(i+1)))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [muPhi_large_prime_pow N hp (by omega),zero_mul]
  simpa [hz] using
    (add_comm (muPhi N p*reciprocal (p^k)) (reciprocal (p^(k+1))))

end
end B33MuPhiAlgebra

end

section

namespace B33MuPhiPrimePowers
open ArithmeticFunction Finset B33MuPhiAlgebra
open scoped Classical
noncomputable section

theorem correction_prime_pow (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    correction N (p^(k+1)) = if p ∣ N then ((p : ℝ)^(k+1))⁻¹
      else -((p : ℝ)^(k+1))⁻¹/((p : ℝ)-1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [correction_prime_pow_step N hp k,muPhi_prime N hp]
  simp only [reciprocal_apply,Nat.cast_pow]
  split_ifs with hb
  · simp
  · rw [pow_succ]
    field_simp [hp0,sub_ne_zero.mpr hp1.ne',pow_ne_zero k hp0]
    ring

def weightedCorrection (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => |correction N n| * (n : ℝ)^(1/4 : ℝ),by simp⟩

theorem weightedCorrection_nonneg (N n : ℕ) : 0 ≤ weightedCorrection N n :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem weightedCorrection_multiplicative (N : ℕ) :
    (weightedCorrection N).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change |correction N 1| * (1 : ℝ)^(1/4 : ℝ) = 1
    rw [(correction_multiplicative N).map_one]
    simp
  · intro m n hmn
    change |correction N (m*n)| * ((m*n : ℕ) : ℝ)^(1/4 : ℝ) =
      (|correction N m| * (m : ℝ)^(1/4 : ℝ))*(|correction N n| * (n : ℝ)^(1/4 : ℝ))
    rw [(correction_multiplicative N).map_mul_of_coprime hmn,abs_mul,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

theorem weightedCorrection_one (N : ℕ) : weightedCorrection N 1 = 1 :=
  (weightedCorrection_multiplicative N).map_one

private theorem weighted_power_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℝ)^k)⁻¹*((p^k : ℕ) : ℝ)^(1/4 : ℝ) =
      ((p : ℝ)^(-(3/4) : ℝ))^k := by
  have hpos : 0 < (p : ℝ)^k := pow_pos (by exact_mod_cast hp.pos) k
  rw [Nat.cast_pow,← Real.rpow_neg_one ((p : ℝ)^k)]
  rw [← Real.rpow_add hpos]
  have he : (-1 : ℝ)+1/4 = -(3/4) := by norm_num
  rw [he,← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

theorem weightedCorrection_prime_pow (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightedCorrection N (p^(k+1)) =
      (if p ∣ N then 1 else 1/((p : ℝ)-1))*
        ((p : ℝ)^(-(3/4) : ℝ))^(k+1) := by
  have hpow : 0 ≤ ((p : ℝ)^(k+1))⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  change |correction N (p^(k+1))| * ((p^(k+1) : ℕ) : ℝ)^(1/4 : ℝ) = _
  rw [correction_prime_pow N hp k]
  split_ifs with hb
  · rw [abs_of_nonneg hpow,one_mul]
    exact weighted_power_identity hp (k+1)
  · rw [abs_div,abs_neg,abs_of_nonneg hpow,abs_of_pos (sub_pos.mpr hp1)]
    calc
      _ = (((p : ℝ)^(k+1))⁻¹*((p^(k+1) : ℕ) : ℝ)^(1/4 : ℝ))/((p : ℝ)-1) := by ring
      _ = _ := by rw [weighted_power_identity hp (k+1)]; ring

end
end B33MuPhiPrimePowers

end

section

namespace B33MuPhiLocalEuler
open ArithmeticFunction Finset B33MuPhiAlgebra B33MuPhiPrimePowers
open scoped Classical
noncomputable section

def ratio (p : ℕ) : ℝ := (p : ℝ)^(-(3/4) : ℝ)
def amplitude (N p : ℕ) : ℝ := if p ∣ N then 1 else 1/((p : ℝ)-1)

theorem ratio_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ ratio p ∧ ratio p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p : ℝ)]
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _,?_⟩
  calc
    _ ≤ (p : ℝ)^(-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg p),← Real.sqrt_eq_rpow]
    _ ≤ _ := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

theorem amplitude_bounds (N : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ amplitude N p ∧ amplitude N p ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold amplitude
  split_ifs
  · norm_num
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · exact (div_le_one (by linarith : 0 < (p : ℝ)-1)).mpr (by linarith)

theorem weighted_local_sum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => weightedCorrection N (p^k)) ∧
      (∑' k : ℕ, weightedCorrection N (p^k)) =
        1+amplitude N p*ratio p/(1-ratio p) := by
  have hr := ratio_bounds hp
  have hr1 : ratio p < 1 := hr.2.trans_lt (by norm_num)
  have hg := summable_geometric_of_lt_one hr.1 hr1
  have he : (fun k : ℕ => weightedCorrection N (p^(k+1))) =
      (fun k : ℕ => (amplitude N p*ratio p)*(ratio p)^k) := by
    funext k
    rw [weightedCorrection_prime_pow N hp k]
    dsimp only [amplitude,ratio]
    rw [pow_succ]
    ring
  have ht : Summable (fun k : ℕ => weightedCorrection N (p^(k+1))) := by
    rw [he]
    exact hg.mul_left _
  have hf : Summable (fun k : ℕ => weightedCorrection N (p^k)) :=
    (summable_nat_add_iff 1).mp ht
  refine ⟨hf,?_⟩
  rw [← hf.sum_add_tsum_nat_add 1]
  simp only [sum_range_one,pow_zero,weightedCorrection_one]
  rw [he,tsum_mul_left,tsum_geometric_of_lt_one hr.1 hr1]
  ring

theorem good_prime_factor_bound (N : ℕ) {p : ℕ} (hp : p.Prime) (hbad : ¬p ∣ N) :
    (∑' k : ℕ, weightedCorrection N (p^k)) ≤ Real.exp (8*(p : ℝ)^(-(3/2) : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr := ratio_bounds hp
  have ha := amplitude_bounds N hp
  have hd : 0 < 1-ratio p := by linarith
  have hap : amplitude N p ≤ 2/(p : ℝ) := by
    simp only [amplitude,if_neg hbad]
    apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ)-1) hp0).mpr
    linarith
  have hpr : (1/(p : ℝ))*ratio p ≤ (p : ℝ)^(-(3/2) : ℝ) := by
    calc
      _ = (p : ℝ)^((-1 : ℝ)-(3/4)) := by
        rw [Real.rpow_sub hp0,Real.rpow_neg_one]
        simp only [ratio,Real.rpow_neg hp0.le,one_div,div_eq_mul_inv,one_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hfrac : amplitude N p*ratio p/(1-ratio p) ≤
      8*(p : ℝ)^(-(3/2) : ℝ) := by
    calc
      _ ≤ (amplitude N p*ratio p)/(1/4 : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg ha.1 hr.1) (by norm_num) (by linarith)
      _ = 4*(amplitude N p*ratio p) := by ring
      _ ≤ 4*((2/(p : ℝ))*ratio p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hap hr.1) (by norm_num)
      _ = 8*((1/(p : ℝ))*ratio p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpr (by norm_num)
  rw [(weighted_local_sum N hp).2]
  calc
    _ ≤ 1+8*(p : ℝ)^(-(3/2) : ℝ) := by linarith
    _ ≤ _ := by linarith [Real.add_one_le_exp (8*(p : ℝ)^(-(3/2) : ℝ))]

theorem bad_prime_factor_bound (N : ℕ) {p : ℕ} (hp : p.Prime) (hbad : p ∣ N) :
    (∑' k : ℕ, weightedCorrection N (p^k)) ≤ 4 := by
  have hr := ratio_bounds hp
  have hd : 0 < 1-ratio p := by linarith
  rw [(weighted_local_sum N hp).2]
  simp only [amplitude,if_pos hbad,one_mul]
  have hh : ratio p/(1-ratio p) ≤ 3 := (div_le_iff₀ hd).mpr (by linarith)
  linarith

end
end B33MuPhiLocalEuler

end

section

namespace B33MuPhiEulerMoment
open ArithmeticFunction Finset B33MuPhiAlgebra B33MuPhiPrimePowers B33MuPhiLocalEuler
open scoped Classical
noncomputable section

def eulerConstant : ℝ := Real.exp (8*∑' n : ℕ, (n : ℝ)^(-(3/2) : ℝ))

theorem eulerConstant_pos : 0 < eulerConstant := Real.exp_pos _

theorem prime_support_factor_bound {N : ℕ} (hN : N ≠ 0) :
    (4 : ℝ)^N.primeFactors.card ≤ (N.divisors.card : ℝ)^2 := by
  have htwo : (2 : ℕ)^N.primeFactors.card ≤ N.divisors.card := by
    rw [Nat.card_divisors hN,← prod_const]
    apply prod_le_prod
    intro p hp
    have hmem := (Nat.mem_primeFactors_of_ne_zero hN).mp hp
    have hpos := hmem.1.factorization_pos_of_dvd hN hmem.2
    omega
  have htwoR : (2 : ℝ)^N.primeFactors.card ≤ (N.divisors.card : ℝ) := by
    exact_mod_cast htwo
  have he : (4 : ℝ)^N.primeFactors.card = ((2 : ℝ)^N.primeFactors.card)^2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2,pow_mul]
  rw [he]
  exact pow_le_pow_left₀ (by positivity) htwoR 2

theorem finite_support_moment (N : ℕ) (hN : N ≠ 0) (S T : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers S) :
    (∑ d ∈ T, weightedCorrection N d) ≤ eulerConstant*(N.divisors.card : ℝ)^2 := by
  let f : ℕ → ℝ := weightedCorrection N
  have hf (n : ℕ) : 0 ≤ f n := weightedCorrection_nonneg N n
  have hf1 : f 1 = 1 := weightedCorrection_one N
  have hmul {a b : ℕ} (h : a.Coprime b) : f (a*b) = f a*f b :=
    (weightedCorrection_multiplicative N).map_mul_of_coprime h
  have hgeom {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) :=
    (weighted_local_sum N hp).1.norm
  obtain ⟨_,hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hgeom hp) S
  have hpure : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  let B := S.filter (fun p => p ∣ N)
  let G := S.filter (fun p => ¬p ∣ N)
  let A : ℕ → ℝ := fun p => if p ∣ N then 4 else Real.exp (8*(p : ℝ)^(-(3/2) : ℝ))
  have hpoint (p : ℕ) (hp : p ∈ S) : (∑' k : ℕ, f (p^k)) ≤ A p := by
    by_cases hb : p ∣ N
    · exact (bad_prime_factor_bound N (hS p hp) hb).trans_eq (by simp [A,hb])
    · exact (good_prime_factor_bound N (hS p hp) hb).trans_eq (by simp [A,hb])
  have hsplit : (∏ p ∈ S, A p) = (4 : ℝ)^B.card*
      Real.exp (8*∑ p ∈ G, (p : ℝ)^(-(3/2) : ℝ)) := by
    have hb : (∏ p ∈ B, A p) = (4 : ℝ)^B.card := by
      calc
        _ = ∏ _p ∈ B, (4 : ℝ) := prod_congr rfl fun p hp => by
          simp only [A,if_pos (mem_filter.mp hp).2]
        _ = _ := prod_const _
    have hg : (∏ p ∈ G, A p) = Real.exp (8*∑ p ∈ G, (p : ℝ)^(-(3/2) : ℝ)) := by
      calc
        _ = ∏ p ∈ G, Real.exp (8*(p : ℝ)^(-(3/2) : ℝ)) := prod_congr rfl fun p hp => by
          simp only [A,if_neg (mem_filter.mp hp).2]
        _ = _ := by rw [← Real.exp_sum,mul_sum]
    rw [← prod_filter_mul_prod_filter_not S (fun p => p ∣ N) A,hb,hg]
  have hpseries : Summable (fun n : ℕ => (n : ℝ)^(-(3/2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum : (∑ p ∈ G, (p : ℝ)^(-(3/2) : ℝ)) ≤
      ∑' n : ℕ, (n : ℝ)^(-(3/2) : ℝ) :=
    hpseries.sum_le_tsum G (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hBsub : B ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpS,hpN⟩ := mem_filter.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero hN).mpr ⟨hS p hpS,hpN⟩
  have hBpow : (4 : ℝ)^B.card ≤ (N.divisors.card : ℝ)^2 := by
    apply le_trans _ (prime_support_factor_bound hN)
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (card_le_card hBsub)
  calc
    (∑ d ∈ T, f d) = ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), f d :=
      (sum_subtype_of_mem f hT).symm
    _ ≤ ∑' d : Nat.factoredNumbers S, f d :=
      hprod.summable.sum_le_tsum _ (fun d _ => hf d)
    _ = ∏ p ∈ S, ∑' k : ℕ, f (p^k) := by rw [hprod.tsum_eq,hpure]
    _ ≤ ∏ p ∈ S, A p := prod_le_prod₀ (fun p _ => tsum_nonneg fun k => hf (p^k)) hpoint
    _ = (4 : ℝ)^B.card*Real.exp (8*∑ p ∈ G, (p : ℝ)^(-(3/2) : ℝ)) := hsplit
    _ ≤ (N.divisors.card : ℝ)^2*eulerConstant :=
      mul_le_mul hBpow (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num)))
        (Real.exp_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem prefix_moment (N : ℕ) (hN : N ≠ 0) (U : ℕ) :
    (∑ d ∈ Icc 1 U, |correction N d| * (d : ℝ)^(1/4 : ℝ)) ≤
      eulerConstant*(N.divisors.card : ℝ)^2 := by
  let S := (range (U+1)).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2
  have hT (d : ℕ) (hd : d ∈ Icc 1 U) : d ∈ Nat.factoredNumbers S := by
    have hd' := mem_Icc.mp hd
    refine ⟨by omega,?_⟩
    intro p hp
    have hp' : p ∈ d.primeFactors := by simpa using hp
    have hprime := (Nat.mem_primeFactors_of_ne_zero (by omega : d ≠ 0)).mp hp'
    have hle : p ≤ d := Nat.le_of_dvd (by omega : 0 < d) hprime.2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hprime.1⟩
  exact finite_support_moment N hN S (Icc 1 U) hS hT

end
end B33MuPhiEulerMoment

end

section

namespace B33MuPhiConvolution
open ArithmeticFunction Finset B33MuPhiAlgebra B33MuPhiEulerMoment
open scoped Classical
noncomputable section

theorem convolution_prefix (f g : ArithmeticFunction ℝ) (U : ℕ) :
    (∑ n ∈ Icc 1 U, (f*g) n) =
      ∑ d ∈ Icc 1 U, f d * (∑ m ∈ Icc 1 (U/d), g m) := by
  simp_rw [ArithmeticFunction.mul_apply,Finset.mul_sum]
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun a _ => ⟨a.2.1,a.2.2⟩)
  · intro a ha
    obtain ⟨hn,hdm⟩ := mem_sigma.mp ha
    have hn' := mem_Icc.mp hn
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hdm).1
    have hd : 0 < a.2.1 := by nlinarith
    have hm : 0 < a.2.2 := by nlinarith
    have hdU : a.2.1 ≤ U := by nlinarith
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hdU⟩,
      mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩⟩
  · intro a ha b hb heq
    obtain ⟨n,d,m⟩ := a
    obtain ⟨k,e,l⟩ := b
    simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
    obtain ⟨rfl,rfl⟩ := heq
    have hn := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
    have hk := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hb).2).1
    have he : n = k := hn.symm.trans hk
    subst k
    rfl
  · intro b hb
    obtain ⟨d,m⟩ := b
    obtain ⟨hd,hm⟩ := mem_sigma.mp hb
    have hd' := mem_Icc.mp hd
    have hm' := mem_Icc.mp hm
    have hp : 0 < d*m := Nat.mul_pos hd'.1 hm'.1
    have hu : d*m ≤ U := by
      have hh := (Nat.le_div_iff_mul_le hd'.1).mp hm'.2
      simpa only [mul_comm] using hh
    refine ⟨⟨d*m,(d,m)⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.ne_of_gt hp⟩⟩,rfl⟩
  · intro a ha
    rfl

theorem quotient_decay {U d : ℕ} (hU : 0 < U) (hd : 0 < d) :
    (((U/d+1 : ℕ) : ℝ))^(-(1/4) : ℝ) ≤
      (U : ℝ)^(-(1/4) : ℝ)*(d : ℝ)^(1/4 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have hlt : U < (U/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hle : (U : ℝ)/(d : ℝ) ≤ ((U/d+1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hdR).mpr
    exact_mod_cast hlt.le
  calc
    _ ≤ ((U : ℝ)/(d : ℝ))^(-(1/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hUR hdR) hle (by norm_num)
    _ = _ := by rw [Real.div_rpow hUR.le hdR.le,Real.rpow_neg hdR.le,div_inv_eq_mul]

theorem restricted_prefix_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N U : ℕ, N ≠ 0 → 0 < U →
      |∑ n ∈ Icc 1 U, muPhi N n| ≤
        C*(U : ℝ)^(-(1/4) : ℝ)*(N.divisors.card : ℝ)^2 := by
  obtain ⟨C,hC,hmu⟩ := B33MobiusReciprocalTail.real_reciprocal_bound hRH
  refine ⟨C*eulerConstant,mul_pos hC eulerConstant_pos,?_⟩
  intro N U hN hU
  have heq : (∑ n ∈ Icc 1 U, muPhi N n) =
      ∑ d ∈ Icc 1 U, correction N d*
        (∑ m ∈ Icc 1 (U/d), (ArithmeticFunction.moebius m : ℝ)/(m : ℝ)) := by
    rw [muPhi_eq_convolution,mul_comm,convolution_prefix]
    simp only [muReciprocal_apply]
  rw [heq]
  calc
    _ ≤ ∑ d ∈ Icc 1 U, |correction N d*
        (∑ m ∈ Icc 1 (U/d), (ArithmeticFunction.moebius m : ℝ)/(m : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 U, |correction N d| *
        (C*((U : ℝ)^(-(1/4) : ℝ)*(d : ℝ)^(1/4 : ℝ))) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (hmu (U/d)).trans
        (mul_le_mul_of_nonneg_left (quotient_decay hU (mem_Icc.mp hd).1) hC.le)
    _ = (C*(U : ℝ)^(-(1/4) : ℝ))*
        (∑ d ∈ Icc 1 U, |correction N d| * (d : ℝ)^(1/4 : ℝ)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ (C*(U : ℝ)^(-(1/4) : ℝ))*
        (eulerConstant*(N.divisors.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (prefix_moment N hN U) (by positivity)
    _ = _ := by ring

end
end B33MuPhiConvolution

end

section

namespace B33MuPhiPrincipalDecay
open Finset Filter B33MuPhiAlgebra B33MuPhiConvolution B33RHKernelMain
open scoped Topology Classical
noncomputable section

def coefficient (N T : ℕ) : ℂ :=
  ∑ e ∈ (Ioc 0 T).filter (fun e => e.Coprime N),
    (ArithmeticFunction.moebius e : ℂ)/(e.totient : ℂ)

theorem coefficient_eq_real (N T : ℕ) : coefficient N T =
    ((∑ n ∈ Icc 1 T, muPhi N n : ℝ) : ℂ) := by
  have hset : Ioc 0 T = Icc 1 T := by ext n; simp; omega
  unfold coefficient
  rw [hset,sum_filter]
  push_cast
  apply sum_congr rfl
  intro n hn
  rw [muPhi_apply]
  split_ifs <;> push_cast <;> rfl

theorem U_negative_quarter {n : ℕ} (hn : 0 < n)
    (hlarge : 2 ≤ (n : ℝ)^(1/16 : ℝ)) :
    (U n : ℝ)^(-(1/4) : ℝ) ≤ 2*(n : ℝ)^(-(1/64) : ℝ) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : (0 : ℝ) < (n : ℝ)^(1/16 : ℝ)/2 := by positivity
  have hfloor : (n : ℝ)^(1/16 : ℝ)/2 ≤ (U n : ℝ) :=
    B33ScaleFacts.floor_ge_half hlarge
  have htwo : (2 : ℝ)^(1/4 : ℝ) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  calc
    _ ≤ ((n : ℝ)^(1/16 : ℝ)/2)^(-(1/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hbase hfloor (by norm_num)
    _ = (n : ℝ)^(-(1/64) : ℝ)*(2 : ℝ)^(1/4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul hx.le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul]
      norm_num
    _ ≤ (n : ℝ)^(-(1/64) : ℝ)*2 :=
      mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = _ := by ring

theorem eventually_principal_decay (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖coefficient n (U n)‖ ≤ C*(n : ℝ)^(-(1/128) : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := restricted_prefix_bound hRH
  obtain ⟨D,hD,hdiv⟩ := B33ScaleLoss.divisor_root_constant 256 (by norm_num)
  refine ⟨2*C*D^2,by positivity,?_⟩
  have hxlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ)^(1/16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)).comp
      tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 2
  filter_upwards [hxlarge,eventually_gt_atTop (0 : ℕ)] with n hlarge hn
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : 0 < U n := Nat.floor_pos.mpr (by linarith)
  have hτ : (n.divisors.card : ℝ)^2 ≤ D^2*(n : ℝ)^(1/128 : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) (hdiv n hn) 2).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [coefficient_eq_real,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ C*(U n : ℝ)^(-(1/4) : ℝ)*(n.divisors.card : ℝ)^2 :=
      hbound n (U n) (Nat.ne_of_gt hn) hU
    _ ≤ C*(2*(n : ℝ)^(-(1/64) : ℝ))*(D^2*(n : ℝ)^(1/128 : ℝ)) := by
      gcongr
      exact U_negative_quarter hn hlarge
    _ = _ := by
      rw [show (-(1/128) : ℝ) = -(1/64)+1/128 by norm_num,Real.rpow_add hx]
      ring

end
end B33MuPhiPrincipalDecay

end

section

namespace B33HighPrimeRoughPrincipalDecay

open Filter Finset B33HighPrimeRoughPrincipalSource B33HighPrimeRoughPrincipalFactor
open B33CenteredMixed
open B33RHKernelMain (L)
noncomputable section

theorem principal_log_saving (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ Q : Finset ℕ,Q ⊆ smallPrimes n →
      ‖(2:ℂ)*coefficient n*(principalMass n Q:ℂ)‖ ≤ (n:ℝ)/(L n)^A := by
  obtain ⟨C,hC,hdecay⟩ := B33MuPhiPrincipalDecay.eventually_principal_decay hRH
  filter_upwards [hdecay,B33LogPower.eventually_log_le_rpow (4+A)
    (s:=1/128) (c:=1/(4*C)) (by norm_num) (by positivity),eventually_ge_atTop (1:ℕ)]
    with n hd hl hn
  intro Q hQ
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have heq : coefficient n=B33MuPhiPrincipalDecay.coefficient n (B33RHKernelMain.U n) := by
    unfold B33HighPrimeRoughPrincipalFactor.coefficient B33MuPhiPrincipalDecay.coefficient
    rfl
  have hc : ‖coefficient n‖ ≤ C*(n:ℝ)^(-1/128:ℝ) := by
    rw [heq]
    simpa only [neg_div] using hd
  obtain ⟨hm₀,hm⟩ := mass_bound n Q hn hQ
  have hh : ‖(2:ℂ)*coefficient n*(principalMass n Q:ℂ)‖ ≤
      (4*C)*(n:ℝ)*(n:ℝ)^(-1/128:ℝ)*(L n)^4 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm₀]
    calc
      _ ≤ (2*(C*(n:ℝ)^(-1/128:ℝ)))*(2*(n:ℝ)*(L n)^4) := by gcongr
      _ = _ := by ring
  apply hh.trans
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = ((4*C)*(n:ℝ)*(n:ℝ)^(-1/128:ℝ))*(L n)^(4+A) := by rw [pow_add]; ring
    _ ≤ ((4*C)*(n:ℝ)*(n:ℝ)^(-1/128:ℝ))*((1/(4*C))*(n:ℝ)^(1/128:ℝ)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by
      rw [show ((4*C)*(n:ℝ)*(n:ℝ)^(-1/128:ℝ))*((1/(4*C))*(n:ℝ)^(1/128:ℝ))=
        (n:ℝ)*((n:ℝ)^(-1/128:ℝ)*(n:ℝ)^(1/128:ℝ)) by field_simp <;> ring]
      rw [←Real.rpow_add hn₀]
      norm_num

theorem source_geometry_log (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ Q : Finset ℕ,Q ⊆ smallPrimes n →
      ‖source n Q-(geometry n Q:ℂ)‖ ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [principal_log_saving hRH A] with n hn
  intro Q hQ
  have he : source n Q-(geometry n Q:ℂ)= -((2:ℂ)*coefficient n*(principalMass n Q:ℂ)) := by
    rw [source_split n Q hQ]
    ring
  rw [he,norm_neg]
  exact hn Q hQ

theorem source_geometry_small (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ Q : Finset ℕ,Q ⊆ smallPrimes n →
      ‖source n Q-(geometry n Q:ℂ)‖ ≤ ε*(n:ℝ) := by
  have he : ∀ᶠ n : ℕ in atTop,1/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1/ε)
  filter_upwards [source_geometry_log hRH 1,he] with n hn hlog
  intro Q hQ
  apply (hn Q hQ).trans
  simp only [pow_one]
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  apply (div_le_iff₀ hL).mpr
  have hh : 1 ≤ ε*L n := by
    have h : 1/ε ≤ L n := by unfold L; linarith only [hlog]
    simpa only [mul_comm] using (div_le_iff₀ hε).mp h
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n : (0:ℝ)≤n)]

end
end B33HighPrimeRoughPrincipalDecay

end

section

namespace B33HighPrimeRoughGeometrySupport

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33RoughDivisorSource B33RoughSourceReduction B33RoughCommonOne
open B33HighPrimeRoughPrincipalSource
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem rough_mul_prime (U p u : ℕ) (hp : p.Prime) (hpU : U<p) :
    primeRough U (p*u) ↔ primeRough U u := by
  constructor
  · intro h r hr hrU hru
    exact h r hr hrU (hru.trans (dvd_mul_left u p))
  · intro h r hr hrU hru
    rcases hr.dvd_mul.mp hru with hrp | hru
    · have he := (Nat.dvd_prime hp).mp hrp
      rcases he with he | he
      · exact hr.ne_one he
      · exact (not_le_of_gt hpU) (he ▸ hrU)
    · exact h r hr hrU hru

theorem row_large_square (n q p u : ℕ) (hn : 1 ≤ n) (hp : p ∈ largePrimes n)
    (hm : rowMask n q p u) : n<p^2 := by
  have hp₀ := (large_specs hp).1.pos
  have hb : (n:ℝ)^(9/16-1/256+1/4096:ℝ) < ((2^p.log2:ℕ):ℝ) :=
    lt_of_not_ge hm.2.2
  have hpD : ((2^p.log2:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.log2_self_le hp₀.ne'
  have hs : Real.sqrt (n:ℝ) < p := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)).trans_lt
      (hb.trans_le hpD)
  have hs₀ := Real.sqrt_nonneg (n:ℝ)
  have hs₂ := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hpr : (0:ℝ)<p := by exact_mod_cast hp₀
  exact_mod_cast (show (n:ℝ)<(p:ℝ)^2 by nlinarith only [hs,hs₀,hs₂,hpr])

def primesAt (n q b : ℕ) : Finset ℕ :=
  (largePrimes n).filter (fun p => p ∣ n-q*b ∧ rowMask n q p ((n-q*b)/p))

theorem primesAt_card (n q b : ℕ) (hn : 1 ≤ n) (hqb : q*b<n) :
    (primesAt n q b).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨hpP,hpd,hpm⟩ := mem_filter.mp hp
  obtain ⟨hrP,hrd,hrm⟩ := mem_filter.mp hr
  exact B33RoughRow.unique_large_prime (Nat.sub_pos_of_lt hqb) (Nat.sub_le _ _)
    (large_specs hpP).1 (large_specs hrP).1
    (row_large_square n q p _ hn hpP hpm) (row_large_square n q r _ hn hrP hrm) hpd hrd

theorem prime_log_bound (n p : ℕ) (hp : p ∈ largePrimes n) : vonMangoldt p ≤ L n := by
  have hs := large_specs hp
  have hl := Real.log_le_log (by exact_mod_cast hs.1.pos : (0:ℝ)<p)
    (by exact_mod_cast hs.2.2.2 : (p:ℝ)≤n)
  exact vonMangoldt_le_log.trans (by unfold L; linarith only [hl])

theorem prime_mass (n q b : ℕ) (hn : 1 ≤ n) (hqb : q*b<n) :
    (∑ p ∈ primesAt n q b,vonMangoldt p) ≤ L n := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ ∑ _p ∈ primesAt n q b,L n :=
      sum_le_sum (fun p hp => prime_log_bound n p (mem_filter.mp hp).1)
    _ = ((primesAt n q b).card:ℝ)*L n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1*L n := mul_le_mul_of_nonneg_right (by exact_mod_cast primesAt_card n q b hn hqb) hL
    _ = _ := one_mul _

theorem signed_other (n q b p : ℕ) (hqb : q*b<n) (hp : p ∈ largePrimes n)
    (hpd : p ∣ n-q*b) :
    indicator n ((n-q*b)/p)*
      (∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
        if e ∣ b then (moebius e:ℝ) else 0)=
      indicator n ((n-q*b)/p)*B33TrueShift.trunc (U n) (b:ℤ) := by
  by_cases hu : primeRough (U n) ((n-q*b)/p)
  · have hm : primeRough (U n) (n-q*b) := by
      rw [←Nat.mul_div_cancel' hpd]
      exact (rough_mul_prime (U n) p _ (large_specs hp).1 (large_specs hp).2.1).mpr hu
    have hN : q*b+(n-q*b)=n := Nat.add_sub_of_le hqb.le
    have he := complete_other_trunc n q b (n-q*b) (U n) hN hm
    have hf : (∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),
        if e ∣ b then (moebius e:ℝ) else 0)=
        ∑ e ∈ Ioc 0 (U n),if e ∣ b ∧ e.Coprime n then (moebius e:ℝ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro e he
      by_cases hc : e.Coprime n <;> by_cases hd : e ∣ b <;> simp [hc,hd]
    rw [hf,he]
  · simp only [indicator,hu,ite_false,zero_mul]

end
end B33HighPrimeRoughGeometrySupport

end

section

namespace B33HighPrimeRoughGeometryReindex

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33RoughDivisorSource B33RoughSourceReduction B33RoughCommonOne B33BoundaryReindex
open B33FrozenGridMasks B33HighPrimeRoughPrincipalSource B33HighPrimeRoughGeometrySupport
open scoped Classical
noncomputable section

theorem hit_line_reindex (n q e p : ℕ) (hq : 0<q) (he : 0<e) (hp : 0<p)
    (hc : e.Coprime n) :
    (∑ u ∈ (Ioc 0 n).filter (rowMask n q p),indicator n u*
      (if ((q*e:ℕ):ℤ) ∣ (n:ℤ)-(p:ℤ)*u then 1 else 0))=
      ∑ b ∈ Ioc 0 n,if q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧
        rowMask n q p ((n-q*b)/p) then indicator n ((n-q*b)/p) else 0 := by
  have hg : common n e=1 := hc.symm.gcd_eq_one
  calc
    _ = ∑ u ∈ geoTerms n q e p (rowMask n q p),indicator n (common n e*u) := by
      unfold geoTerms cofactors congruent modulus residue
      rw [hg]
      simp only [Nat.div_one,one_mul,sum_filter]
      apply sum_congr rfl
      intro u hu
      by_cases hm : rowMask n q p u
      · have hlt : p*u<n := by
          simpa only [common,Nat.gcd_one_right,one_mul] using sharp_lt (grid_sharp hm.1)
        by_cases hd : ((q*e:ℕ):ℤ) ∣ (n:ℤ)-(p:ℤ)*u <;> simp [hm,hlt,hd]
      · simp only [hm,and_false,false_and,ite_false]
    _ = ∑ b ∈ otherTerms n q e p (rowMask n q p),indicator n ((n-q*b)/p) :=
      B33BoundaryReindex.geometry hq he hp (rowMask n q p) (indicator n)
    _ = _ := by
      unfold otherTerms
      rw [hg]
      simp only [Nat.div_one,one_dvd,true_and,sum_filter]

theorem hit_row_reindex (n q e : ℕ) (hq : 0<q) (he : 0<e) (hc : e.Coprime n) :
    hitRow n q e=∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
      ∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p)*
        (if e ∣ b then 1 else 0) := by
  calc
    _ = ∑ p ∈ largePrimes n,vonMangoldt p*
        ∑ b ∈ Ioc 0 n,if q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧
          rowMask n q p ((n-q*b)/p) then indicator n ((n-q*b)/p) else 0 := by
      unfold hitRow
      apply sum_congr rfl
      intro p hp
      simp only [mul_assoc]
      rw [←mul_sum]
      apply congrArg (fun z : ℝ => vonMangoldt p*z)
      exact hit_line_reindex n q e p hq he (B33FrozenGridReduction.large_specs hp).1.pos hc
    _ = ∑ b ∈ Ioc 0 n,∑ p ∈ largePrimes n,vonMangoldt p*
        (if q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧ rowMask n q p ((n-q*b)/p)
          then indicator n ((n-q*b)/p) else 0) := by
      simp only [mul_sum]
      exact sum_comm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b hb
      by_cases hqb : q*b<n
      · rw [if_pos hqb]
        unfold primesAt
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases hd : e ∣ b <;> by_cases hpD : p ∣ n-q*b <;>
          by_cases hm : rowMask n q p ((n-q*b)/p) <;> simp [hqb,hd,hpD,hm]
      · simp only [hqb,false_and,ite_false,mul_zero,sum_const_zero]

theorem geometry_expansion (n : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ smallPrimes n) :
    B33HighPrimeRoughPrincipalSource.geometry n Q=2*∑ q ∈ Q,vonMangoldt q*
      ∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),B33TrueShift.trunc (U n) (b:ℤ)*
        ∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p) := by
  unfold B33HighPrimeRoughPrincipalSource.geometry
  apply congrArg (fun z : ℝ => 2*z)
  apply sum_congr rfl
  intro q hqQ
  apply congrArg (fun z : ℝ => vonMangoldt q*z)
  have hq : 0<q := (B33FrozenGridReduction.small_specs (hQ hqQ)).1.pos
  calc
    _ = ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
        ∑ p ∈ primesAt n q b,(moebius e:ℝ)*(vonMangoldt p*indicator n ((n-q*b)/p)*
          (if e ∣ b then 1 else 0)) := by
      apply sum_congr rfl
      intro e he
      rw [hit_row_reindex n q e hq (mem_Ioc.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2]
      simp only [mul_sum]
    _ = ∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),∑ p ∈ primesAt n q b,
        vonMangoldt p*(indicator n ((n-q*b)/p)*
          ∑ e ∈ (Ioc 0 (U n)).filter (fun e => e.Coprime n),if e ∣ b then (moebius e:ℝ) else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro e he
      split_ifs <;> ring
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hs := mem_filter.mp hp
      rw [signed_other n q b p (mem_filter.mp hb).2 hs.1 hs.2.1]
      ring

end
end B33HighPrimeRoughGeometryReindex

end

section

namespace B33HighPrimeRoughGeometryBound

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33RoughSourceReduction B33HighPrimeRoughPrincipalSource
open B33HighPrimeRoughGeometrySupport B33HighPrimeRoughGeometryReindex
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def roughMass (n : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
    |B33TrueShift.trunc (U n) (b:ℤ)| * indicator n (n-q*b)

theorem indicator_quotient (n p m : ℕ) (hp : p ∈ largePrimes n) (hpd : p ∣ m) :
    indicator n (m/p)=indicator n m := by
  have hr : B33RoughCommonOne.primeRough (U n) m ↔ B33RoughCommonOne.primeRough (U n) (m/p) := by
    simpa only [Nat.mul_div_cancel' hpd] using
      rough_mul_prime (U n) p (m/p) (large_specs hp).1 (large_specs hp).2.1
  simp only [indicator,hr]

theorem prime_indicator_mass (n q b : ℕ) (hn : 1 ≤ n) (hqb : q*b<n) :
    0 ≤ (∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p)) ∧
      (∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p)) ≤
        indicator n (n-q*b)*L n := by
  have hi : 0 ≤ indicator n (n-q*b) := by unfold indicator; split_ifs <;> norm_num
  have he : (∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p))=
      indicator n (n-q*b)*∑ p ∈ primesAt n q b,vonMangoldt p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpP,hpd,hm⟩ := mem_filter.mp hp
    rw [indicator_quotient n p (n-q*b) hpP hpd,mul_comm]
  rw [he]
  exact ⟨mul_nonneg hi (sum_nonneg (fun p hp => vonMangoldt_nonneg)),
    mul_le_mul_of_nonneg_left (prime_mass n q b hn hqb) hi⟩

theorem geometry_bound (n : ℕ) (Q : Finset ℕ) (hn : 1 ≤ n) (hQ : Q ⊆ smallPrimes n) :
    |geometry n Q| ≤ 2*L n*roughMass n Q := by
  have hrow (q : ℕ) :
      |∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),B33TrueShift.trunc (U n) (b:ℤ)*
          ∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p)| ≤
        L n*∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
          |B33TrueShift.trunc (U n) (b:ℤ)| * indicator n (n-q*b) := by
    apply (abs_sum_le_sum_abs _ _).trans
    conv_rhs => rw [mul_sum]
    apply sum_le_sum
    intro b hb
    have hp := prime_indicator_mass n q b hn (mem_filter.mp hb).2
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _)).trans_eq (by ring)
  rw [geometry_expansion n Q hQ,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ 2*∑ q ∈ Q,|vonMangoldt q*(∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
        B33TrueShift.trunc (U n) (b:ℤ)*∑ p ∈ primesAt n q b,vonMangoldt p*indicator n ((n-q*b)/p))| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2*∑ q ∈ Q,vonMangoldt q*(L n*∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
        |B33TrueShift.trunc (U n) (b:ℤ)| * indicator n (n-q*b)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro q hq
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (hrow q) vonMangoldt_nonneg
    _ = 2*(L n*roughMass n Q) := by
      apply congrArg (fun z : ℝ => 2*z)
      unfold roughMass
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by ring

theorem geometry_complex_bound (n : ℕ) (Q : Finset ℕ) (hn : 1 ≤ n) (hQ : Q ⊆ smallPrimes n) :
    ‖(geometry n Q:ℂ)‖ ≤ 2*L n*roughMass n Q := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using geometry_bound n Q hn hQ

end
end B33HighPrimeRoughGeometryBound

end

section

namespace B33RoughBoxRows

open Finset ArithmeticFunction B33RoughDivisorSource B33RoughSourceReduction
open B33FrozenData B33CenteredMixed B33MixedConductorForm B33FrozenGridMasks
open B33FrozenGridReduction B33SelectorMaskSource B33FrozenRectangles
open B33OriginalDyadicSource B33FineAtCommonRectangle B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def boxRow (n q e H j k P : ℕ) : ℂ :=
  B33HighPrimeRectangleGRH.rectangle n q e H j k P
    (cofactorBox n 1 H j k) (fun u => (indicator n u:ℂ))

theorem row_by_boxes (n q e : ℕ) (hH : 0 < mesh n) :
    row n q e=∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
      selector (highChoice n 70) ip j*boxRow n q e (mesh n) j k (2^ip) := by
  let f := fun p u => (vonMangoldt p:ℂ)*(indicator n u:ℂ)*
    B33CenteredRectangleKernel.error (q*e) n p (u:ℤ)
  let W := fun p u => if highChoice n 70 p.log2 u.log2 then f p u else 0
  have hrow : row n q e=∑ p ∈ largePrimes n,
      ∑ u ∈ (B33BoundaryReindex.cofactors n 1).filter (grid n (mesh n) q 1 p),W p u := by
    unfold row B33BoundaryReindex.cofactors
    simp only [common,Nat.gcd_one_right,Nat.div_one,sum_filter,rowMask]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro u hu
    dsimp only [W,f]
    by_cases hg : grid n (mesh n) q 1 p u <;>
      by_cases hc : highChoice n 70 p.log2 u.log2 <;>
      simp only [hg,hc,and_true,and_false,ite_true,ite_false]
  rw [hrow,point_grid_sum n q 1 (mesh n) (by norm_num) hH W]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  have hpSub : primeBox n q (mesh n) j k ⊆ Ioc 0 n := by
    intro p hp
    have hs := large_specs (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.2⟩
  rw [sum_by_dyadic n (primeBox n q (mesh n) j k) hpSub]
  apply sum_congr rfl
  intro ip hip
  have hX : uCell n 1 (mesh n) j k=cofactorBox n 1 (mesh n) j k := by
    simp only [uCell,cofactorsAt,cofactorBox,band,common,Nat.gcd_one_right,one_mul]
  have hP : (primeBox n q (mesh n) j k).filter (fun p => p ∈ box ip)=
      B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k (2^ip) := rfl
  rw [hX,hP]
  unfold boxRow B33HighPrimeRectangleGRH.rectangle B33RectangleEnergy.rectangle
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hpPos : 0 < p := (by positivity : (0:ℕ) < 2^ip).trans_le
    (mem_Ico.mp (mem_filter.mp hp).2).1
  have hpLog := (log2_eq_iff_box hpPos).2 (mem_filter.mp hp).2
  have huLog : u.log2=j := by
    simpa only [one_mul] using (mem_filter.mp (mem_filter.mp hu).1).2
  dsimp only [W,f]
  rw [hpLog,huLog]
  unfold selector
  split_ifs <;> simp only [one_mul,zero_mul]

end
end B33RoughBoxRows

end

section

namespace B33RoughBoxSupport

open Finset Filter Real ArithmeticFunction B33FrozenData B33CenteredMixed
open B33FrozenGridMasks B33MovingBoundaryGrid B33FrozenGridReduction
open B33SelectorMaskSource B33OriginalDyadicSource B33FineAtCommonRectangle
open B33HighPrimeGRHAggregation B33RoughSourceReduction B33RoughBoxRows
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem actual_pair_support (n q H j k ip p u : ℕ) (hn : 1 ≤ n)
    (hc : highChoice n 70 ip j)
    (hp : p ∈ B33DyadicPrimeWindow.primes n q (2^j) H k (2^ip))
    (hu : u ∈ cofactorBox n 1 H j k) :
    u ≤ B33RankinOriginalN.cofactorMax n ∧ (2^ip)*u<n := by
  have hband : u ∈ band n 1 := by
    simpa only [band,B33MixedConductorForm.common,Nat.gcd_one_right] using
      (mem_filter.mp (mem_filter.mp hu).1).1
  have huLog : u.log2=j := by
    simpa only [one_mul] using (mem_filter.mp (mem_filter.mp hu).1).2
  have huCell : cell (2^j) H u=k := by simpa only [one_mul] using (mem_filter.mp hu).2
  have hgrid : grid n H q 1 p u := by
    refine ⟨hband,?_⟩
    simpa only [B33MixedConductorForm.common,Nat.gcd_one_right,one_mul,dyadic,huLog,huCell] using
      (mem_filter.mp (mem_filter.mp hp).1).2
  have hprod : p*u<n := by
    simpa only [B33MixedConductorForm.common,Nat.gcd_one_right,one_mul] using sharp_lt (grid_sharp hgrid)
  have hPp : 2^ip ≤ p := (mem_Ico.mp (mem_filter.mp hp).2).1
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hbase : (n:ℝ)^(9/16-1/256+1/4096:ℝ)<((2^ip:ℕ):ℝ) := lt_of_not_ge hc.2
  have hPpR : ((2^ip:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast hPp
  have hprodR : (p:ℝ)*(u:ℝ)<n := by exact_mod_cast hprod
  have hpa : (n:ℝ)^(9/16-1/256+1/4096:ℝ)*(u:ℝ)<n :=
    (mul_le_mul_of_nonneg_right (hbase.trans_le hPpR).le (Nat.cast_nonneg u)).trans_lt hprodR
  have hid : (n:ℝ)^(9/16-1/256+1/4096:ℝ)*(n:ℝ)^(7/16+15/4096:ℝ)=n := by
    rw [←Real.rpow_add hn₀]
    norm_num
  refine ⟨Nat.le_floor (le_of_lt ?_), (Nat.mul_le_mul_right u hPp).trans_lt hprod⟩
  apply (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hn₀ (9/16-1/256+1/4096:ℝ))).mp
  rwa [hid]

theorem actual_box_support (n q H j k ip : ℕ) (hn : 1 ≤ n)
    (hc : highChoice n 70 ip j)
    (hp : (B33DyadicPrimeWindow.primes n q (2^j) H k (2^ip)).Nonempty) :
    cofactorBox n 1 H j k ⊆ Ioc 0 (min (B33RankinOriginalN.cofactorMax n) (n/(2^ip))) := by
  obtain ⟨p,hp⟩ := hp
  intro u hu
  have hs := actual_pair_support n q H j k ip p u hn hc hp hu
  have hu₀ : 0 < u := (Nat.zero_le _).trans_lt
    (by simpa only [Nat.div_one] using (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1)
  exact mem_Ioc.mpr ⟨hu₀,le_min hs.1 ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^ip)).mpr
    (by simpa only [mul_comm] using hs.2.le))⟩

theorem source_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n D H j k ip : ℕ) (S : Finset (ℕ×ℕ)),
      1 ≤ n → 16 ≤ 2^ip → D ≤ 2^ip → highChoice n 70 ip j →
      (∀ z ∈ S,z.2 ∈ smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧ z.1.Coprime n ∧ z.2*z.1 ≤ D) →
      ‖B33HighPrimeGRHAggregation.source n H j k (2^ip) S (cofactorBox n 1 H j k)
        (fun u => (indicator n u:ℂ))‖ ≤ (2*K)*(L n)^5*
        ((D:ℝ)*Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*
          Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*Real.sqrt (D:ℝ)) := by
  obtain ⟨K,hK,hb⟩ := B33HighPrimeGRHAggregation.source_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n D H j k ip S hn hP hDP hc hS
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  by_cases hne : ∃ z ∈ S,(B33DyadicPrimeWindow.primes n z.2 (2^j) H k (2^ip)).Nonempty
  · obtain ⟨z,hz,hzP⟩ := hne
    let t := min (B33RankinOriginalN.cofactorMax n) (n/(2^ip))
    have hPt : (2*(2^ip))*t ≤ 4*n := calc
      _ = 2*((2^ip)*t) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left (2^ip) (min_le_right _ _)).trans
        (Nat.mul_div_le n (2^ip)))
      _ ≤ _ := by omega
    exact hb n D H j k (2^ip) t (B33RankinOriginalN.cofactorMax n) S _ _ hn hP hDP hS
      (fun _ h => h) (actual_box_support n z.2 H j k ip hn hc hzP)
      (fun u _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using indicator_norm n u)
      (min_le_left _ _) hPt
  · have hz : B33HighPrimeGRHAggregation.source n H j k (2^ip) S (cofactorBox n 1 H j k)
        (fun u => (indicator n u:ℂ))=0 := by
      unfold B33HighPrimeGRHAggregation.source
      apply sum_eq_zero
      intro z hz
      have he : B33DyadicPrimeWindow.primes n z.2 (2^j) H k (2^ip)=∅ :=
        not_nonempty_iff_eq_empty.mp (fun hp => hne ⟨z,hz,hp⟩)
      simp only [B33HighPrimeRectangleGRH.rectangle,B33RectangleEnergy.rectangle,he,
        sum_empty,mul_zero]
    rw [hz,norm_zero]
    positivity

end
end B33RoughBoxSupport

end

section

namespace B33RoughGRHScale

open Finset Filter Real B33FrozenData B33HighPrimeGRHAggregation
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def topCut (n B : ℕ) : ℕ := ⌊Real.sqrt (n:ℝ)/(L n)^B⌋₊

def topPrimeCut (n B : ℕ) : ℕ := ⌊(n:ℝ)^(7/16:ℝ)/(L n)^B⌋₊

theorem small_q_conductor (n B q e : ℕ) (hn : 1 ≤ n)
    (hq : q ≤ topPrimeCut n B) (he : e ≤ U n) : q*e ≤ topCut n B := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hq' : (q:ℝ) ≤ (n:ℝ)^(7/16:ℝ)/(L n)^B :=
    (by exact_mod_cast hq : (q:ℝ) ≤ (topPrimeCut n B:ℝ)).trans (Nat.floor_le (by positivity))
  have he' : (e:ℝ) ≤ (n:ℝ)^(1/16:ℝ) :=
    (by exact_mod_cast he : (e:ℝ) ≤ (U n:ℝ)).trans (Nat.floor_le (by positivity))
  apply Nat.le_floor
  calc
    ((q*e:ℕ):ℝ) = (q:ℝ)*e := by push_cast; rfl
    _ ≤ ((n:ℝ)^(7/16:ℝ)/(L n)^B)*(n:ℝ)^(1/16:ℝ) :=
      mul_le_mul hq' he' (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div,←Real.rpow_add hn₀,Real.sqrt_eq_rpow]; norm_num

theorem high_p_conductor (n D ip j : ℕ) (hn : 256 ≤ n)
    (hD : (D:ℝ) ≤ Real.sqrt (n:ℝ)) (hc : B33SelectorMaskSource.highChoice n 70 ip j) :
    16 ≤ 2^ip ∧ D ≤ 2^ip := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs : Real.sqrt (n:ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hp : Real.sqrt (n:ℝ)<((2^ip:ℕ):ℝ) := hs.trans_lt (lt_of_not_ge hc.2)
  have h16 : (16:ℝ) ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  constructor
  · exact_mod_cast (h16.trans hp.le)
  · exact_mod_cast (hD.trans hp.le)

theorem short_length_root (n D : ℕ) (hn : 1 ≤ n) (hD : (D:ℝ) ≤ Real.sqrt (n:ℝ)) :
    Real.sqrt (n:ℝ)*Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*Real.sqrt (D:ℝ) ≤
      (n:ℝ)^(7951/8192:ℝ) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hT : (B33RankinOriginalN.cofactorMax n:ℝ) ≤ (n:ℝ)^(7/16+15/4096:ℝ) :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ Real.sqrt (n:ℝ)*Real.sqrt ((n:ℝ)^(7/16+15/4096:ℝ))*Real.sqrt (Real.sqrt (n:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) (by positivity))
        (Real.sqrt_le_sqrt hD) (by positivity) (by positivity)
    _ = _ := by
      simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hn₀.le,←Real.rpow_add hn₀]
      norm_num

theorem low_scale (n : ℕ) (hn : 1 ≤ n) :
    (B33LowConductorSum.cutoff n:ℝ)*Real.sqrt (n:ℝ)+
      Real.sqrt (n:ℝ)*Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*
        Real.sqrt (B33LowConductorSum.cutoff n:ℝ) ≤
      (n:ℝ)^(61/64:ℝ)+(n:ℝ)^(7951/8192:ℝ) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : (B33LowConductorSum.cutoff n:ℝ) ≤ (n:ℝ)^(29/64:ℝ) := Nat.floor_le (by positivity)
  have hDs : (B33LowConductorSum.cutoff n:ℝ) ≤ Real.sqrt (n:ℝ) :=
    hD.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  apply add_le_add _ (short_length_root n _ hn hDs)
  apply (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_add hn₀]
  norm_num

theorem top_scale (n B : ℕ) (hn : 1 ≤ n) :
    (topCut n B:ℝ)*Real.sqrt (n:ℝ)+
      Real.sqrt (n:ℝ)*Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*Real.sqrt (topCut n B:ℝ) ≤
      (n:ℝ)/(L n)^B+(n:ℝ)^(7951/8192:ℝ) := by
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hLp : 0 < (L n)^B := pow_pos (lt_of_lt_of_le zero_lt_one hL) B
  have hD : (topCut n B:ℝ) ≤ Real.sqrt (n:ℝ)/(L n)^B := Nat.floor_le (by positivity)
  have hDs : (topCut n B:ℝ) ≤ Real.sqrt (n:ℝ) :=
    hD.trans (div_le_self (by positivity) (one_le_pow₀ hL))
  apply add_le_add _ (short_length_root n _ hn hDs)
  apply (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)).trans_eq
  rw [div_mul_eq_mul_div,Real.mul_self_sqrt (Nat.cast_nonneg n)]

theorem root_term_log_saving (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,C*(n:ℝ)^(7951/8192:ℝ)*(L n)^77 ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [B33LogPower.eventually_log_le_rpow (77+A)
    (s:=241/8192) (c:=1/C) (by norm_num) (by positivity),eventually_ge_atTop (1:ℕ)] with n hl hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = C*(n:ℝ)^(7951/8192:ℝ)*(L n)^(77+A) := by rw [pow_add]; ring
    _ ≤ C*(n:ℝ)^(7951/8192:ℝ)*((1/C)*(n:ℝ)^(241/8192:ℝ)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by
      rw [←mul_assoc,show C*(n:ℝ)^(7951/8192:ℝ)*(1/C)=
        (n:ℝ)^(7951/8192:ℝ) by field_simp]
      rw [←Real.rpow_add hn₀]
      norm_num

end
end B33RoughGRHScale

end

section

namespace B33RoughGRHDeletion

open Finset Filter Real ArithmeticFunction B33FrozenData B33CenteredMixed
open B33FrozenGridReduction B33FrozenRectangles B33OriginalDyadicSource
open B33SelectorMaskSource B33FineAtCommonRectangle B33RoughDivisorSource
open B33RoughSourceReduction B33RoughBoxRows B33RoughGRHScale
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def pairs (n : ℕ) (choose : ℕ → ℕ → Prop) : Finset (ℕ×ℕ) :=
  ((Ioc 0 (U n)).product (smallPrimes n)).filter (fun z => z.1.Coprime n ∧ choose z.2 z.1)

theorem pair_rows (n : ℕ) (choose : ℕ → ℕ → Prop) : divisorSource n choose=
    (2:ℂ)*∑ z ∈ pairs n choose,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*row n z.2 z.1 := by
  unfold divisorSource pairs
  apply congrArg (fun a : ℂ => (2:ℂ)*a)
  simp only [sum_filter,mul_sum]
  calc
    _ = ∑ q ∈ smallPrimes n,∑ e ∈ Ioc 0 (U n),
        if e.Coprime n ∧ choose q e then (vonMangoldt q:ℂ)*(moebius e:ℂ)*row n q e else 0 := by
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro e he
      by_cases h : e.Coprime n ∧ choose q e
      · rw [if_pos h,if_pos h]
        ring
      · rw [if_neg h,if_neg h,mul_zero]
    _ = _ := (Finset.sum_product_right (Ioc 0 (U n)) (smallPrimes n)
      (fun z : ℕ×ℕ => if z.1.Coprime n ∧ choose z.2 z.1 then
        (vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*row n z.2 z.1 else 0)).symm

theorem source_boxes (n : ℕ) (choose : ℕ → ℕ → Prop) (hH : 0 < mesh n) :
    divisorSource n choose=(2:ℂ)*∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
      selector (highChoice n 70) ip j*
        B33HighPrimeGRHAggregation.source n (mesh n) j k (2^ip) (pairs n choose)
          (cofactorBox n 1 (mesh n) j k) (fun u => (indicator n u:ℂ)) := by
  rw [pair_rows]
  apply congrArg (fun a : ℂ => (2:ℂ)*a)
  simp_rw [row_by_boxes n _ _ hH]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro ip hip
  unfold B33HighPrimeGRHAggregation.source
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  unfold boxRow
  ring

theorem source_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n D : ℕ) (choose : ℕ → ℕ → Prop),
      256 ≤ n → (D:ℝ) ≤ Real.sqrt (n:ℝ) →
      (∀ q ∈ smallPrimes n,∀ e ∈ Ioc 0 (U n),choose q e → q*e ≤ D) →
      ‖divisorSource n choose‖ ≤ (432*K)*(L n)^77*
        ((D:ℝ)*Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*
          Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*Real.sqrt (D:ℝ)) := by
  obtain ⟨K,hK,hbox⟩ := B33RoughBoxSupport.source_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n D choose hn hD hchoose
  have hn₁ : 1 ≤ n := by omega
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hH : 0 < mesh n := by
    unfold mesh
    apply Nat.ceil_pos.mpr
    positivity
  let E := (D:ℝ)*Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*
    Real.sqrt (B33RankinOriginalN.cofactorMax n:ℝ)*Real.sqrt (D:ℝ)
  let R := (2*K)*(L n)^5*E
  have hR : 0 ≤ R := by dsimp only [R,E]; positivity
  have hS : ∀ z ∈ pairs n choose,z.2 ∈ smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧
      z.1.Coprime n ∧ z.2*z.1 ≤ D := by
    intro z hz
    obtain ⟨hz,hcop,hc⟩ := mem_filter.mp hz
    have hzP := mem_product.mp hz
    exact ⟨hzP.2,hzP.1,hcop,hchoose z.2 hzP.2 z.1 hzP.1 hc⟩
  have hrow (j k ip : ℕ) :
      ‖selector (highChoice n 70) ip j*
        B33HighPrimeGRHAggregation.source n (mesh n) j k (2^ip) (pairs n choose)
          (cofactorBox n 1 (mesh n) j k) (fun u => (indicator n u:ℂ))‖ ≤ R := by
    by_cases hc : highChoice n 70 ip j
    · have hp := high_p_conductor n D ip j hn hD hc
      simpa only [selector,hc,ite_true,one_mul] using
        hbox n D (mesh n) j k ip (pairs n choose) hn₁ hp.1 hp.2 hc hS
    · simpa only [selector,hc,ite_false,zero_mul,norm_zero] using hR
  rw [source_boxes n choose hH,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have hsum :
      ‖∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
        selector (highChoice n 70) ip j*
          B33HighPrimeGRHAggregation.source n (mesh n) j k (2^ip) (pairs n choose)
            (cofactorBox n 1 (mesh n) j k) (fun u => (indicator n u:ℂ))‖ ≤
        ((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*((indices n).card:ℝ)*R := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ dyadicRange n,∑ _k ∈ range (4*mesh n),∑ _ip ∈ indices n,R := by
        apply sum_le_sum
        intro j hj
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k hk
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun ip hip => hrow j k ip)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ ≤ 2*((3*L n)*(12*(L n)^70)*(3*L n)*R) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ hR
      apply mul_le_mul (mul_le_mul (B33LowConductorSum.dyadic_count hn₁)
        (B33LowConductorSum.mesh_count n) (Nat.cast_nonneg _) (by positivity))
        (indices_card hn₁) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by dsimp only [R,E]; ring

end
end B33RoughGRHDeletion

end
