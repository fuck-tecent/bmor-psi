import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26

section

namespace B33RoughIndicator

open Finset B33RoughCommonOne B33RankinGeometrySource B33SmoothRankin
open B33HighRankinSupport B33HighRankinReduction B33HighCleanReduction B33FrozenData
open B33RamareSource B33RamareTrunc B33GlobalRamare
open scoped Classical
noncomputable section

theorem smooth_bad_impossible (D U a s : ℕ) (hrough : primeRough U a) (hDU : D ≤ U)
    (hs : 1 < s) (hsm : s ∈ Nat.factoredNumbers (generatorPrimes D)) (hsa : s ∣ a) : False := by
  obtain ⟨r,hr,hrs⟩ := Nat.exists_prime_and_dvd hs.ne'
  have hm := Nat.mem_factoredNumbers'.mp hsm r hr hrs
  exact hrough r hr ((mem_Icc.mp (mem_filter.mp hm).1).2.trans hDU) (hrs.trans hsa)

theorem rough_trunc_one (U a : ℕ) (hU : 1 ≤ U) (hrough : primeRough U a) :
    B33TrueShift.trunc U (a:ℤ)=1 := by
  unfold B33TrueShift.trunc
  simp only [Int.natCast_dvd_natCast]
  calc
    _ = (if (1:ℕ) ∣ a then (ArithmeticFunction.moebius 1:ℝ) else 0) := by
      apply sum_eq_single 1
      · intro d hd hd1
        have hnd : ¬ d ∣ a := fun h => hd1 (small_divisor_one U a d hrough
          (mem_Ioc.mp hd).1 h (mem_Ioc.mp hd).2)
        simp only [hnd,ite_false]
      · intro hn
        exact (hn (mem_Ioc.mpr ⟨by norm_num,hU⟩)).elim
    _ = _ := by simp

theorem rough_weight_one (D U a : ℕ) (hU : 1 ≤ U) (hrough : primeRough U a) :
    B33RamareTrunc.rough D U a=1 := by
  have hS : dividing (primes D U) a=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrI,hrdiv⟩ := mem_filter.mp hr
    exact hrough r (primes_prime D U r hrI) (mem_Ioc.mp (mem_filter.mp hrI).1).2 hrdiv
  simp only [B33RamareTrunc.rough,hS,ite_true]
  exact rough_trunc_one U a hU hrough

theorem small_smooth_indicator (D U a : ℕ) (ha : 0 < a) (hU : 1 ≤ U)
    (hs : smoothPart D a ≤ U) :
    B33RamareTrunc.rough D U a=if primeRough U a then 1 else 0 := by
  by_cases hrough : primeRough U a
  · simpa only [hrough,ite_true] using rough_weight_one D U a hU hrough
  · have hz : B33RamareTrunc.rough D U a=0 := by
      by_contra hh
      exact hrough (B33RamareRoughSupport.rough_nonzero_prime_support D U a ha hs hh)
    simpa only [hrough,ite_false] using hz

theorem no_collision (D U H a : ℕ) (hD : 1 ≤ D) (hrough : primeRough U a) :
    ¬ divisorBad (B33CollisionDivisors.products D U H) a := by
  rintro ⟨s,hs,hsa⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  have hzI := mem_Ioc.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hpos : 0 < z.1 := (Nat.zero_le _).trans_lt hzI.1
  have heq := small_divisor_one U a z.1 hrough hpos ((dvd_mul_right z.1 z.2).trans hsa) hzI.2
  omega

theorem no_edge (U H a : ℕ) (hU : 1 ≤ U) (hrough : primeRough U a) :
    ¬ divisorBad (B33ThresholdDivisors.edgeDivisors U H) a := by
  rintro ⟨s,hs,hsa⟩
  exact smooth_bad_impossible U U a s hrough le_rfl
    (hU.trans_lt (mem_Ioc.mp (mem_filter.mp hs).1).1) (mem_filter.mp hs).2 hsa

theorem no_rankin (n a : ℕ) (hU : 1 ≤ U n)
    (hD : B33SmoothRankinBudget.smoothCut n ≤ U n) (hrough : primeRough (U n) a) :
    ¬ divisorBad (rankinDivisors n) a := by
  rintro ⟨s,hs,hsa⟩
  exact smooth_bad_impossible _ _ a s hrough hD
    (hU.trans_lt (mem_Ioc.mp (mem_filter.mp hs).1).1) (mem_filter.mp hs).2 hsa

theorem no_target (n a : ℕ) (hrough : primeRough (U n) a) : ¬ divisorBad (targetD n) a := by
  rintro ⟨s,hs,hsa⟩
  exact hrough s (Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1) (mem_filter.mp hs).2.2 hsa

theorem base_to_clean (n q e p u : ℕ) (hU : 1 ≤ U n)
    (hD₀ : 1 ≤ B33SmoothRankinBudget.smoothCut n)
    (hD : B33SmoothRankinBudget.smoothCut n ≤ U n)
    (hb : baseMask n q e p u) (hrough : primeRough (U n) (B33MixedConductorForm.common n e*u)) :
    cleanMask n q e p u := by
  exact ⟨⟨⟨⟨hb,no_rankin n _ hU hD hrough⟩,
    no_collision _ _ _ _ hD₀ hrough⟩,no_edge _ _ _ hU hrough⟩,no_target n _ hrough⟩

end
end B33RoughIndicator

end

section

namespace B33RoughSourceReduction

open Finset Filter B33RoughCommonOne B33RoughIndicator B33FrozenData B33CenteredMixed
open B33MixedConductorForm B33HighCleanReduction B33HighRankinReduction B33HighRankinSupport
open B33RamareSource B33RankinGeometrySource B33BoundaryAssemble
open scoped Classical
noncomputable section

def indicator (n a : ℕ) : ℝ := if primeRough (U n) a then 1 else 0
def globalRough (n : ℕ) : ℂ := (2:ℂ)*
  (B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (baseMask n) (indicator n):ℂ)

theorem indicator_norm (n a : ℕ) : |indicator n a| ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

private theorem zero_weight (n : ℕ) (mask : Mask) :
    B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) mask (fun _ => 0)=0 := by
  simp only [B33TauDominatedSource.centered,B33TauDominatedGeometry.geometry,
    B33TauDominatedPrincipal.principal,sum_const_zero,mul_zero,zero_div,sub_self]

theorem indicator_expand (n : ℕ) (hU : 1 ≤ U n)
    (hD₀ : 1 ≤ B33SmoothRankinBudget.smoothCut n)
    (hD : B33SmoothRankinBudget.smoothCut n ≤ U n) :
    B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (cleanMask n) (indicator n)=
      B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (baseMask n) (indicator n) := by
  let extra : Mask := fun q e p u => baseMask n q e p u ∧ ¬ cleanMask n q e p u
  have hsub (q e p u : ℕ) (hm : cleanMask n q e p u) : baseMask n q e p u := hm.1.1.1.1
  have hs := B33TauMaskPartition.centered_partition n (smallPrimes n) (largePrimes n)
    (baseMask n) (cleanMask n) extra (indicator n)
    (fun q e p u => by dsimp only [extra]; have hh := hsub q e p u; tauto)
    (fun _ _ _ _ hc he => he.2 hc)
  have hz : B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) extra (indicator n)=0 := by
    apply Eq.trans (B33TauDominatedSource.centered_congr n (smallPrimes n) (largePrimes n)
      extra (indicator n) (fun _ => 0) ?_) (zero_weight n extra)
    intro q hq e he p hp u hu hm
    by_cases hrough : primeRough (U n) (common n e*u)
    · exact (hm.2 (base_to_clean n q e p u hU hD₀ hD hm.1 hrough)).elim
    · simp only [indicator,hrough,ite_false]
  rw [hz,add_zero] at hs
  exact hs.symm

theorem source_eq (n : ℕ) (hn : 1 ≤ n) (hU : 1 ≤ U n)
    (hD₀ : 1 ≤ B33SmoothRankinBudget.smoothCut n)
    (hD : B33SmoothRankinBudget.smoothCut n ≤ U n) : roughHigh n=globalRough n := by
  have hc := B33TauDominatedSource.centered_congr n (smallPrimes n) (largePrimes n)
    (cleanMask n) (roughWeight n) (indicator n) (by
      intro q hq e he p hp u hu hm
      have ha : 0 < common n e*u := Nat.mul_pos (Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1)
        (mem_Ioc.mp hu).1
      exact small_smooth_indicator (B33SmoothRankinBudget.smoothCut n) (U n) (common n e*u) ha hU
        (clean_smooth_part n q e p u hn (mem_Ioc.mp he).1 hp hm))
  unfold roughHigh globalRough
  rw [hc,indicator_expand n hU hD₀ hD]

theorem eventual_source_eq : ∀ᶠ n : ℕ in atTop,roughHigh n=globalRough n := by
  filter_upwards [B33AbsoluteTailScales.eventual_scales 1,
    B33SmoothRankinBudget.eventual_smooth_cut_le_small] with n hs hD
  exact source_eq n hs.hn hs.hU hs.hD hD

end
end B33RoughSourceReduction

end

section

namespace B33WeightedKernelSource

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex B33MixedConductorForm
open B33FrozenData B33CenteredMixed B33FrozenGridReduction B33FrozenGridMasks
open scoped Classical
noncomputable section

def weight (n p q e u : ℕ) (W : ℕ → ℝ) : ℂ := (vonMangoldt p:ℂ)*(W (common n e*u):ℂ)*
  B33CenteredRectangleKernel.error (modulus n q e) (residue n e) p (u:ℤ)

theorem centered_kernel (n : ℕ) (Q P : Finset ℕ) (D : Mask) (W : ℕ → ℝ)
    (hD : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ p ∈ P,∀ u,
      D q e p u → p*(common n e*u)<n) :
    (B33TauDominatedSource.centered n Q P D W:ℂ) =
      ∑ q ∈ Q,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
        ∑ p ∈ P,∑ u ∈ (cofactors n e).filter (D q e p),weight n p q e u W := by
  unfold B33TauDominatedSource.centered B33TauDominatedGeometry.geometry B33TauDominatedPrincipal.principal
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_natCast]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (fun x : ℂ => (vonMangoldt q:ℂ)*x)
  apply sum_congr rfl
  intro e he
  rw [←mul_sub,sum_div,←sum_sub_distrib]
  apply congrArg (fun x : ℂ => (moebius e:ℂ)*x)
  apply sum_congr rfl
  intro p hp
  rw [mul_div_assoc,←mul_sub]
  simp only [geoTerms,principalMask,sum_filter]
  rw [sum_div,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro u hu
  unfold weight B33CenteredRectangleKernel.error congruent
  by_cases hh : D q e p u
  · have hlt := hD q hq e he p hp u hh
    simp only [hh,hlt,true_and,ite_true,Int.natAbs_natCast]
    split_ifs <;> ring
  · simp [hh]

theorem shrunk_kernel (n : ℕ) :
    B33ShrunkFrozenReduction.shrunkFrozen n=(2:ℂ)*
      (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
        ∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (B33FrozenPadding.paddedMask n q e p),
          weight n p q e u (B33RamareWindowLoss.keptWeight n)) := by
  unfold B33ShrunkFrozenReduction.shrunkFrozen
  rw [centered_kernel n _ _ _ _ (fun _ _ _ _ _ _ _ hm => sharp_lt (grid_sharp hm.1.1))]

theorem rough_kernel (n : ℕ) : B33RoughSourceReduction.globalRough n=(2:ℂ)*
    (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
      ∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (B33HighRankinReduction.baseMask n q e p),
        weight n p q e u (B33RoughSourceReduction.indicator n)) := by
  unfold B33RoughSourceReduction.globalRough
  rw [centered_kernel n _ _ _ _ (fun _ _ _ _ _ _ _ hm => sharp_lt (grid_sharp hm.1))]

theorem product_kernel (c target p r v : ℕ) (hp : p.Coprime c) :
    B33CenteredRectangleKernel.error c target p ((r*v:ℕ):ℤ)=
      B33HighPrimeDispersion.hit (target:ℤ) c (p*v) r-B33HighPrimeDispersion.mean c (p*v) r := by
  have hd : ((c:ℤ) ∣ (target:ℤ)-(p:ℤ)*((r*v:ℕ):ℤ)) ↔
      (c:ℤ) ∣ ((p*v:ℕ):ℤ)*(r:ℤ)-(target:ℤ) := by
    have he : (target:ℤ)-(p:ℤ)*((r*v:ℕ):ℤ)=
        -(((p*v:ℕ):ℤ)*(r:ℤ)-(target:ℤ)) := by push_cast; ring
    rw [he,dvd_neg]
  have hc : ((p*v)*r).Coprime c ↔ (r*v).Coprime c := by
    constructor
    · intro h
      apply h.coprime_dvd_left
      exact ⟨p,by ring⟩
    · intro h
      convert hp.mul_left h using 1 <;> ring
  have hhit : (if ((c:ℤ) ∣ (target:ℤ)-(p:ℤ)*((r*v:ℕ):ℤ)) then (1:ℂ) else 0)=
      (if (c:ℤ) ∣ ((p*v:ℕ):ℤ)*(r:ℤ)-(target:ℤ) then (1:ℂ) else 0) := by
    by_cases hl : (c:ℤ) ∣ (target:ℤ)-(p:ℤ)*((r*v:ℕ):ℤ)
    · have hr := hd.mp hl
      simp only [hl,hr,ite_true]
    · have hr : ¬ (c:ℤ) ∣ ((p*v:ℕ):ℤ)*(r:ℤ)-(target:ℤ) := fun h => hl (hd.mpr h)
      simp only [hl,hr,ite_false]
  have hmean : ((if (r*v).Coprime c then (1:ℂ) else 0)/(c.totient:ℂ))=
      (if ((p*v)*r).Coprime c then (c.totient:ℂ)⁻¹ else 0) := by
    by_cases h : (r*v).Coprime c
    · have h' := hc.mpr h
      rw [if_pos h,if_pos h']
      exact one_div _
    · have h' : ¬ ((p*v)*r).Coprime c := fun h' => h (hc.mp h')
      rw [if_neg h,if_neg h']
      exact zero_div _
  unfold B33CenteredRectangleKernel.error B33HighPrimeDispersion.hit B33HighPrimeDispersion.mean
  simp only [Int.natAbs_natCast]
  exact congrArg₂ (fun x y : ℂ => x-y) hhit hmean

theorem original_product_kernel (n q e p r v : ℕ) (hn : 1 ≤ n) (hq : q ∈ smallPrimes n)
    (he : e ∈ Ioc 0 (U n)) (hp : p ∈ largePrimes n) :
    B33CenteredRectangleKernel.error (modulus n q e) (residue n e) p ((r*v:ℕ):ℤ)=
      B33HighPrimeDispersion.hit (residue n e:ℤ) (modulus n q e) (p*v) r-
        B33HighPrimeDispersion.mean (modulus n q e) (p*v) r := by
  apply product_kernel
  exact (large_coprime hn hp hq he).coprime_dvd_right
    ⟨common n e,(modulus_mul_common n q e).symm⟩

end
end B33WeightedKernelSource

end
