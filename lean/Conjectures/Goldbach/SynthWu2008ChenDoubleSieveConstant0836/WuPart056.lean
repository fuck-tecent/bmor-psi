import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart054
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart055

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridge

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset SwitchingPrinciple

open scoped Classical

theorem setWeight_eq_producer (L : ℝ) (s : Finset ℕ) :
    setWeight L s = LinearSieve.lowerRosserSetWeight ⌈L⌉₊ s := by
  rw [setWeight_eq_natCeil_tests]
  unfold LinearSieve.lowerRosserSetWeight LinearSieve.LowerRosserAdmissibleSet
  split_ifs <;> rfl

theorem lowerSetDensity_eq_producer (L : ℝ) (g : ℕ → ℝ) (B : Finset ℕ) :
    lowerSetDensity L g B = LinearSieve.lowerRosserSetDensitySum g ⌈L⌉₊ B := by
  simp only [lowerSetDensity, LinearSieve.lowerRosserSetDensitySum, setWeight_eq_producer]

variable (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
  (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1)

theorem densityBoundingSieve_actual_mainSums (L : ℝ) :
    let S := densityBoundingSieve B hB g hgm hg
    S.mainSum (LinearSieve.lowerRosserWeight S.prodPrimes ⌈L⌉₊) =
        lowerSetDensity L g B ∧
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes ⌈L⌉₊) =
        upperSetDensity L g B := by
  simpa only [lowerWeight_ceil, upperWeight_ceil,
    lowerWeight_eq_producer, upperWeight_eq_producer] using
      densityBoundingSieve_mainSums_eq_setDensities B hB g hgm hg L

theorem densityBoundingSieve_supportedBelow {u : ℝ}
    (hcut : ∀ p ∈ B, (p : ℝ) < u) :
    suzukiSupportedBelow (densityBoundingSieve B hB g hgm hg) ⌈u⌉₊ =
      nonzeroDensityPrimes B g := by
  unfold suzukiSupportedBelow
  rw [Finset.filter_eq_self.mpr
    (densityBoundingSieve_prime_lt_ceil B hB g hgm hg hcut),
    densityBoundingSieve_primeFactors]

theorem densityBoundingSieve_hasDimensionOneLocalProductBound {K : ℝ}
    (hK : 0 ≤ K) (hdim : DimensionOneProductBound B g K) :
    HasDimensionOneLocalProductBound (densityBoundingSieve B hB g hgm hg) K :=
  densityBoundingSieve_localProduct B hB g hgm hg hK hdim

theorem densityBoundingSieve_suzukiVProduct {u : ℝ}
    (hcut : ∀ p ∈ B, (p : ℝ) < u) :
    suzukiVProduct (densityBoundingSieve B hB g hgm hg) (⌈u⌉₊ : ℝ) =
      ∏ p ∈ B, (1 - g p) := by
  unfold suzukiVProduct
  rw [Finset.filter_eq_self.mpr (fun p hp =>
    (Nat.cast_lt (α := ℝ)).mpr
      (densityBoundingSieve_prime_lt_ceil B hB g hgm hg hcut p hp))]
  exact densityBoundingSieve_euler B hB g hgm hg

theorem densityBoundingSieve_actual_densities {L u : ℝ}
    (hL : 1 < L) (huL : u ≤ L) (hcut : ∀ p ∈ B, (p : ℝ) < u) :
    let S := densityBoundingSieve B hB g hgm hg
    let T := nonzeroDensityPrimes B g
    lowerSetDensity L g B = (∏ p ∈ B, (1 - g p)) -
        suzukiActualT S (2 * (T.card + 1)) ⌈L⌉₊ ⌈u⌉₊ ∧
    upperSetDensity L g B = (∏ p ∈ B, (1 - g p)) +
        suzukiActualT S (2 * T.card + 1) ⌈L⌉₊ ⌈u⌉₊ := by
  let S := densityBoundingSieve B hB g hgm hg
  have hR : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using hL)
  have hzR : ⌈u⌉₊ ≤ ⌈L⌉₊ := Nat.ceil_mono huL
  have hcarrier : suzukiSupportedBelow S ⌈u⌉₊ = nonzeroDensityPrimes B g :=
    densityBoundingSieve_supportedBelow B hB g hgm hg hcut
  have hEuler : sourceDiscreteEuler S ⌈u⌉₊ = ∏ p ∈ B, (1 - g p) := by
    unfold sourceDiscreteEuler
    rw [hcarrier]
    exact eulerProduct_delete_zero B g
  have hloset :
      LinearSieve.lowerRosserSetDensitySum S.nu ⌈L⌉₊
          (suzukiSupportedBelow S ⌈u⌉₊) = lowerSetDensity L g B := by
    rw [hcarrier]
    change LinearSieve.lowerRosserSetDensitySum g ⌈L⌉₊
      (nonzeroDensityPrimes B g) = _
    rw [← lowerSetDensity_eq_producer, lowerSetDensity_delete_zero]
  have hlo := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    S hR hzR
  rw [hloset, hEuler, hcarrier] at hlo
  have hup := mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    S ⌈L⌉₊ ⌈u⌉₊ hR
      (densityBoundingSieve_prime_lt_ceil B hB g hgm hg
        (fun p hp => (hcut p hp).trans_le huL))
      (densityBoundingSieve_prime_lt_ceil B hB g hgm hg hcut)
  have hsum : S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes ⌈L⌉₊) =
      upperSetDensity L g B :=
    (densityBoundingSieve_actual_mainSums B hB g hgm hg L).2
  have hEulerFull : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S =
      ∏ p ∈ B, (1 - g p) :=
    densityBoundingSieve_euler B hB g hgm hg
  rw [hsum, hEulerFull] at hup
  have hpf : S.prodPrimes.primeFactors = nonzeroDensityPrimes B g :=
    densityBoundingSieve_primeFactors B hB g hgm hg
  rw [hpf] at hup
  exact ⟨hlo, hup⟩

theorem densityDefects_eq_suzukiActualT {L u : ℝ}
    (hL : 1 < L) (huL : u ≤ L) (hcut : ∀ p ∈ B, (p : ℝ) < u) :
    let S := densityBoundingSieve B hB g hgm hg
    let T := nonzeroDensityPrimes B g
    lowerDensityDefect L g (B.sort (· ≤ ·)) =
        suzukiActualT S (2 * (T.card + 1)) ⌈L⌉₊ ⌈u⌉₊ ∧
    upperDensityDefect L g (B.sort (· ≤ ·)) =
        suzukiActualT S (2 * T.card + 1) ⌈L⌉₊ ⌈u⌉₊ := by
  have hsource := densityBoundingSieve_actual_densities B hB g hgm hg hL huL hcut
  have hlo := lowerSetDensity_eq_euler_sub_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))
    (fun p hp => (hcut p (by simpa using hp)).trans_le huL)
  have hup := upperSetDensity_eq_euler_add_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))
  simp only [Finset.sort_toFinset] at hlo hup
  dsimp only at hsource ⊢
  constructor
  · linarith [hsource.1]
  · linarith [hsource.2]

theorem smallDensityBoundingSieve_hasDimensionOneLocalProductBound
    (P : Finset ℕ) (D ε : ℝ) (g : ArithmeticFunction ℝ)
    (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1)
    {K : ℝ} (hK : 0 ≤ K) (hdim : DimensionOneProductBound P g K) :
    HasDimensionOneLocalProductBound (smallDensityBoundingSieve P D ε g hgm hg) K :=
  smallDensityBoundingSieve_localProduct P D ε g hgm hg hK hdim

theorem smallDensityDefects_eq_suzukiActualT
    (P : Finset ℕ) {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) :
    let B := geometricSmallPrimes P D ε
    let S := smallDensityBoundingSieve P D ε g hgm hg
    let T := nonzeroDensityPrimes B g
    lowerDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) =
        suzukiActualT S (2 * (T.card + 1)) ⌈D ^ ε⌉₊ ⌈D ^ (ε ^ 2)⌉₊ ∧
    upperDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) =
        suzukiActualT S (2 * T.card + 1) ⌈D ^ ε⌉₊ ⌈D ^ (ε ^ 2)⌉₊ := by
  exact densityDefects_eq_suzukiActualT (geometricSmallPrimes P D ε)
    (smallPrimes_prime P D ε) g hgm hg
    (Real.one_lt_rpow (by linarith) hε)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
    (fun p hp => (Finset.mem_filter.mp hp).2.2)

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeC2

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

structure PrimeC2Interval where
  scale : ℝ
  lower : ℝ
  upper : ℝ
  one_le_scale : 1 ≤ scale
  scale_le_lower : scale ≤ lower
  lower_le_upper : lower ≤ upper
  upper_le_twice : upper ≤ 2*scale

theorem primeC2Interval_support (z : PrimeC2Interval) :
    ∀ n ∈ primeSWInterval z.lower z.upper,
      z.scale ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*z.scale := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
  refine ⟨z.scale_le_lower.trans (Nat.lt_of_floor_lt hlo).le, ?_⟩
  exact (Nat.le_floor_iff (by linarith [z.one_le_scale,z.scale_le_lower,z.lower_le_upper])).mp hhi |>.trans z.upper_le_twice

theorem primeSWBeta_le_order_one (n : ℕ) : |primeSWBeta n| ≤ (fouvryTau 1 n : ℝ) := by
  by_cases hp : n.Prime
  · simp [primeSWBeta,hp,fouvryTau_order_one hp.ne_zero]
  · simp [primeSWBeta,hp]

theorem primeSWBeta_clean_nat (N n : ℕ) :
    betaClean primeSWBeta (N : ℤ) n = if n.Coprime N then primeSWBeta n else 0 := by
  by_cases hp : n.Prime
  · have he : ((n : ℤ) ∣ (N : ℤ)) ↔ ¬n.Coprime N := by
      rw [Int.natCast_dvd_natCast]
      exact hp.dvd_iff_not_coprime
    simp only [betaClean,he]
    by_cases hc : n.Coprime N <;> simp [hc]
  · simp [betaClean,primeSWBeta,hp]

theorem primeC2_clean_family {ε : ℝ} (hε : 0 < ε) :
    BetaCoprimeSWFamily 3
      (fun z : BetaCleanIndex PrimeC2Interval.scale ε => z.index.scale)
      (fun z => primeSWInterval z.index.lower z.index.upper)
      (fun z => betaClean primeSWBeta z.residue) := by
  have hSW := primeSW_BetaCoprimeSWFamily PrimeC2Interval.scale
    PrimeC2Interval.lower PrimeC2Interval.upper PrimeC2Interval.one_le_scale
    PrimeC2Interval.scale_le_lower PrimeC2Interval.lower_le_upper PrimeC2Interval.upper_le_twice
  exact hSW.betaClean (k := 1) (fun _ n _ => primeSWBeta_le_order_one n) hε

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9IntervalEndpoints

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def g9PrimeHalfOpenInterval (T L U : ℝ) (hT : 3 ≤ T)
    (hTL : T ≤ L) (hLU : L ≤ U) (hUT : U ≤ (4/3 : ℝ)*T) : PrimeC2Interval where
  scale := (2/3 : ℝ)*T
  lower := (⌈L⌉ : ℝ)-1
  upper := (⌈U⌉ : ℝ)-1
  one_le_scale := by linarith
  scale_le_lower := by have := Int.le_ceil L; linarith
  lower_le_upper := by
    have h : (⌈L⌉ : ℝ) ≤ (⌈U⌉ : ℝ) := by exact_mod_cast Int.ceil_mono hLU
    linarith
  upper_le_twice := by have := Int.ceil_lt_add_one U; linarith

theorem mem_g9PrimeHalfOpenInterval (T L U : ℝ) (hT : 3 ≤ T)
    (hTL : T ≤ L) (hLU : L ≤ U) (hUT : U ≤ (4/3 : ℝ)*T) (n : ℕ) :
    let z := g9PrimeHalfOpenInterval T L U hT hTL hLU hUT
    n ∈ primeSWInterval z.lower z.upper ↔ L ≤ (n : ℝ) ∧ (n : ℝ) < U := by
  have hlo : (0 : ℝ) ≤ (⌈L⌉ : ℝ)-1 := by have := Int.le_ceil L; linarith
  have hhi : (0 : ℝ) ≤ (⌈U⌉ : ℝ)-1 := by have := Int.le_ceil U; linarith
  change n ∈ Ioc ⌊(⌈L⌉ : ℝ)-1⌋₊ ⌊(⌈U⌉ : ℝ)-1⌋₊ ↔ _
  rw [mem_Ioc, Nat.floor_lt hlo, Nat.le_floor_iff hhi]
  constructor
  · rintro ⟨hnL,hnU⟩
    have hzL : (⌈L⌉ : ℤ)-1 < (n : ℤ) := by exact_mod_cast hnL
    have hzU : (n : ℤ) ≤ (⌈U⌉ : ℤ)-1 := by exact_mod_cast hnU
    constructor
    · exact_mod_cast (Int.ceil_le.mp (show (⌈L⌉ : ℤ) ≤ (n : ℤ) by omega))
    · exact_mod_cast (Int.lt_ceil.mp (show (n : ℤ) < (⌈U⌉ : ℤ) by omega))
  · rintro ⟨hnL,hnU⟩
    have hzL : (⌈L⌉ : ℤ) ≤ (n : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hnL)
    have hzU : (n : ℤ) < (⌈U⌉ : ℤ) := Int.lt_ceil.mpr (by exact_mod_cast hnU)
    constructor
    · exact_mod_cast (show (⌈L⌉ : ℤ)-1 < (n : ℤ) by omega)
    · exact_mod_cast (show (n : ℤ) ≤ (⌈U⌉ : ℤ)-1 by omega)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: OriginalGeometry

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

def labels (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (fouvryG9LongLabels N ρ k).filter fun z => z.1 ≤ z.2

def products (L : Finset (ℕ × ℕ)) : Finset ℕ := L.image fun z => z.1*z.2

def alpha (L : Finset (ℕ × ℕ)) (m : ℕ) : ℝ :=
  ((L.filter fun z => z.1*z.2=m).card : ℝ)

theorem alpha_nonneg (L : Finset (ℕ × ℕ)) (m : ℕ) : 0 ≤ alpha L m := by
  unfold alpha; positivity

theorem alpha_order_two (L : Finset (ℕ × ℕ))
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2) (m : ℕ) :
    |alpha L m| ≤ (fouvryTau 2 m : ℝ) := by
  rw [abs_of_nonneg (alpha_nonneg L m), fouvryTau_two]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z.1)
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right z.1 z.2,
      he ▸ Nat.ne_of_gt (Nat.mul_pos (hL z hz).1 (hL z hz).2)⟩
  · intro x hx y hy he
    obtain ⟨hx,hxm⟩ := mem_filter.mp hx
    obtain ⟨_,hym⟩ := mem_filter.mp hy
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (hL x hx).1
    change x.1 = y.1 at he
    calc
      x.1*x.2 = m := hxm
      _ = y.1*y.2 := hym.symm
      _ = x.1*y.2 := by rw [he]

theorem alpha_sum (L : Finset (ℕ × ℕ)) (F : ℕ → ℝ) :
    (∑ z ∈ L, F (z.1*z.2)) = ∑ m ∈ products L, alpha L m * F m := by
  have h := sum_fiberwise_of_maps_to (s := L) (t := products L)
    (g := fun z : ℕ × ℕ => z.1*z.2)
    (fun z hz => mem_image_of_mem _ hz) (fun z => F (z.1*z.2))
  rw [← h]
  apply sum_congr rfl
  intro m _
  calc
    _ = ∑ _z ∈ L.filter (fun z => z.1*z.2=m), F m := by
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, alpha]

theorem labels_positive (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) :
    ∀ z ∈ labels N ρ k, 0 < z.1 ∧ 0 < z.2 := by
  intro z hz
  have h := (mem_filter.mp (mem_filter.mp hz).1).2
  exact ⟨h.1.pos,h.2.1.pos⟩

theorem products_bounds {N : ℕ} {ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : ℕ × ℕ × ℕ} {m : ℕ} (hm : m ∈ products (labels N ρ k)) :
    ρ^(k.2.1+k.2.2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*ρ^(k.2.1+k.2.2) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  have hm := mem_image_of_mem (fun z : ℕ × ℕ => z.1*z.2) (mem_filter.mp hz).1
  exact ⟨(fouvryG9LongProducts_bounds hρ hm).1,fouvryG9LongProducts_le_two hρ hρu hm⟩

theorem labels_mem (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (p r : ℕ) :
    (p,r) ∈ labels N ρ k ↔
      p ≤ N ∧ r ≤ N ∧ p.Prime ∧ r.Prime ∧ p.Coprime N ∧
        (N : ℝ)^(1/3 : ℝ) ≤ p ∧
        ρ^k.2.1 ≤ p ∧ (p : ℝ) < ρ^(k.2.1+1) ∧
        ρ^k.2.2 ≤ r ∧ (r : ℝ) < ρ^(k.2.2+1) ∧ p ≤ r := by
  simp [labels,fouvryG9LongLabels,and_assoc,and_left_comm,and_comm]

def shortLower (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : ℝ :=
  max (ρ^k.1) ((N : ℝ)^(100/1327 : ℝ))

def shortUpper (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : ℝ :=
  min (ρ^(k.1+1)) ((N : ℝ)^(1/10 : ℝ))

def Occupied (N : ℕ) (e ρ : ℝ) (k : ℕ × ℕ × ℕ) : Prop :=
  ∃ n : ℕ, ∃ z ∈ labels N ρ k, n.Prime ∧ n.Coprime N ∧
    shortLower N ρ k ≤ n ∧ (n : ℝ) < shortUpper N ρ k ∧
    e*N < (n : ℝ)*(z.1*z.2 : ℕ) ∧ (n : ℝ)*(z.1*z.2 : ℕ) < N

theorem endpoints {N : ℕ} {e ρ : ℝ} {k : ℕ × ℕ × ℕ}
    (h : Occupied N e ρ k) : shortLower N ρ k ≤ shortUpper N ρ k := by
  obtain ⟨n,z,hz,hp,hc,hl,hu,hw⟩ := h
  exact hl.trans hu.le

def interval {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : ℕ × ℕ × ℕ) (hbig : 3 ≤ ρ^k.1) (h : Occupied N e ρ k) : PrimeC2Interval :=
  g9PrimeHalfOpenInterval (ρ^k.1) (shortLower N ρ k) (shortUpper N ρ k)
    hbig (le_max_left _ _) (endpoints h) (by
      apply (min_le_left _ _).trans
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : 0 < ρ) k.1])

theorem interval_mem {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : ℕ × ℕ × ℕ) (hbig : 3 ≤ ρ^k.1) (h : Occupied N e ρ k) (n : ℕ) :
    let z := interval hρ hρu k hbig h
    n ∈ primeSWInterval z.lower z.upper ↔
      shortLower N ρ k ≤ n ∧ (n : ℝ) < shortUpper N ρ k :=
  mem_g9PrimeHalfOpenInterval _ _ _ _ _ _ _ n

theorem geometry {N : ℕ} {e ρ : ℝ} (he : 0 < e) (hρ : 1 < ρ)
    (hρu : ρ ≤ 5/4) {k : ℕ × ℕ × ℕ} (h : Occupied N e ρ k) :
    let T := (2/3 : ℝ)*ρ^k.1
    let M := ρ^(k.2.1+k.2.2)
    1 ≤ M ∧ (N : ℝ)/(2/e) ≤ 4*M*T ∧ 4*M*T ≤ 4*N ∧
      (N : ℝ)^(100/1327 : ℝ)/2 ≤ T ∧ T ≤ (N : ℝ)^(1/10 : ℝ) := by
  dsimp only
  obtain ⟨n,z,hz,hp,_,hl,hu,hlo,hhi⟩ := h
  obtain ⟨hnl,hna⟩ := max_le_iff.mp hl
  obtain ⟨hnu,hnb⟩ := lt_min_iff.mp hu
  have hprod := mem_image_of_mem (fun z : ℕ × ℕ => z.1*z.2) hz
  obtain ⟨hml,hmu⟩ := products_bounds hρ hρu hprod
  have ht0 : 0 < ρ^k.1 := pow_pos (by linarith) _
  have hm0 : 0 < ρ^(k.2.1+k.2.2) := pow_pos (by linarith) _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
  have hb := mul_le_mul hnl hml hm0.le (Nat.cast_nonneg n)
  have hnu' : (n : ℝ) < (5/4 : ℝ)*ρ^k.1 := by
    rw [pow_succ] at hnu
    exact hnu.trans_le (by nlinarith)
  have hb' := mul_le_mul hnu'.le hmu (by positivity : (0 : ℝ) ≤ (z.1*z.2 : ℕ))
    (by positivity : (0 : ℝ) ≤ (5/4 : ℝ)*ρ^k.1)
  have hquot : (N : ℝ)/(2/e) = e*N/2 := by field_simp
  refine ⟨one_le_pow₀ hρ.le,?_,?_,?_,?_⟩
  · rw [hquot]; nlinarith [mul_pos ht0 hm0]
  · nlinarith
  · nlinarith
  · nlinarith

end OriginalU8

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKGoldbachRectangle

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem primeC2_goldbach_rectangle_kscale (i j A : ℕ) {Cscale ε : ℝ}
    (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ z : PrimeC2Interval, ∀ M ν : ℝ,
      1 ≤ M → 4*M*z.scale = x → ε ≤ ν → ν ≤ 1/10+ε/10 → z.scale = x^ν →
      ∀ N : ℕ, 0 < N → (N : ℝ) ≤ Cscale*x →
      ∀ U : Finset ℕ, (∀ n ∈ U, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*M) →
      ∀ α c : ℕ → ℝ, (∀ n ∈ U, |α n| ≤ (fouvryTau i n : ℝ)) →
      SignedWellFactorable j (x^((5-5*ν)/9-ε)) c →
      |signedError U (primeSWInterval z.lower z.upper)
        (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) α
        (fun n => if n.Coprime N then primeSWBeta n else 0) c (N : ℤ)| ≤
        x/Real.log x^A := by
  have hhalf : 0 < ε/2 := by positivity
  have hbound := direct_wellFactorable_signedError_kscale (i := i) (j := j) (k := 1) A
    (primeC2_clean_family hhalf) (fun z => z.one_le_T)
    (fun z => primeC2Interval_support z.index)
    (fun z n _ => (abs_betaClean_le _ _ _).trans (primeSWBeta_le_order_one n)) hCscale hε
  filter_upwards [hbound, eventually_ge_atTop Cscale] with x hx hxC
  have hx1 : 1 ≤ x := hCscale.trans hxC
  intro z M ν hM hMT hεν hν hT N hN hNx U hU α c hα hc
  let idx : BetaCleanIndex PrimeC2Interval.scale (ε/2) :=
    { index := z
      residue := N
      scale := Cscale*x
      one_le_T := z.one_le_scale
      one_le_scale := by nlinarith
      residue_ne_zero := by exact_mod_cast hN.ne'
      residue_le_scale := by simpa using hNx
      scale_rpow_le := by
        apply (kClean_aux_scale_rpow_le hCscale hxC hε).trans
        rw [hT]
        exact Real.rpow_le_rpow_of_exponent_le hx1 hεν }
  have he := hx idx M ν hM hMT hεν hν hT U hU α c hα hc (N : ℤ)
    (by exact_mod_cast hN.ne') (by simpa using hNx)
  have hfun : betaClean primeSWBeta (N : ℤ) =
      (fun n => if n.Coprime N then primeSWBeta n else 0) := funext (primeSWBeta_clean_nat N)
  simpa only [idx, hfun] using he

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: OriginalC2

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace OriginalU8

def primeSupport (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : Finset ℕ :=
  primeSWInterval ((⌈shortLower N ρ k⌉ : ℝ)-1) ((⌈shortUpper N ρ k⌉ : ℝ)-1)

def beta (N n : ℕ) : ℝ := if n.Coprime N then primeSWBeta n else 0

def level (N : ℕ) (ρ δ : ℝ) (k : ℕ × ℕ × ℕ) : ℝ :=
  (N : ℝ)^(5/9-δ)/(((2/3 : ℝ)*ρ^k.1)^(5/9 : ℝ))

def error (N : ℕ) (ρ δ : ℝ) (k : ℕ × ℕ × ℕ) (c : ℕ → ℝ) : ℝ :=
  signedError (products (labels N ρ k)) (primeSupport N ρ k)
    (Ioc 0 ⌊level N ρ δ k⌋₊) (alpha (labels N ρ k)) (beta N) c N

theorem primeSupport_mem {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : ℕ × ℕ × ℕ) (hbig : 3 ≤ ρ^k.1) (h : Occupied N e ρ k) (n : ℕ) :
    n ∈ primeSupport N ρ k ↔
      ρ^k.1 ≤ n ∧ (N : ℝ)^(100/1327 : ℝ) ≤ n ∧
        (n : ℝ) < ρ^(k.1+1) ∧ (n : ℝ) < (N : ℝ)^(1/10 : ℝ) := by
  have hm := interval_mem hρ hρu k hbig h n
  change n ∈ primeSupport N ρ k ↔ _ at hm
  rw [hm]
  simp only [shortLower,shortUpper,max_le_iff,lt_min_iff,and_assoc]

theorem short_sum (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ (primeSupport N ρ k).filter (fun n => n.Prime ∧ n.Coprime N), F n) =
      ∑ n ∈ primeSupport N ρ k, beta N n*F n := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> by_cases hc : n.Coprime N <;>
    simp [beta,primeSWBeta,hp,hc]

theorem parameters {e ε δ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 < ε) (hεa : ε < 100/1327) (hεδ : ε < δ) (hδ : δ ≤ 1/2) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k →
      let T := (2/3 : ℝ)*ρ^k.1
      let M := ρ^(k.2.1+k.2.2)
      let x := 4*M*T
      let ν := Real.log T/Real.log x
      1 ≤ M ∧ 1 < x ∧ 1 ≤ T ∧ T = x^ν ∧ ε ≤ ν ∧
        ν ≤ 1/10+ε/10 ∧ (N : ℝ) ≤ (2/e)*x ∧
        level N ρ δ k ≤ x^((5-5*ν)/9-ε) ∧
        ∀ j : ℕ, ∀ c : ℕ → ℝ,
          SignedWellFactorable j (level N ρ δ k) c →
          SignedWellFactorable j (x^((5-5*ν)/9-ε)) c := by
  have hK : 1 ≤ 2/e := (le_div_iff₀ he).2 (by linarith)
  obtain ⟨N₀,hscale⟩ := g9Scale_exists_threshold_local_global_and_level
    (2/e) ε (100/1327) δ hK hε hεa (by norm_num) hεδ
  refine ⟨max N₀ 1,?_⟩
  intro N hN ρ hρ hρu k hne
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hM,hNx,hxN,hNT,hTN⟩ := geometry he hρ hρu hne
  obtain ⟨hx,hT,hid,hlo,hhi,hNK,hlevel⟩ :=
    hscale N ((le_max_left _ _).trans hN) _ _ hNx hxN hNT hTN
  refine ⟨hM,hx,hT,hid,hlo,hhi,hNK,hlevel,?_⟩
  intro j c hc
  exact hc.level_mono (g9Scale_global_level_ge_one hN1 hT hTN hδ) hlevel

theorem error_uniform (j A : ℕ) {e ε δ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ ≤ 1/2) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k → ∀ c : ℕ → ℝ,
      SignedWellFactorable j (level N ρ δ k) c →
      let x := 4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1)
      |error N ρ δ k c| ≤ x/Real.log x^A := by
  have hK : 1 ≤ 2/e := (le_div_iff₀ he).2 (by linarith)
  have hK0 : 0 < 2/e := by positivity
  obtain ⟨N₁,hparams⟩ := parameters he he1 hε hεa hεδ hδ
  obtain ⟨N₂,hbigN⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 (100/1327) (by norm_num))
  obtain ⟨x₀,hC2⟩ := eventually_atTop.mp (primeC2_goldbach_rectangle_kscale 2 j A hK hε)
  refine ⟨max (max N₁ N₂) (max ((2/e)*x₀) 1),?_⟩
  intro N hN ρ hρ hρu k hne c hc
  have hNN₁ : N₁ ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNx₀ : (2/e)*x₀ ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let T := (2/3 : ℝ)*ρ^k.1
  let M := ρ^(k.2.1+k.2.2)
  let x := 4*M*T
  let ν := Real.log T/Real.log x
  obtain ⟨hM,hx,hT,hid,hlo,hhi,hNK,_,hWF⟩ := hparams N hNN₁ ρ hρ hρu k hne
  obtain ⟨_,_,_,hNT,hTN⟩ := geometry he hρ hρu hne
  have h6 : (6 : ℝ) ≤ (N : ℝ)^(100/1327 : ℝ) := by simpa using hbigN N hNN₂
  have hbig : 3 ≤ ρ^k.1 := by nlinarith
  let z := interval hρ hρu k hbig hne
  have hx₀ : x₀ ≤ x := le_of_mul_le_mul_left (hNx₀.trans hNK) hK0
  have hlocal := hWF j c hc
  have hlocal1 : 1 ≤ x^((5-5*ν)/9-ε) := by
    apply Real.one_le_rpow hx.le
    dsimp only [ν]
    linarith
  have hglobal1 := g9Scale_global_level_ge_one hN1 hT hTN hδ
  have hbound := hC2 x hx₀ z M ν hM rfl hlo hhi hid
    N (by exact_mod_cast (show (0 : ℝ) < N by linarith)) hNK
    (products (labels N ρ k)) (fun m hm => products_bounds hρ hρu hm)
    (alpha (labels N ρ k)) c
    (fun m _ => alpha_order_two _ (labels_positive N ρ k) m) hlocal
  have heq := signedError_levels_eq_of_support (products (labels N ρ k))
    (primeSWInterval z.lower z.upper) (alpha (labels N ρ k)) (beta N) c N
    (hc.factorSupported hglobal1) (hlocal.factorSupported hlocal1)
  change |signedError (products (labels N ρ k)) (primeSWInterval z.lower z.upper)
    (Ioc 0 ⌊level N ρ δ k⌋₊) (alpha (labels N ρ k)) (beta N) c N| ≤ x/Real.log x^A
  rw [heq]
  exact hbound

end OriginalU8

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9IntegerFibre

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem g9IntegerFibre_dvd_iff (a : ℤ) (q m n : ℕ) :
    q ∣ (a-(m : ℤ)*n).natAbs ↔ Int.ModEq q ((m : ℤ)*n) a := by
  rw [← Int.natCast_dvd, Int.modEq_iff_dvd]

theorem g9IntegerFibre_original (N m n : ℕ) (h : m*n ≤ N) :
    ((N : ℤ)-(m : ℤ)*n).natAbs = N-m*n := by
  rw [← Nat.cast_mul, ← Nat.cast_sub h]
  simp

def g9IntegerFibreDivisibility (U V : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  ∑ p ∈ U ×ˢ V, if q ∣ (a-(p.1 : ℤ)*p.2).natAbs then α p.1*β p.2 else 0

theorem g9IntegerFibreDivisibility_eq (U V : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) :
    g9IntegerFibreDivisibility U V α β a q =
      ∑ m ∈ U, ∑ n ∈ V, if Int.ModEq q ((m : ℤ)*n) a then α m*β n else 0 := by
  unfold g9IntegerFibreDivisibility
  rw [sum_product]
  simp only [g9IntegerFibre_dvd_iff]

def g9IntegerFibreCenter (U V : Finset ℕ) (α β : ℕ → ℝ) (q : ℕ) : ℝ :=
  (∑ m ∈ U, ∑ n ∈ V, if (m*n).Coprime q then α m*β n else 0)/(q.totient : ℝ)

theorem g9IntegerFibre_centered_eq (U V : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) :
    g9IntegerFibreDivisibility U V α β a q-g9IntegerFibreCenter U V α β q =
      bilinearDiscrepancy U V α β a q := by
  rw [g9IntegerFibreDivisibility_eq]
  rfl

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementFamilies

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def wuSourceBox (k : ℕ) (δ : ℝ) (N i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) : Prop :=
  i ≤ k ∧
  1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ ∧
  Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) ∧
  Antitone V ∧
  (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) ∧
  boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V

noncomputable def wuUpperCoefficient (s : ℝ) : ℝ :=
  s * jr1965F s / (2 * exp eulerMascheroniConstant)

noncomputable def wuLowerCoefficient (s : ℝ) : ℝ :=
  s * jr1965f s / (2 * exp eulerMascheroniConstant)

def wuImprovementComparison {i : ℕ} (upper : Bool) (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s h : ℝ) : Prop :=
  if upper then
    wuBoxPhi N δ W s ≤ (wuUpperCoefficient s - h) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W
  else
    (wuLowerCoefficient s + h) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W ≤
      wuBoxPhi N δ W s

def wuAdmissibleImprovements (upper : Bool) (k : ℕ) (δ s : ℝ) (N0 : ℕ) : Set ℝ :=
  {h | ∀ N : ℕ, N0 ≤ N → 4 ≤ N → Even N →
    ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      wuImprovementComparison upper N δ (convolutionWuWindows N Δ V) s h}

def wuEventualImprovements (upper : Bool) (k : ℕ) (δ s : ℝ) : Set ℝ :=
  {h | ∃ N0 : ℕ, h ∈ wuAdmissibleImprovements upper k δ s N0}

theorem wuSourceBox_mono_depth {k l N i : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hkl : k ≤ l) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N)
    (hbox : wuSourceBox k δ N i Δ V) :
    wuSourceBox l δ N i Δ V := by
  refine ⟨hbox.1.trans hkl, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ?_,
    hbox.2.2.2.2.2⟩
  intro j
  have hp : δ ^ (l + 1) ≤ δ ^ (k + 1) :=
    pow_le_pow_of_le_one hδ.le hδ1 (by omega)
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hp).trans
    (hbox.2.2.2.2.1 j)

theorem wuSourceBox_zero_depth (k N : ℕ) (δ : ℝ) (hN : 4 ≤ N) :
    wuSourceBox k δ N 0 (1 + log (N : ℝ) ^ (-4 : ℝ)) Fin.elim0 := by
  have hp : 0 < log (N : ℝ) ^ (-4 : ℝ) :=
    rpow_pos_of_pos (log_pos (by exact_mod_cast (show 1 < N by omega))) _
  refine ⟨Nat.zero_le _, le_rfl, by linarith, ?_, ?_, ?_⟩
  · intro a
    exact Fin.elim0 a
  · intro j
    exact Fin.elim0 j
  · intro j
    exact Fin.elim0 j

theorem wuAdmissibleImprovements_mono_threshold (upper : Bool) (k : ℕ) (δ s : ℝ) :
    Monotone (wuAdmissibleImprovements upper k δ s) := by
  intro M N hMN h hh n hn
  exact hh n (hMN.trans hn)

theorem wuAdmissibleImprovements_antitone_depth (upper : Bool) {δ s : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N0 : ℕ) :
    Antitone (fun k => wuAdmissibleImprovements upper k δ s N0) := by
  intro k l hkl h hh N hN hN4 he i Δ V hbox
  exact hh N hN hN4 he i Δ V
    (wuSourceBox_mono_depth hkl hδ hδ1 (by omega) hbox)

theorem wuEventualImprovements_antitone_depth (upper : Bool) {δ s : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Antitone (fun k => wuEventualImprovements upper k δ s) := by
  intro k l hkl h ⟨N0, hh⟩
  exact ⟨N0, wuAdmissibleImprovements_antitone_depth upper hδ hδ1 N0 hkl hh⟩

theorem wuEventualImprovements_neg_mem (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    -ε ∈ wuEventualImprovements upper k δ s := by
  cases upper
  · obtain ⟨N0, hN0⟩ := wu_boxPhi_lower_source_bounded k hk hδ hδhi hε
    refine ⟨N0, ?_⟩
    intro N hN _hN4 he i Δ V hbox
    simpa [wuImprovementComparison, wuLowerCoefficient, sub_eq_add_neg] using
      (hN0 N hN he i hbox.1 Δ hbox.2.1 hbox.2.2.1 V hbox.2.2.2.1
        hbox.2.2.2.2.1 hbox.2.2.2.2.2 s hs hs10).2
  · obtain ⟨N0, hN0⟩ := wu_boxPhi_upper_source_bounded k hk hδ hδhi hε
    refine ⟨N0, ?_⟩
    intro N hN _hN4 he i Δ V hbox
    simpa [wuImprovementComparison, wuUpperCoefficient] using
      (hN0 N hN he i hbox.1 Δ hbox.2.1 hbox.2.2.1 V hbox.2.2.2.1
        hbox.2.2.2.2.1 hbox.2.2.2.2.2 s hs hs10).1

theorem wu_zero_depth_theta_pos {N : ℕ} {δ : ℝ}
    (hN : 4 ≤ N) (hδhi : δ < 1 / 2) (W : Fin 0 → Finset ℕ) :
    0 < boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  rw [boxTheta_zero_depth]
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < log (N : ℝ) := log_pos hNr
  have hli : 0 < logarithmicIntegral N :=
    (by positivity : (0 : ℝ) < N / (2 * log N)).trans_le (box_trueLi_lower hN)
  have hC := wuSingularSeries_pos N (by omega)
  have hlog : 0 < log ((N : ℝ) ^ (1 / 2 - δ)) :=
    log_pos (one_lt_rpow hNr (by linarith))
  positivity

theorem wuEventualImprovements_upper_le {k : ℕ} {δ s h : ℝ}
    (hδhi : δ < 1 / 2) (hh : h ∈ wuEventualImprovements true k δ s) :
    h ≤ wuUpperCoefficient s := by
  obtain ⟨N0, hN0⟩ := hh
  let N := 2 * max 4 N0
  have hN4 : 4 ≤ N := by dsimp [N]; omega
  have hNN0 : N0 ≤ N := by dsimp [N]; omega
  have he : Even N := ⟨max 4 N0, by dsimp [N]; omega⟩
  let Δ := 1 + log (N : ℝ) ^ (-4 : ℝ)
  let W := convolutionWuWindows N Δ (Fin.elim0 : Fin 0 → ℝ)
  have hcmp := hN0 N hNN0 hN4 he 0 Δ Fin.elim0
    (wuSourceBox_zero_depth k N δ hN4)
  have hT := wu_zero_depth_theta_pos hN4 hδhi W
  have hP := wuBoxPhi_nonneg N δ W s
  change wuBoxPhi N δ W s ≤ (wuUpperCoefficient s - h) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W at hcmp
  have := nonneg_of_mul_nonneg_left (hP.trans hcmp) hT
  linarith

theorem wuEventualImprovements_lower_le {k : ℕ} {δ s h : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10)
    (hh : h ∈ wuEventualImprovements false k δ s) :
    h ≤ wuUpperCoefficient s - wuLowerCoefficient s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N0, hN0⟩ := hh
  obtain ⟨M, hM⟩ := wu_boxPhi_upper_source_bounded 1 le_rfl hδ hδhi hε
  let N := 2 * max 4 (max N0 M)
  have hN4 : 4 ≤ N := by dsimp [N]; omega
  have hNN0 : N0 ≤ N := by dsimp [N]; omega
  have hNM : M ≤ N := by dsimp [N]; omega
  have he : Even N := ⟨max 4 (max N0 M), by dsimp [N]; omega⟩
  let Δ := 1 + log (N : ℝ) ^ (-4 : ℝ)
  let V : Fin 0 → ℝ := Fin.elim0
  let W := convolutionWuWindows N Δ V
  have hb := wuSourceBox_zero_depth k N δ hN4
  have hcmp := hN0 N hNN0 hN4 he 0 Δ V hb
  have hb1 := wuSourceBox_zero_depth 1 N δ hN4
  have hup := (hM N hNM he 0 (by omega) Δ hb1.2.1 hb1.2.2.1 V
    hb1.2.2.2.1 hb1.2.2.2.2.1 hb1.2.2.2.2.2 s hs hs10).1
  have hT := wu_zero_depth_theta_pos hN4 hδhi W
  change (wuLowerCoefficient s + h) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W ≤
    wuBoxPhi N δ W s at hcmp
  change wuBoxPhi N δ W s ≤ (wuUpperCoefficient s + ε) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W at hup
  have := (mul_le_mul_iff_left₀ hT).mp (hcmp.trans hup)
  linarith

theorem wuEventualImprovements_bddAbove (upper : Bool) (k : ℕ) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    BddAbove (wuEventualImprovements upper k δ s) := by
  cases upper
  · exact ⟨wuUpperCoefficient s - wuLowerCoefficient s,
      fun _ hh => wuEventualImprovements_lower_le hδ hδhi hs hs10 hh⟩
  · exact ⟨wuUpperCoefficient s, fun _ hh => wuEventualImprovements_upper_le hδhi hh⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementLimits

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

noncomputable def wuImprovementAt (upper : Bool) (k : ℕ) (δ s : ℝ) (N0 : ℕ) : ℝ :=
  sSup (wuAdmissibleImprovements upper k δ s N0)

noncomputable def wuImprovementAtInfinity (upper : Bool) (k : ℕ) (δ s : ℝ) : ℝ :=
  sSup (wuEventualImprovements upper k δ s)

noncomputable def wuImprovementLimit (upper : Bool) (δ s : ℝ) : ℝ :=
  ⨅ k : ℕ, wuImprovementAtInfinity upper (k + 1) δ s

theorem wuEventualImprovements_nonempty (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    (wuEventualImprovements upper k δ s).Nonempty :=
  ⟨-1, wuEventualImprovements_neg_mem upper k hk hδ hδhi hs hs10 (by norm_num)⟩

theorem wuImprovementAtInfinity_nonneg (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    0 ≤ wuImprovementAtInfinity upper k δ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := le_csSup (wuEventualImprovements_bddAbove upper k hδ hδhi hs hs10)
    (wuEventualImprovements_neg_mem upper k hk hδ hδhi hs hs10 hε)
  change -ε ≤ wuImprovementAtInfinity upper k δ s at h
  linarith

theorem wuImprovementAtInfinity_upper_bound {k : ℕ} (hk : 1 ≤ k) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    wuImprovementAtInfinity true k δ s ≤ wuUpperCoefficient s :=
  csSup_le (wuEventualImprovements_nonempty true k hk hδ hδhi hs hs10)
    (fun _ hh => wuEventualImprovements_upper_le hδhi hh)

theorem wuImprovementAtInfinity_lower_bound {k : ℕ} (hk : 1 ≤ k) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    wuImprovementAtInfinity false k δ s ≤ wuUpperCoefficient s - wuLowerCoefficient s :=
  csSup_le (wuEventualImprovements_nonempty false k hk hδ hδhi hs hs10)
    (fun _ hh => wuEventualImprovements_lower_le hδ hδhi hs hs10 hh)

theorem wuImprovement_base_exists (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    ∃ T : ℕ, 4 ≤ T ∧ -1 ∈ wuAdmissibleImprovements upper k δ s T ∧
      ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ),
        wuSourceBox k δ N i Δ V →
        0 < boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨M, hM⟩ := wuEventualImprovements_neg_mem upper k hk hδ hδhi hs hs10
    (ε := 1) (by norm_num)
  obtain ⟨c, hc, L, hL⟩ := wu_boxTheta_lower k hδ hδhi
  refine ⟨max 4 (max M L), le_max_left _ _, ?_, ?_⟩
  · exact wuAdmissibleImprovements_mono_threshold upper k δ s
      ((le_max_left M L).trans (le_max_right _ _)) hM
  · intro N hN i Δ V hb
    have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
    have hNL : L ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    exact (by positivity : 0 < c * (N : ℝ) / log N ^ (5 * k + 2)).trans_le
      (hL N hNL i hb.1 Δ hb.2.1 hb.2.2.1 V hb.2.2.2.2.1 hb.2.2.2.2.2)

theorem wuImprovementAt_mem_of_positive_theta (upper : Bool) {k N0 : ℕ} {δ s : ℝ}
    (hne : (wuAdmissibleImprovements upper k δ s N0).Nonempty)
    (hθ : ∀ N : ℕ, N0 ≤ N → 4 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        0 < boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)) :
    wuImprovementAt upper k δ s N0 ∈ wuAdmissibleImprovements upper k δ s N0 := by
  intro N hN hN4 he i Δ V hb
  have hT := hθ N hN hN4 he i Δ V hb
  cases upper
  · have hbound : wuImprovementAt false k δ s N0 ≤
        wuBoxPhi N δ (convolutionWuWindows N Δ V) s /
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) -
          wuLowerCoefficient s := by
      apply csSup_le hne
      intro h hh
      have hc := hh N hN hN4 he i Δ V hb
      change (wuLowerCoefficient s + h) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤ _ at hc
      have := (le_div_iff₀ hT).2 hc
      linarith
    change (wuLowerCoefficient s + wuImprovementAt false k δ s N0) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤ _
    apply (le_div_iff₀ hT).1
    linarith
  · have hbound : wuImprovementAt true k δ s N0 ≤
        wuUpperCoefficient s -
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s /
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
      apply csSup_le hne
      intro h hh
      have hc := hh N hN hN4 he i Δ V hb
      change _ ≤ (wuUpperCoefficient s - h) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) at hc
      have := (div_le_iff₀ hT).2 hc
      linarith
    change _ ≤ (wuUpperCoefficient s - wuImprovementAt true k δ s N0) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)
    apply (div_le_iff₀ hT).1
    linarith

theorem wuImprovementAt_eventually_attained (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    ∀ᶠ N0 : ℕ in atTop,
      (wuAdmissibleImprovements upper k δ s N0).Nonempty ∧
      wuImprovementAt upper k δ s N0 ∈ wuAdmissibleImprovements upper k δ s N0 := by
  obtain ⟨T, _, hT, hθ⟩ := wuImprovement_base_exists upper k hk hδ hδhi hs hs10
  filter_upwards [eventually_ge_atTop T] with N0 hN0
  have hne : (wuAdmissibleImprovements upper k δ s N0).Nonempty :=
    ⟨-1, wuAdmissibleImprovements_mono_threshold upper k δ s hN0 hT⟩
  exact ⟨hne, wuImprovementAt_mem_of_positive_theta upper hne
    (fun N hN _ _ i Δ V hb => hθ N (hN0.trans hN) i Δ V hb)⟩

theorem wuImprovementAt_tendsto (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    Tendsto (wuImprovementAt upper k δ s) atTop
      (𝓝 (wuImprovementAtInfinity upper k δ s)) := by
  obtain ⟨T, _, hT, _⟩ := wuImprovement_base_exists upper k hk hδ hδhi hs hs10
  have hne : ∀ n : ℕ, (wuAdmissibleImprovements upper k δ s (max T n)).Nonempty :=
    fun n => ⟨-1, wuAdmissibleImprovements_mono_threshold upper k δ s
      (le_max_left _ _) hT⟩
  have hE := wuEventualImprovements_bddAbove upper k hδ hδhi hs hs10
  have hsub : ∀ n : ℕ, wuAdmissibleImprovements upper k δ s n ⊆
      wuEventualImprovements upper k δ s :=
    fun n _ hh => ⟨n, hh⟩
  have hmono : Monotone (fun n => wuImprovementAt upper k δ s (max T n)) := by
    intro m n hmn
    exact csSup_le_csSup (hE.mono (hsub _)) (hne m)
      (wuAdmissibleImprovements_mono_threshold upper k δ s (max_le_max_left T hmn))
  have hlub : IsLUB (Set.range (fun n => wuImprovementAt upper k δ s (max T n)))
      (wuImprovementAtInfinity upper k δ s) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact csSup_le_csSup hE (hne n) (hsub _)
    · intro b hb
      apply csSup_le (wuEventualImprovements_nonempty upper k hk hδ hδhi hs hs10)
      intro h ⟨n, hn⟩
      have hmem := wuAdmissibleImprovements_mono_threshold upper k δ s
        (le_max_right T n) hn
      exact (le_csSup (hE.mono (hsub _)) hmem).trans (hb ⟨n, rfl⟩)
  have ht := tendsto_atTop_isLUB hmono hlub
  apply ht.congr'
  filter_upwards [eventually_ge_atTop T] with n hn
  rw [max_eq_right hn]

theorem wuImprovementAtInfinity_antitone (upper : Bool) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    Antitone (fun k : ℕ => wuImprovementAtInfinity upper (k + 1) δ s) := by
  intro k l hkl
  exact csSup_le_csSup (wuEventualImprovements_bddAbove upper (k + 1) hδ hδhi hs hs10)
    (wuEventualImprovements_nonempty upper (l + 1) (by omega) hδ hδhi hs hs10)
    (wuEventualImprovements_antitone_depth upper hδ (by linarith) (by omega))

theorem wuImprovementAtInfinity_tendsto (upper : Bool) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    Tendsto (fun k : ℕ => wuImprovementAtInfinity upper (k + 1) δ s) atTop
      (𝓝 (wuImprovementLimit upper δ s)) := by
  apply tendsto_atTop_ciInf (wuImprovementAtInfinity_antitone upper hδ hδhi hs hs10)
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact wuImprovementAtInfinity_nonneg upper (k + 1) (by omega) hδ hδhi hs hs10

theorem wuImprovementLimit_nonneg (upper : Bool) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    0 ≤ wuImprovementLimit upper δ s := by
  exact le_ciInf (fun k => wuImprovementAtInfinity_nonneg upper (k + 1)
    (by omega) hδ hδhi hs hs10)

theorem wuImprovementLimit_le_fixed_depth (upper : Bool) (k : ℕ) {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    wuImprovementLimit upper δ s ≤ wuImprovementAtInfinity upper (k + 1) δ s := by
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact wuImprovementAtInfinity_nonneg upper (l + 1) (by omega) hδ hδhi hs hs10

theorem wuImprovementComparison_mono {i N : ℕ} {δ s h h' : ℝ}
    {W : Fin i → Finset ℕ} (upper : Bool)
    (hθ : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W)
    (hle : h ≤ h') (hc : wuImprovementComparison upper N δ W s h') :
    wuImprovementComparison upper N δ W s h := by
  cases upper <;> simp only [wuImprovementComparison, Bool.false_eq_true,
    ite_false, ite_true] at hc ⊢ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hθ]

theorem wuEventualImprovements_downward (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s h h' : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10)
    (hle : h ≤ h') (hh : h' ∈ wuEventualImprovements upper k δ s) :
    h ∈ wuEventualImprovements upper k δ s := by
  obtain ⟨M, hM⟩ := hh
  obtain ⟨T, _, _, hθ⟩ := wuImprovement_base_exists upper k hk hδ hδhi hs hs10
  refine ⟨max M T, ?_⟩
  intro N hN hN4 he i Δ V hb
  exact wuImprovementComparison_mono upper
    (hθ N ((le_max_right _ _).trans hN) i Δ V hb).le hle
    (hM N ((le_max_left _ _).trans hN) hN4 he i Δ V hb)

theorem wuImprovementLimit_sub_mem (upper : Bool) (k : ℕ) {δ s ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    wuImprovementLimit upper δ s - ε ∈ wuEventualImprovements upper (k + 1) δ s := by
  have hlt : wuImprovementLimit upper δ s - ε <
      sSup (wuEventualImprovements upper (k + 1) δ s) :=
    (sub_lt_self _ hε).trans_le
      (wuImprovementLimit_le_fixed_depth upper k hδ hδhi hs hs10)
  obtain ⟨h, hh, hgt⟩ := exists_lt_of_lt_csSup
    (wuEventualImprovements_nonempty upper (k + 1) (by omega) hδ hδhi hs hs10) hlt
  exact wuEventualImprovements_downward upper (k + 1) (by omega)
    hδ hδhi hs hs10 hgt.le hh

theorem wuImprovementLimit_bounds {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    0 ≤ wuImprovementLimit true δ s ∧
      wuImprovementLimit true δ s ≤ wuUpperCoefficient s ∧
      0 ≤ wuImprovementLimit false δ s ∧
      wuImprovementLimit false δ s ≤ wuUpperCoefficient s - wuLowerCoefficient s := by
  exact ⟨wuImprovementLimit_nonneg true hδ hδhi hs hs10,
    (wuImprovementLimit_le_fixed_depth true 0 hδ hδhi hs hs10).trans
      (wuImprovementAtInfinity_upper_bound le_rfl hδ hδhi hs hs10),
    wuImprovementLimit_nonneg false hδ hδhi hs hs10,
    (wuImprovementLimit_le_fixed_depth false 0 hδ hδhi hs hs10).trans
      (wuImprovementAtInfinity_lower_bound le_rfl hδ hδhi hs hs10)⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingPermutation

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem convolutionCoeff_permute {i : ℕ} (W : Fin i → Finset ℕ)
    (e : Equiv.Perm (Fin i)) (d : ℕ) :
    convolutionCoeff (W ∘ e) d = convolutionCoeff W d := by
  unfold convolutionCoeff
  apply card_bij (fun t _ => t ∘ e.symm)
  · intro t ht
    obtain ⟨ht, hprod⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro j
      simpa using Fintype.mem_piFinset.mp ht (e.symm j)
    · simpa only [Function.comp_apply, Equiv.prod_comp] using hprod
  · intro t ht u hu heq
    funext j
    have h := congrFun heq (e j)
    simpa using h
  · intro t ht
    obtain ⟨ht, hprod⟩ := mem_filter.mp ht
    refine ⟨t ∘ e, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
    · intro j
      exact Fintype.mem_piFinset.mp ht (e j)
    · simpa only [Function.comp_apply, Equiv.prod_comp] using hprod
    · ext j
      simp

theorem boxConvolutionSupport_permute {i : ℕ} (W : Fin i → Finset ℕ)
    (e : Equiv.Perm (Fin i)) :
    boxConvolutionSupport (W ∘ e) = boxConvolutionSupport W := by
  ext d
  simp only [mem_boxConvolutionSupport, convolutionCoeff_permute]

theorem boxTheta_permute {i : ℕ} (N : ℕ) (Q : ℝ) (W : Fin i → Finset ℕ)
    (e : Equiv.Perm (Fin i)) :
    boxTheta N Q (W ∘ e) = boxTheta N Q W := by
  simp only [boxTheta, boxConvolutionSupport_permute, convolutionCoeff_permute]

theorem wuBoxPhi_permute {i : ℕ} (N : ℕ) (δ s : ℝ) (W : Fin i → Finset ℕ)
    (e : Equiv.Perm (Fin i)) :
    wuBoxPhi N δ (W ∘ e) s = wuBoxPhi N δ W s := by
  change (∑ d ∈ boxConvolutionSupport (W ∘ e), (convolutionCoeff (W ∘ e) d : ℝ) *
      (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ)) =
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ)
  simp only [boxConvolutionSupport_permute, convolutionCoeff_permute]

theorem convolutionWuWindows_permute {i : ℕ} (N : ℕ) (Δ : ℝ) (V : Fin i → ℝ)
    (e : Equiv.Perm (Fin i)) :
    convolutionWuWindows N Δ (V ∘ e) = convolutionWuWindows N Δ V ∘ e := rfl

theorem convolutionCoeff_insert_permute {i : ℕ} (P : Finset ℕ) (W : Fin i → Finset ℕ)
    (e : Equiv.Perm (Fin (i + 1))) (hP : ∀ p ∈ P, 0 < p) (d : ℕ) :
    convolutionCoeff (Fin.cons P W ∘ e) d =
      ∑ p ∈ P, if p ∣ d then convolutionCoeff W (d / p) else 0 := by
  rw [convolutionCoeff_permute, convolutionCoeff_cons P W hP]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingEndpoints

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxing_box_level_ge_lower {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) :
    (N : ℝ) ^ (δ ^ (k + 1)) ≤
      (N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j) := by
  let w := (N : ℝ) ^ (δ ^ (k + 1))
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hw : 1 < w := one_lt_rpow hNr (pow_pos hδ _)
  have hV : ∀ j, w ≤ V j := hb.2.2.2.2.1
  have hprod : 0 < ∏ j, V j := prod_pos (fun j _ => lt_of_lt_of_le (by linarith) (hV j))
  apply (le_div_iff₀ hprod).2
  by_cases hi : i = 0
  · subst i
    simp only [Fin.prod_univ_zero, mul_one]
    apply rpow_le_rpow_of_exponent_le hNr.le
    have hp : δ ^ (k + 1) ≤ δ := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hδ.le (show δ ≤ 1 by linarith) (show 1 ≤ k + 1 by omega)
    linarith
  · have hp := boxSquaredPrefixes_product_mul_lower (Nat.pos_of_ne_zero hi)
      (by linarith : 0 ≤ w) hV hb.2.2.2.2.2
    simpa only [mul_comm] using hp

theorem reboxing_endpoint_lower {i k N : ℕ} {δ Δ α t : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (ht : 0 < t) (ht10 : t ≤ 10)
    (hα : ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) ≤ α) :
    (N : ℝ) ^ (δ ^ (k + 2)) ≤ α := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hδt : δ ≤ 1 / t := by
    apply (le_div_iff₀ ht).2
    nlinarith
  have hexp : δ ^ (k + 2) ≤ δ ^ (k + 1) * (1 / t) := by
    have hp := mul_le_mul_of_nonneg_left hδt (pow_nonneg hδ.le (k + 1))
    simpa only [show k + 2 = (k + 1) + 1 by omega, pow_succ] using hp
  calc
    _ ≤ (N : ℝ) ^ (δ ^ (k + 1) * (1 / t)) :=
      rpow_le_rpow_of_exponent_le hNr.le hexp
    _ = ((N : ℝ) ^ (δ ^ (k + 1))) ^ (1 / t) :=
      rpow_mul (by positivity : (0 : ℝ) ≤ N) _ _
    _ ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) :=
      rpow_le_rpow (rpow_nonneg (by positivity) _)
        (reboxing_box_level_ge_lower hN hδ hδhi hb) (by positivity)
    _ ≤ α := hα

theorem reboxing_endpoint_squared_product {i k N : ℕ} {δ Δ α s : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hα0 : 0 ≤ α)
    (hα : α ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s)) :
    (∏ j, V j) * α ^ 2 ≤ (N : ℝ) ^ (1 / 2 - δ) := by
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hw : 1 < (N : ℝ) ^ (δ ^ (k + 1)) := one_lt_rpow hNr (pow_pos hδ _)
  have hq : 1 < q := hw.trans_le (reboxing_box_level_ge_lower hN hδ hδhi hb)
  have hprod : 0 < ∏ j, V j :=
    prod_pos (fun j _ => (by linarith : 0 < (N : ℝ) ^ (δ ^ (k + 1))).trans_le
      (hb.2.2.2.2.1 j))
  have hs0 : 0 < s := by linarith
  have hsqrt : α ^ 2 ≤ q := by
    calc
      _ ≤ (q ^ (1 / s)) ^ (2 : ℕ) := pow_le_pow_left₀ hα0 hα 2
      _ = q ^ ((1 / s) * 2) := by
        rw [← rpow_natCast, ← rpow_mul (by linarith : 0 ≤ q)]
        norm_num
      _ ≤ q ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hq.le (by
          calc
            (1 / s) * 2 = 2 / s := by ring
            _ ≤ 1 := (div_le_one hs0).2 hs)
      _ = q := rpow_one q
  simpa only [mul_comm] using (le_div_iff₀ hprod).1 hsqrt

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingSorted

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem boxSquaredPrefixes_cons_iff {i : ℕ} {Q x : ℝ} {V : Fin i → ℝ}
    (hx : 0 < x) :
    boxSquaredPrefixes Q (Fin.cons x V) ↔
      x ^ 2 ≤ Q ∧ boxSquaredPrefixes (Q / x) V := by
  simp only [boxSquaredPrefixes_iff]
  constructor
  · intro h
    constructor
    · simpa using h 0
    · intro j
      have hj := h j.succ
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        show (0 : Fin (i + 1)) < j.succ by change 0 < j.val + 1; omega, ite_true,
        Fin.succ_lt_succ_iff] at hj
      apply (le_div_iff₀ hx).2
      nlinarith [hj]
  · rintro ⟨h0, hV⟩ j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa using h0
    · have hl := (le_div_iff₀ hx).1 (hV l)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        show (0 : Fin (i + 1)) < l.succ by change 0 < l.val + 1; omega, ite_true,
        Fin.succ_lt_succ_iff]
      nlinarith [hl]

theorem box_prefix_mul_entry_le_product {i : ℕ} {V : Fin i → ℝ}
    (hV : ∀ j, 1 ≤ V j) (j : Fin i) :
    (∏ l, if l < j then V l else 1) * V j ≤ ∏ l, V l := by
  have hle : (∏ l, if l < j then V l else 1) ≤
      ∏ l ∈ univ.erase j, V l := by
    have heq :
        (∏ l, if l < j then V l else 1) =
          ∏ l ∈ univ.erase j, if l < j then V l else 1 := by
      rw [← prod_erase_mul _ _ (mem_univ j)]
      simp
    rw [heq]
    apply prod_le_prod₀
    · intro l _
      split_ifs <;> linarith [hV l]
    · intro l _
      split_ifs <;> linarith [hV l]
  have hmul := mul_le_mul_of_nonneg_right hle (by linarith [hV j] : 0 ≤ V j)
  simpa only [prod_erase_mul _ _ (mem_univ j)] using hmul

theorem boxSquaredPrefixes_cons_of_largest {i : ℕ} {Q α : ℝ} {V : Fin i → ℝ}
    (hα : 1 ≤ α) (hV : ∀ j, 1 ≤ V j) (hmax : ∀ j, V j ≤ α)
    (hfull : (∏ j, V j) * α ^ 2 ≤ Q) :
    boxSquaredPrefixes Q (Fin.cons α V) := by
  apply (boxSquaredPrefixes_cons_iff (by linarith : 0 < α)).2
  constructor
  · have hp : 1 ≤ ∏ j, V j := one_le_prod₀ (fun j _ => hV j)
    nlinarith [sq_nonneg α]
  · rw [boxSquaredPrefixes_iff]
    intro j
    apply (le_div_iff₀ (by linarith : 0 < α)).2
    have hp := box_prefix_mul_entry_le_product hV j
    have hnon : 0 ≤ ∏ l, if l < j then V l else 1 :=
      prod_nonneg (fun l _ => by split_ifs <;> linarith [hV l])
    calc
      _ = ((∏ l, if l < j then V l else 1) * V j) * (V j * α) := by ring
      _ ≤ (∏ l, V l) * (α * α) := by
        apply mul_le_mul hp
        · nlinarith [hmax j]
        · nlinarith [hV j]
        · exact prod_nonneg (fun l _ => by linarith [hV l])
      _ ≤ Q := by nlinarith [hfull]

theorem exists_sorted_box_insertion {i : ℕ} {Q α : ℝ} {V : Fin i → ℝ}
    (hα : 1 ≤ α) (hV : ∀ j, 1 ≤ V j) (hanti : Antitone V)
    (hprefix : boxSquaredPrefixes Q V) (hfull : (∏ j, V j) * α ^ 2 ≤ Q) :
    ∃ p : Fin (i + 1), Antitone (p.insertNth α V) ∧
      boxSquaredPrefixes Q (p.insertNth α V) := by
  induction i generalizing Q with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro a b _
      have hab : a = b := Fin.ext (by omega)
      subst b
      exact le_rfl
    · simpa [boxSquaredPrefixes, Fin.prod_univ_zero] using hfull
  | succ i ih =>
    let x := V 0
    let T : Fin i → ℝ := fun j => V j.succ
    have hVeq : V = Fin.cons x T := by ext j; exact (Fin.cases rfl (fun _ => rfl) j)
    have hx : 0 < x := by dsimp [x]; linarith [hV 0]
    have hT : ∀ j, 1 ≤ T j := fun j => hV j.succ
    have hTanti : Antitone T := fun a b hab => hanti (Fin.succ_le_succ_iff.2 hab)
    have hsplit := (boxSquaredPrefixes_cons_iff hx).1 (hVeq ▸ hprefix)
    by_cases hax : x ≤ α
    · refine ⟨0, ?_, ?_⟩
      · rw [Fin.insertNth_zero']
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact le_rfl
          | succ b' => exact (hanti (Fin.zero_le b')).trans hax
        | succ a' =>
          cases b using Fin.cases with
          | zero => simp at hab
          | succ b' => exact hanti (Fin.succ_le_succ_iff.mp hab)
      · rw [Fin.insertNth_zero']
        exact boxSquaredPrefixes_cons_of_largest hα hV
          (fun j => (hanti (Fin.zero_le j)).trans hax) hfull
    · have hfullT : (∏ j, T j) * α ^ 2 ≤ Q / x := by
        apply (le_div_iff₀ hx).2
        have h := hfull
        rw [hVeq, Fin.prod_univ_succ] at h
        simpa only [Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_comm, mul_left_comm] using h
      obtain ⟨p, hpanti, hpprefix⟩ := ih hT hTanti hsplit.2 hfullT
      refine ⟨p.succ, ?_, ?_⟩ <;> rw [hVeq, Fin.insertNth_succ_cons]
      · have hmax : ∀ j : Fin (i + 1), (p.insertNth α T : Fin (i + 1) → ℝ) j ≤ x := by
          have hbound : p.insertNth α T ≤ fun _ => x :=
            Fin.insertNth_le_iff.2 ⟨(lt_of_not_ge hax).le,
              fun j => hanti (Fin.zero_le j.succ)⟩
          exact hbound
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact le_rfl
          | succ b' => exact hmax b'
        | succ a' =>
          cases b using Fin.cases with
          | zero => simp at hab
          | succ b' => exact hpanti (Fin.succ_le_succ_iff.mp hab)
      · exact (boxSquaredPrefixes_cons_iff hx).2 ⟨hsplit.1, hpprefix⟩

theorem wuSourceBox_sorted_insertion {i k N : ℕ} {δ Δ α s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (ht : 0 < t) (ht10 : t ≤ 10)
    (hαlo : ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) ≤ α)
    (hαhi : α ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s)) :
    ∃ e : Equiv.Perm (Fin (i + 1)),
      wuSourceBox (k + 1) δ N (i + 1) Δ (Fin.cons α V ∘ e) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hw : 1 < (N : ℝ) ^ (δ ^ (k + 2)) := one_lt_rpow hNr (pow_pos hδ _)
  have hαlow := reboxing_endpoint_lower hN hδ hδhi hb ht ht10 hαlo
  have hα1 : 1 ≤ α := hw.le.trans hαlow
  have hb' := wuSourceBox_mono_depth (Nat.le_succ k) hδ
    (show δ ≤ 1 by linarith) (show 1 ≤ N by omega) hb
  have hVlow : ∀ j, (N : ℝ) ^ (δ ^ (k + 2)) ≤ V j := by
    simpa only [Nat.add_assoc] using hb'.2.2.2.2.1
  have hV1 : ∀ j, 1 ≤ V j := fun j => hw.le.trans (hVlow j)
  have hfull := reboxing_endpoint_squared_product hN hδ hδhi hb hs
    (show 0 ≤ α by linarith) hαhi
  obtain ⟨p, hpanti, hpprefix⟩ := exists_sorted_box_insertion hα1 hV1
    hb.2.2.2.1 hb.2.2.2.2.2 hfull
  refine ⟨p.cycleRange, ?_⟩
  rw [Fin.cons_comp_cycleRange]
  refine ⟨Nat.succ_le_succ hb.1, hb.2.1, hb.2.2.1, hpanti, ?_, hpprefix⟩
  intro j
  rw [← Fin.cons_comp_cycleRange]
  change (N : ℝ) ^ (δ ^ (k + 1 + 1)) ≤ (Fin.cons α V : Fin (i + 1) → ℝ) (p.cycleRange j)
  simpa only [Nat.add_assoc] using
    (Fin.cases hαlow (fun l => hVlow l) (p.cycleRange j))

theorem convolutionWuWindows_cons {i : ℕ} (N : ℕ) (Δ α : ℝ) (V : Fin i → ℝ) :
    convolutionWuWindows N Δ (Fin.cons α V) =
      Fin.cons (primeWindow N (α / Δ) α) (convolutionWuWindows N Δ V) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem wuSourceBox_sorted_insertion_convolution {i k N : ℕ} {δ Δ α s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (ht : 0 < t) (ht10 : t ≤ 10)
    (hαlo : ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) ≤ α)
    (hαhi : α ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s)) :
    ∃ e : Equiv.Perm (Fin (i + 1)),
      wuSourceBox (k + 1) δ N (i + 1) Δ (Fin.cons α V ∘ e) ∧
      ∀ d : ℕ,
        convolutionCoeff (convolutionWuWindows N Δ (Fin.cons α V ∘ e)) d =
          ∑ p ∈ primeWindow N (α / Δ) α,
            if p ∣ d then convolutionCoeff (convolutionWuWindows N Δ V) (d / p) else 0 := by
  obtain ⟨e, he⟩ := wuSourceBox_sorted_insertion hN hδ hδhi hb hs ht ht10 hαlo hαhi
  refine ⟨e, he, ?_⟩
  intro d
  rw [convolutionWuWindows_permute, convolutionWuWindows_cons]
  exact convolutionCoeff_insert_permute _ _ e (fun p hp => (mem_primeWindow.mp hp).1.pos) d

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingNormalization

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open MathlibNt.SieveTheory.SingularSeries

theorem wuSingularSeries_mul_prime_of_dvd {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : p ∣ n) :
    wuSingularSeries (p * n) = wuSingularSeries n := by
  rw [wuSingularSeries_eq_liu _ (Nat.mul_pos hp.pos hn), wuSingularSeries_eq_liu _ hn]
  rw [liuSingularSeries_source_formula, liuSingularSeries_source_formula]
  have hf : (p * n).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors,
      singleton_union, insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩)]
  rw [hf]

theorem wuSingularSeries_mul_prime_of_not_dvd {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p) (hpd : ¬p ∣ n) :
    wuSingularSeries (p * n) =
      wuSingularSeries n * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  rw [wuSingularSeries_eq_liu _ (Nat.mul_pos hp.pos hn), wuSingularSeries_eq_liu _ hn]
  rw [liuSingularSeries_source_formula, liuSingularSeries_source_formula]
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors, singleton_union,
    filter_insert, ite_eq_left hp2, prod_insert]
  · ring
  · simp [Nat.mem_primeFactors, hpd]

theorem wu_inserted_arithmetic_weight {N d p : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hp : p.Prime) (hp2 : 2 < p) (hpN : p.Coprime N) :
    wuSingularSeries ((d * p) * N) / (Nat.totient (d * p) : ℝ) =
      (wuSingularSeries (d * N) / (Nat.totient d : ℝ)) *
        (if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 2)) := by
  have ht : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp2
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [show (d * p) * N = p * (d * N) by ring, show d * p = p * d by ring]
  by_cases hpd : p ∣ d
  · rw [ite_eq_left hpd, wuSingularSeries_mul_prime_of_dvd (Nat.mul_pos hd hN) hp
      (hpd.trans (dvd_mul_right d N)), Nat.totient_mul_of_dvd hpd,
      Nat.cast_mul]
    ring
  · have hpNd : ¬p ∣ d * N := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hpd h
      · exact (hp.coprime_iff_not_dvd.mp hpN) h
    rw [ite_eq_right hpd, wuSingularSeries_mul_prime_of_not_dvd (Nat.mul_pos hd hN) hp hp2 hpNd,
      Nat.totient_mul_of_prime_of_not_dvd hp hpd, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp

theorem reboxing_log_denominator {q p : ℝ} (hq : 1 < q) (hp : 0 < p) :
    log (q / p) = log q * (1 - log p / log q) := by
  rw [log_div (by linarith : q ≠ 0) hp.ne']
  have hl : log q ≠ 0 := (log_pos hq).ne'
  field_simp

theorem wu_inserted_theta_weight {N d p : ℕ} {Q : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hp : p.Prime) (hp2 : 2 < p) (hpN : p.Coprime N)
    (hQ : 1 < Q / d) :
    wuSingularSeries ((d * p) * N) /
        ((Nat.totient (d * p) : ℝ) * log (Q / (d * p))) =
      (wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))) *
        ((if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 2)) /
          (1 - log (p : ℝ) / log (Q / d))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show Q / ((d : ℝ) * p) = (Q / d) / p by ring,
    reboxing_log_denominator hQ hp0]
  rw [← div_div, wu_inserted_arithmetic_weight hN hd hp hp2 hpN]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem boxConvolution_sum_cons {i : ℕ} (P : Finset ℕ) (W : Fin i → Finset ℕ)
    (f : ℕ → ℝ) :
    (∑ m ∈ boxConvolutionSupport (Fin.cons P W),
        (convolutionCoeff (Fin.cons P W) m : ℝ) * f m) =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ p ∈ P, f (d * p) := by
  rw [boxConvolution_sum_fibres, boxConvolution_sum_fibres]
  have hset :
      Fintype.piFinset (Fin.cons P W) =
        (P ×ˢ Fintype.piFinset W).map
          (Fin.consEquiv (fun _ : Fin (i + 1) => ℕ)).toEmbedding := by
    simpa using filter_piFinset_eq_map_consEquiv
      (α := fun _ : Fin (i + 1) => ℕ) (Fin.cons P W) (fun _ => True)
  rw [hset, sum_map, sum_product, sum_comm]
  simp only [Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Nat.mul_comm]

theorem boxTheta_cons {i : ℕ} (N : ℕ) (Q : ℝ) (P : Finset ℕ) (W : Fin i → Finset ℕ) :
    boxTheta N Q (Fin.cons P W) =
      4 * AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N *
        ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ P, wuSingularSeries ((d * p) * N) /
            ((Nat.totient (d * p) : ℝ) * log (Q / (d * p))) := by
  unfold boxTheta
  simp only [mul_div_assoc]
  rw [boxConvolution_sum_cons]
  simp only [Nat.cast_mul]

theorem wuBoxPhi_cons {i : ℕ} (N : ℕ) (δ s : ℝ) (P : Finset ℕ) (W : Fin i → Finset ℕ) :
    wuBoxPhi N δ (Fin.cons P W) s =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ p ∈ P, (sourceSieveCount N (d * p) ((d * p) * N)
          (wuLocalCutoff N δ (d * p) s) : ℝ) := by
  exact boxConvolution_sum_cons P W _

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingRepeatedPrimes

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem reboxing_log_ratio_half {q p : ℝ} (hq : 1 < q) (hp : 0 < p)
    (hupper : p ≤ q ^ (1 / 2 : ℝ)) :
    1 / 2 ≤ 1 - log p / log q := by
  have hlq : 0 < log q := log_pos hq
  have hlog := log_le_log hp hupper
  rw [log_rpow (by linarith : 0 < q)] at hlog
  have hdiv : log p / log q ≤ 1 / 2 :=
    (div_le_iff₀ hlq).2 (by linarith)
  linarith

theorem reboxing_prime_weight_le_four_div {q p : ℝ} (hq : 1 < q)
    (hp : 4 ≤ p) (hupper : p ≤ q ^ (1 / 2 : ℝ)) :
    0 ≤ 1 / ((p - 2) * (1 - log p / log q)) ∧
      1 / ((p - 2) * (1 - log p / log q)) ≤ 4 / p := by
  have hlog := reboxing_log_ratio_half hq (by linarith : 0 < p) hupper
  have hden : 0 < (p - 2) * (1 - log p / log q) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨by positivity, (div_le_div_iff₀ hden (by linarith : 0 < p)).2 ?_⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ p - 2)
    (by linarith : 0 ≤ 1 - log p / log q - 1 / 2)]

theorem reboxing_repeated_prime_sum_le {N d : ℕ} {q η : ℝ}
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (hη : 0 < η)
    (hlarge : 4 ≤ (N : ℝ) ^ η) (hq : 1 < q) :
    (∑ p ∈ (primeWindow N ((N : ℝ) ^ η) (q ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d),
        1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q))) ≤
      4 / (η * (N : ℝ) ^ η) := by
  let P := (primeWindow N ((N : ℝ) ^ η) (q ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d)
  have hY : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hsub : P ⊆ largePrimeDivisors d ((N : ℝ) ^ η) := by
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpp, _, hlo, _⟩ := mem_primeWindow.mp hp
    exact mem_largePrimeDivisors.mpr ⟨hpp, hpd, hd.ne', hlo⟩
  have hc : (P.card : ℝ) ≤ (largePrimeDivisors d ((N : ℝ) ^ η)).card := by
    exact_mod_cast card_le_card hsub
  have hcard : (P.card : ℝ) ≤ 1 / η :=
    hc.trans (largePrimeDivisors_card_le_inv hN hd hdN hη)
  calc
    _ ≤ ∑ _p ∈ P, 4 / (N : ℝ) ^ η := by
      apply sum_le_sum
      intro p hp
      have hwin := mem_primeWindow.mp (mem_filter.mp hp).1
      have hp4 : (4 : ℝ) ≤ p := hlarge.trans hwin.2.2.1
      exact (reboxing_prime_weight_le_four_div hq hp4 hwin.2.2.2.le).2.trans
        (div_le_div_of_nonneg_left (by norm_num) hY hwin.2.2.1)
    _ = (P.card : ℝ) * (4 / (N : ℝ) ^ η) := by simp
    _ ≤ (1 / η) * (4 / (N : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

noncomputable def reboxingRepeatedTheta {i : ℕ} (N : ℕ) (Q η : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport W,
      ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log (Q / d))) *
      ∑ p ∈ (primeWindow N ((N : ℝ) ^ η) ((Q / d) ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d),
        1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))

theorem reboxingRepeatedTheta_le {i N : ℕ} {Q η : ℝ} {W : Fin i → Finset ℕ}
    (hN : 4 ≤ N) (hη : 0 < η) (hlarge : 4 ≤ (N : ℝ) ^ η)
    (hsupport : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ d ≤ N ∧ 1 < Q / d) :
    reboxingRepeatedTheta N Q η W ≤
      (4 / (η * (N : ℝ) ^ η)) * boxTheta N Q W := by
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN)
  unfold reboxingRepeatedTheta boxTheta
  rw [mul_left_comm (4 / (η * (N : ℝ) ^ η))]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * logarithmicIntegral N)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hs := hsupport d hd
  have hw : 0 ≤ (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
      ((Nat.totient d : ℝ) * log (Q / d)) := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos hs.1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hs.2.2).le)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (reboxing_repeated_prime_sum_le (show 1 < N by omega) hs.1 hs.2.1 hη hlarge hs.2.2) hw

theorem wu_reboxing_repeated_theta_relative (k : ℕ) {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        reboxingRepeatedTheta N ((N : ℝ) ^ (1 / 2 - δ)) η (convolutionWuWindows N Δ V) ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have ht := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, max 4 (4 / (η * ε)) ≤ (N : ℝ) ^ η :=
    ht.eventually (eventually_ge_atTop _)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hevent
  refine ⟨max 4 N0, ?_⟩
  intro N hN i Δ V hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hlarge := hN0 N ((le_max_right _ _).trans hN)
  have hs : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      0 < d ∧ d ≤ N ∧ 1 < (N : ℝ) ^ (1 / 2 - δ) / d := by
    intro d hd
    have hd' := wuLocal_support_bounds (show 1 ≤ N by omega)
      hδ hδhi hb.2.2.2.2.1 ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
    refine ⟨hd'.1, hd'.2.1, ?_⟩
    exact (one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
      (wuLocalExponent_pos k hδ hδhi)).trans_le hd'.2.2
  have hT : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
    unfold boxTheta
    apply mul_nonneg
    · have hli := box_trueLi_lower hN4
      have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      have hli0 : 0 ≤ logarithmicIntegral N :=
        (div_nonneg (Nat.cast_nonneg N) (mul_nonneg (by norm_num) hl.le)).trans hli
      exact mul_nonneg (by norm_num) hli0
    · apply sum_nonneg
      intro d hd
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (wuSingularSeries_pos _ (Nat.mul_pos (hs d hd).1 (by omega))).le)
        (mul_nonneg (Nat.cast_nonneg _) (log_pos (hs d hd).2.2).le)
  have hcoef : 4 / (η * (N : ℝ) ^ η) ≤ ε := by
    have hY : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    apply (div_le_iff₀ (mul_pos hη hY)).2
    have hh := (div_le_iff₀ (mul_pos hη hε)).1 ((le_max_right _ _).trans hlarge)
    nlinarith [hh]
  exact (reboxingRepeatedTheta_le hN4 hη ((le_max_left _ _).trans hlarge) hs).trans
    (mul_le_mul_of_nonneg_right hcoef hT)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingGeometric

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def reboxingAlpha (q Δ t j : ℝ) : ℝ :=
  q ^ (1 / t) * Δ ^ j

theorem reboxingAlpha_pos {q Δ t j : ℝ} (hq : 0 < q) (hΔ : 0 < Δ) :
    0 < reboxingAlpha q Δ t j :=
  mul_pos (rpow_pos_of_pos hq _) (rpow_pos_of_pos hΔ _)

theorem reboxingAlpha_zero (q Δ t : ℝ) :
    reboxingAlpha q Δ t 0 = q ^ (1 / t) := by
  simp [reboxingAlpha]

theorem reboxingAlpha_step {q Δ t j : ℝ} (hΔ : 0 < Δ) :
    reboxingAlpha q Δ t (j + 1) = reboxingAlpha q Δ t j * Δ := by
  simp [reboxingAlpha, rpow_add hΔ, mul_assoc]

theorem reboxingAlpha_strictMono {q Δ t : ℝ} (hq : 0 < q) (hΔ : 1 < Δ) :
    StrictMono (reboxingAlpha q Δ t) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_exponent_lt hΔ hab)
    (rpow_pos_of_pos hq _)

theorem reboxingAlpha_exists_terminal {q Δ s t : ℝ}
    (hq : 1 ≤ q) (hΔ : 1 < Δ) (hs : 0 < s) (hst : s ≤ t) :
    ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
      q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) := by
  have ha : 0 < q ^ (1 / t) := rpow_pos_of_pos (by linarith) _
  have hle : q ^ (1 / t) ≤ q ^ (1 / s) :=
    rpow_le_rpow_of_exponent_le hq (one_div_le_one_div_of_le hs hst)
  obtain ⟨r, hr, hr'⟩ := exists_nat_pow_near ((one_le_div ha).2 hle) hΔ
  refine ⟨r, ?_, ?_⟩
  · simpa [reboxingAlpha, mul_comm] using (le_div_iff₀ ha).1 hr
  · simpa [reboxingAlpha, rpow_add (by linarith : 0 < Δ), pow_succ,
      mul_comm, mul_left_comm, mul_assoc] using (div_lt_iff₀ ha).1 hr'

theorem reboxingAlpha_terminal_unique {q Δ s t : ℝ} {r n : ℕ}
    (hq : 0 < q) (hΔ : 1 < Δ)
    (hr : reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
      q ^ (1 / s) < reboxingAlpha q Δ t (r + 1))
    (hn : reboxingAlpha q Δ t n ≤ q ^ (1 / s) ∧
      q ^ (1 / s) < reboxingAlpha q Δ t (n + 1)) : r = n := by
  have hm := (reboxingAlpha_strictMono (t := t) hq hΔ).monotone
  have h1 : ¬r < n := by
    intro h
    have hh := hm (show (r : ℝ) + 1 ≤ n by exact_mod_cast h)
    exact (not_lt_of_ge (hh.trans hn.1)) hr.2
  have h2 : ¬n < r := by
    intro h
    have hh := hm (show (n : ℝ) + 1 ≤ r by exact_mod_cast h)
    exact (not_lt_of_ge (hh.trans hr.1)) hn.2
  omega

theorem reboxingAlpha_partition {q Δ t x : ℝ} (hq : 0 < q) (hΔ : 1 < Δ)
    (r : ℕ) :
    reboxingAlpha q Δ t 0 ≤ x ∧ x < reboxingAlpha q Δ t r ↔
      ∃! j : ℕ, j < r ∧ reboxingAlpha q Δ t j ≤ x ∧
        x < reboxingAlpha q Δ t (j + 1) := by
  have hm := reboxingAlpha_strictMono (t := t) hq hΔ
  constructor
  · intro hx
    have ha : 0 < q ^ (1 / t) := rpow_pos_of_pos hq _
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
      ((one_le_div ha).2 (by simpa [reboxingAlpha] using hx.1)) hΔ
    have hlo : reboxingAlpha q Δ t j ≤ x := by
      simpa [reboxingAlpha, mul_comm] using (le_div_iff₀ ha).1 hj
    have hhi : x < reboxingAlpha q Δ t (j + 1) := by
      simpa [reboxingAlpha, rpow_add (by linarith : 0 < Δ), pow_succ,
        mul_comm, mul_left_comm, mul_assoc] using (div_lt_iff₀ ha).1 hj'
    have hjr : j < r := by
      by_contra h
      have := hm.monotone (show (r : ℝ) ≤ j by exact_mod_cast (by omega : r ≤ j))
      linarith [hx.2]
    refine ⟨j, ⟨hjr, hlo, hhi⟩, ?_⟩
    rintro n ⟨_, hnlo, hnhi⟩
    have hnj : ¬n < j := by
      intro h
      have := hm.monotone (show (n : ℝ) + 1 ≤ j by exact_mod_cast h)
      linarith
    have hjn : ¬j < n := by
      intro h
      have := hm.monotone (show (j : ℝ) + 1 ≤ n by exact_mod_cast h)
      linarith
    omega
  · rintro ⟨j, ⟨hjr, hlo, hhi⟩, _⟩
    constructor
    · exact (hm.monotone (by positivity : (0 : ℝ) ≤ j)).trans hlo
    · exact hhi.trans_le (hm.monotone
        (show (j : ℝ) + 1 ≤ r by exact_mod_cast hjr))

theorem reboxingAlpha_sum_partition {q Δ t : ℝ} (hq : 0 < q) (hΔ : 1 < Δ)
    (N r : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), f p) =
      ∑ j ∈ range r, ∑ p ∈ primeWindow N
        (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1)), f p := by
  induction r with
  | zero =>
    have he : primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t 0) = ∅ := by
      ext p
      simp only [mem_primeWindow, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hlo, hhi⟩
      linarith
    simp [he]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    let a := reboxingAlpha q Δ t
    have hm := (reboxingAlpha_strictMono (t := t) hq hΔ).monotone
    have he : primeWindow N (a 0) (a (r + 1)) =
        primeWindow N (a 0) (a r) ∪ primeWindow N (a r) (a (r + 1)) := by
      ext p
      simp only [mem_union, mem_primeWindow]
      have h0 := hm (show (0 : ℝ) ≤ r by positivity)
      have h1 := hm (show (r : ℝ) ≤ r + 1 by linarith)
      constructor
      · rintro ⟨hp, hc, hlo, hhi⟩
        by_cases h : (p : ℝ) < a r
        · exact Or.inl ⟨hp, hc, hlo, h⟩
        · exact Or.inr ⟨hp, hc, le_of_not_gt h, hhi⟩
      · rintro (⟨hp, hc, hlo, hhi⟩ | ⟨hp, hc, hlo, hhi⟩)
        · exact ⟨hp, hc, hlo, hhi.trans_le h1⟩
        · exact ⟨hp, hc, h0.trans hlo, hhi⟩
    have hd : Disjoint (primeWindow N (a 0) (a r))
        (primeWindow N (a r) (a (r + 1))) := by
      apply disjoint_left.mpr
      intro p hp hp'
      have h1 := (mem_primeWindow.mp hp).2.2.2
      have h2 := (mem_primeWindow.mp hp').2.2.1
      linarith
    simp only [Nat.cast_add, Nat.cast_one]
    change (∑ p ∈ primeWindow N (a 0) (a (r + 1)), f p) = _
    rw [he, sum_union hd]

theorem reboxingAlpha_convolution_sum_partition {i : ℕ} {q Δ t : ℝ}
    (hq : 0 < q) (hΔ : 1 < Δ) (N r : ℕ) (W : Fin i → Finset ℕ)
    (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), f d p) =
      ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t j)
          (reboxingAlpha q Δ t (j + 1)), f d p := by
  simp_rw [reboxingAlpha_sum_partition hq hΔ, mul_sum]
  exact sum_comm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementMonotonicity

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem wuSourceBox_phi_mono {k N i : ℕ} {δ Δ s t : ℝ} {V : Fin i → ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hN : 4 ≤ N)
    (hb : wuSourceBox k δ N i Δ V) (hs : 1 ≤ s) (hst : s ≤ t) :
    wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
      wuBoxPhi N δ (convolutionWuWindows N Δ V) t := by
  apply wuBoxPhi_mono_parameter _ _ (by linarith) hst
  intro d hd
  exact (wuVariableRosserLevel_geometry (by omega) hδ hδhi
    hb.2.2.2.2.1 hb.2.2.2.2.2 hd hs).2.1.le

theorem wuAdmissibleImprovements_upper_shift {k N0 : ℕ} {δ s t h : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t)
    (hh : h ∈ wuAdmissibleImprovements true k δ t N0) :
    h + wuUpperCoefficient s - wuUpperCoefficient t ∈
      wuAdmissibleImprovements true k δ s N0 := by
  intro N hN hN4 he i Δ V hb
  have hcmp := (wuSourceBox_phi_mono hδ hδhi hN4 hb hs hst).trans
    (hh N hN hN4 he i Δ V hb)
  change _ ≤ (wuUpperCoefficient t - h) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) at hcmp
  change _ ≤ (wuUpperCoefficient s -
    (h + wuUpperCoefficient s - wuUpperCoefficient t)) * _
  convert hcmp using 1
  ring

theorem wuAdmissibleImprovements_lower_shift {k N0 : ℕ} {δ s t h : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t)
    (hh : h ∈ wuAdmissibleImprovements false k δ s N0) :
    h + wuLowerCoefficient s - wuLowerCoefficient t ∈
      wuAdmissibleImprovements false k δ t N0 := by
  intro N hN hN4 he i Δ V hb
  have hcmp := (hh N hN hN4 he i Δ V hb).trans
    (wuSourceBox_phi_mono hδ hδhi hN4 hb hs hst)
  change (wuLowerCoefficient s + h) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤ _ at hcmp
  change (wuLowerCoefficient t +
    (h + wuLowerCoefficient s - wuLowerCoefficient t)) * _ ≤ _
  convert hcmp using 1
  ring

theorem wu_effective_upper_fixed_depth_mono (k : ℕ) (hk : 1 ≤ k) {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t) (ht10 : t ≤ 10) :
    wuUpperCoefficient s - wuImprovementAtInfinity true k δ s ≤
      wuUpperCoefficient t - wuImprovementAtInfinity true k δ t := by
  have hsup : wuImprovementAtInfinity true k δ t ≤
      wuImprovementAtInfinity true k δ s + wuUpperCoefficient t - wuUpperCoefficient s := by
    apply csSup_le (wuEventualImprovements_nonempty true k hk hδ hδhi (hs.trans hst) ht10)
    intro h ⟨N0, hN0⟩
    have hm : h + wuUpperCoefficient s - wuUpperCoefficient t ∈
        wuEventualImprovements true k δ s :=
      ⟨N0, wuAdmissibleImprovements_upper_shift hδ hδhi hs hst hN0⟩
    have hbound := le_csSup
      (wuEventualImprovements_bddAbove true k hδ hδhi hs (hst.trans ht10)) hm
    change _ ≤ wuImprovementAtInfinity true k δ s at hbound
    linarith
  linarith

theorem wu_effective_lower_fixed_depth_mono (k : ℕ) (hk : 1 ≤ k) {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t) (ht10 : t ≤ 10) :
    wuLowerCoefficient s + wuImprovementAtInfinity false k δ s ≤
      wuLowerCoefficient t + wuImprovementAtInfinity false k δ t := by
  have hsup : wuImprovementAtInfinity false k δ s ≤
      wuImprovementAtInfinity false k δ t + wuLowerCoefficient t - wuLowerCoefficient s := by
    apply csSup_le (wuEventualImprovements_nonempty false k hk hδ hδhi hs (hst.trans ht10))
    intro h ⟨N0, hN0⟩
    have hm : h + wuLowerCoefficient s - wuLowerCoefficient t ∈
        wuEventualImprovements false k δ t :=
      ⟨N0, wuAdmissibleImprovements_lower_shift hδ hδhi hs hst hN0⟩
    have hbound := le_csSup
      (wuEventualImprovements_bddAbove false k hδ hδhi (hs.trans hst) ht10) hm
    change _ ≤ wuImprovementAtInfinity false k δ t at hbound
    linarith
  linarith

theorem wu_effective_upper_limit_mono {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t) (ht10 : t ≤ 10) :
    wuUpperCoefficient s - wuImprovementLimit true δ s ≤
      wuUpperCoefficient t - wuImprovementLimit true δ t := by
  apply le_of_tendsto_of_tendsto
    ((wuImprovementAtInfinity_tendsto true hδ hδhi hs (hst.trans ht10)).const_sub _)
    ((wuImprovementAtInfinity_tendsto true hδ hδhi (hs.trans hst) ht10).const_sub _)
  exact Eventually.of_forall (fun k => wu_effective_upper_fixed_depth_mono (k + 1)
    (by omega) hδ hδhi hs hst ht10)

theorem wu_effective_lower_limit_mono {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hst : s ≤ t) (ht10 : t ≤ 10) :
    wuLowerCoefficient s + wuImprovementLimit false δ s ≤
      wuLowerCoefficient t + wuImprovementLimit false δ t := by
  apply le_of_tendsto_of_tendsto
    ((wuImprovementAtInfinity_tendsto false hδ hδhi hs (hst.trans ht10)).const_add _)
    ((wuImprovementAtInfinity_tendsto false hδ hδhi (hs.trans hst) ht10).const_add _)
  exact Eventually.of_forall (fun k => wu_effective_lower_fixed_depth_mono (k + 1)
    (by omega) hδ hδhi hs hst ht10)

theorem wuImprovementLimit_upper_antitone_initial {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    AntitoneOn (wuImprovementLimit true δ) (Icc 1 3) := by
  intro s hs t ht hst
  have hm := wu_effective_upper_limit_mono hδ hδhi hs.1 hst (by linarith [ht.2])
  have hAs : wuUpperCoefficient s = 1 :=
    jr1965F_normalized_initial (by linarith [hs.1]) hs.2
  have hAt : wuUpperCoefficient t = 1 :=
    jr1965F_normalized_initial (by linarith [ht.1]) ht.2
  rw [hAs, hAt] at hm
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementIntegrals

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory

open scoped Classical Topology Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem continuousOn_wuUpperCoefficient :
    ContinuousOn wuUpperCoefficient (Ioi 0) :=
  (continuousOn_id.mul continuousOn_jr1965F).div_const _

theorem continuousOn_wuLowerCoefficient :
    ContinuousOn wuLowerCoefficient (Ioi 0) :=
  (continuousOn_id.mul continuousOn_jr1965f).div_const _

theorem wuImprovementAtInfinity_intervalIntegrable (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (wuImprovementAtInfinity upper k δ) volume a b := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < a) hx.1
  cases upper
  · have hm : MonotoneOn (fun s => wuLowerCoefficient s +
        wuImprovementAtInfinity false k δ s) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro s hs t ht hst
      exact wu_effective_lower_fixed_depth_mono k hk hδ hδhi
        (ha.trans hs.1) hst (ht.2.trans hb)
    have hi := hm.intervalIntegrable (μ := volume)
    have hc := (continuousOn_wuLowerCoefficient.mono hsub).intervalIntegrable (μ := volume)
    convert hi.sub hc using 1
    ext s
    ring
  · have hm : MonotoneOn (fun s => wuUpperCoefficient s -
        wuImprovementAtInfinity true k δ s) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro s hs t ht hst
      exact wu_effective_upper_fixed_depth_mono k hk hδ hδhi
        (ha.trans hs.1) hst (ht.2.trans hb)
    have hi := hm.intervalIntegrable (μ := volume)
    have hc := (continuousOn_wuUpperCoefficient.mono hsub).intervalIntegrable (μ := volume)
    convert hc.sub hi using 1
    ext s
    ring

theorem wuImprovementLimit_intervalIntegrable (upper : Bool) {δ a b : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (wuImprovementLimit upper δ) volume a b := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < a) hx.1
  cases upper
  · have hm : MonotoneOn (fun s => wuLowerCoefficient s +
        wuImprovementLimit false δ s) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro s hs t ht hst
      exact wu_effective_lower_limit_mono hδ hδhi
        (ha.trans hs.1) hst (ht.2.trans hb)
    have hi := hm.intervalIntegrable (μ := volume)
    have hc := (continuousOn_wuLowerCoefficient.mono hsub).intervalIntegrable (μ := volume)
    convert hi.sub hc using 1
    ext s
    ring
  · have hm : MonotoneOn (fun s => wuUpperCoefficient s -
        wuImprovementLimit true δ s) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro s hs t ht hst
      exact wu_effective_upper_limit_mono hδ hδhi
        (ha.trans hs.1) hst (ht.2.trans hb)
    have hi := hm.intervalIntegrable (μ := volume)
    have hc := (continuousOn_wuUpperCoefficient.mono hsub).intervalIntegrable (μ := volume)
    convert hc.sub hi using 1
    ext s
    ring

theorem wuImprovementAtInfinity_div_intervalIntegrable (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t => wuImprovementAtInfinity upper k δ t / t) volume a b := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc a b) := by
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hab]
    intro t ht
    change t ≠ 0
    linarith [ht.1]
  simpa only [div_eq_mul_inv] using
    (wuImprovementAtInfinity_intervalIntegrable upper k hk hδ hδhi ha hab hb).mul_continuousOn hc

theorem wuImprovementLimit_div_intervalIntegrable (upper : Bool) {δ a b : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t => wuImprovementLimit upper δ t / t) volume a b := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc a b) := by
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hab]
    intro t ht
    change t ≠ 0
    linarith [ht.1]
  simpa only [div_eq_mul_inv] using
    (wuImprovementLimit_intervalIntegrable upper hδ hδhi ha hab hb).mul_continuousOn hc

theorem wuImprovementAtInfinity_div_norm_le_ten (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) :
    ‖wuImprovementAtInfinity upper k δ s / s‖ ≤ 10 := by
  have hs0 : 0 < s := by linarith
  have hH := wuImprovementAtInfinity_nonneg upper k hk hδ hδhi hs hs10
  have ha : 0 ≤ wuLowerCoefficient s :=
    div_nonneg (mul_nonneg hs0.le (jr1965f_nonneg hs0)) (by positivity)
  have hA : wuUpperCoefficient s ≤ 10 := by
    unfold wuUpperCoefficient
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hf := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant hs) hs0.le
    unfold jr1965DelayConstant at hf
    nlinarith [exp_pos eulerMascheroniConstant]
  have hbound : wuImprovementAtInfinity upper k δ s ≤ 10 := by
    cases upper
    · have h := wuImprovementAtInfinity_lower_bound hk hδ hδhi hs hs10
      linarith
    · exact (wuImprovementAtInfinity_upper_bound hk hδ hδhi hs hs10).trans hA
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hH hs0.le)]
  apply (div_le_iff₀ hs0).2
  linarith

theorem wuImprovement_integral_depth_limit (upper : Bool) {δ a b : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    Tendsto (fun k : ℕ => ∫ t in a..b, wuImprovementAtInfinity upper (k + 1) δ t / t)
      atTop (𝓝 (∫ t in a..b, wuImprovementLimit upper δ t / t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 10)
  · exact Eventually.of_forall (fun k =>
      (wuImprovementAtInfinity_div_intervalIntegrable upper (k + 1) (by omega)
        hδ hδhi ha hab hb).def'.aestronglyMeasurable)
  · apply Eventually.of_forall
    intro k
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact wuImprovementAtInfinity_div_norm_le_ten upper (k + 1) (by omega)
      hδ hδhi (ha.trans ht.1.le) (ht.2.trans hb)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact (wuImprovementAtInfinity_tendsto upper hδ hδhi
      (ha.trans ht.1.le) (ht.2.trans hb)).div_const t

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementThresholdIntegrals

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory

open scoped Classical Topology Interval

theorem wuImprovement_uniform_base_exists (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 10 → -1 ∈ wuAdmissibleImprovements upper k δ s T) ∧
      ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ),
        wuSourceBox k δ N i Δ V →
        0 < boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hbase : ∃ M : ℕ, ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
      -1 ∈ wuAdmissibleImprovements upper k δ s M := by
    cases upper
    · obtain ⟨M, hM⟩ := wu_boxPhi_lower_source_bounded k hk hδ hδhi (ε := 1) (by norm_num)
      refine ⟨M, ?_⟩
      intro s hs hs10 N hN _ he i Δ V hb
      simpa [wuImprovementComparison, wuLowerCoefficient, sub_eq_add_neg] using
        (hM N hN he i hb.1 Δ hb.2.1 hb.2.2.1 V hb.2.2.2.1
          hb.2.2.2.2.1 hb.2.2.2.2.2 s hs hs10).2
    · obtain ⟨M, hM⟩ := wu_boxPhi_upper_source_bounded k hk hδ hδhi (ε := 1) (by norm_num)
      refine ⟨M, ?_⟩
      intro s hs hs10 N hN _ he i Δ V hb
      simpa [wuImprovementComparison, wuUpperCoefficient] using
        (hM N hN he i hb.1 Δ hb.2.1 hb.2.2.1 V hb.2.2.2.1
          hb.2.2.2.2.1 hb.2.2.2.2.2 s hs hs10).1
  obtain ⟨M, hM⟩ := hbase
  obtain ⟨c, hc, L, hL⟩ := wu_boxTheta_lower k hδ hδhi
  refine ⟨max 4 (max M L), le_max_left _ _, ?_, ?_⟩
  · intro s hs hs10
    exact wuAdmissibleImprovements_mono_threshold upper k δ s
      ((le_max_left M L).trans (le_max_right _ _)) (hM s hs hs10)
  · intro N hN i Δ V hb
    have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
    have hNL : L ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    exact (by positivity : 0 < c * (N : ℝ) / log N ^ (5 * k + 2)).trans_le
      (hL N hNL i hb.1 Δ hb.2.1 hb.2.2.1 V hb.2.2.2.2.1 hb.2.2.2.2.2)

theorem wuImprovementAt_uniform_eventually_attained (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop, ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
      (wuAdmissibleImprovements upper k δ s N0).Nonempty ∧
      wuImprovementAt upper k δ s N0 ∈ wuAdmissibleImprovements upper k δ s N0 ∧
      -1 ≤ wuImprovementAt upper k δ s N0 := by
  obtain ⟨T, _, hT, hθ⟩ := wuImprovement_uniform_base_exists upper k hk hδ hδhi
  filter_upwards [eventually_ge_atTop T] with N0 hN0
  intro s hs hs10
  have hmem := wuAdmissibleImprovements_mono_threshold upper k δ s hN0 (hT s hs hs10)
  have hne : (wuAdmissibleImprovements upper k δ s N0).Nonempty := ⟨-1, hmem⟩
  have hsub : wuAdmissibleImprovements upper k δ s N0 ⊆ wuEventualImprovements upper k δ s :=
    fun _ hh => ⟨N0, hh⟩
  refine ⟨hne, wuImprovementAt_mem_of_positive_theta upper hne
    (fun N hN _ _ i Δ V hb => hθ N (hN0.trans hN) i Δ V hb), ?_⟩
  exact le_csSup ((wuEventualImprovements_bddAbove upper k hδ hδhi hs hs10).mono hsub) hmem

theorem wu_effective_threshold_uniform_monotone (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop,
      MonotoneOn (fun s => if upper then wuUpperCoefficient s - wuImprovementAt upper k δ s N0
        else wuLowerCoefficient s + wuImprovementAt upper k δ s N0) (Icc 1 10) := by
  filter_upwards [wuImprovementAt_uniform_eventually_attained upper k hk hδ hδhi] with N0 hN0
  intro s hs t ht hst
  have hsub : ∀ x : ℝ, wuAdmissibleImprovements upper k δ x N0 ⊆
      wuEventualImprovements upper k δ x := fun _ _ hh => ⟨N0, hh⟩
  cases upper
  · have hm := wuAdmissibleImprovements_lower_shift hδ hδhi hs.1 hst (hN0 s hs.1 hs.2).2.1
    have hbound := le_csSup
      ((wuEventualImprovements_bddAbove false k hδ hδhi ht.1 ht.2).mono (hsub t)) hm
    change _ ≤ wuImprovementAt false k δ t N0 at hbound
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have hm := wuAdmissibleImprovements_upper_shift hδ hδhi hs.1 hst (hN0 t ht.1 ht.2).2.1
    have hbound := le_csSup
      ((wuEventualImprovements_bddAbove true k hδ hδhi hs.1 hs.2).mono (hsub s)) hm
    change _ ≤ wuImprovementAt true k δ s N0 at hbound
    simp only [ite_true]
    linarith

theorem wuImprovementAt_eventually_intervalIntegrable (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    ∀ᶠ N0 : ℕ in atTop,
      IntervalIntegrable (fun t => wuImprovementAt upper k δ t N0 / t) volume a b := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < a) hx.1
  have hsub' : uIcc a b ⊆ Icc (1 : ℝ) 10 := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha hb
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc a b) :=
    continuousOn_id.inv₀ (fun t ht => (hsub ht).ne')
  filter_upwards [wu_effective_threshold_uniform_monotone upper k hk hδ hδhi] with N0 hN0
  have hraw : IntervalIntegrable (fun t => wuImprovementAt upper k δ t N0) volume a b := by
    cases upper
    · have hm : MonotoneOn (fun s => wuLowerCoefficient s +
          wuImprovementAt false k δ s N0) (uIcc a b) := by
        simpa using hN0.mono hsub'
      have hi := hm.intervalIntegrable (μ := volume)
      have hc := (continuousOn_wuLowerCoefficient.mono hsub).intervalIntegrable (μ := volume)
      convert hi.sub hc using 1
      ext s
      ring
    · have hm : MonotoneOn (fun s => wuUpperCoefficient s -
          wuImprovementAt true k δ s N0) (uIcc a b) := by
        simpa using hN0.mono hsub'
      have hi := hm.intervalIntegrable (μ := volume)
      have hc := (continuousOn_wuUpperCoefficient.mono hsub).intervalIntegrable (μ := volume)
      convert hc.sub hi using 1
      ext s
      ring
  simpa only [div_eq_mul_inv] using hraw.mul_continuousOn hinv

theorem wuImprovementAt_uniform_div_norm_bound (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop, ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
      ‖wuImprovementAt upper k δ s N0 / s‖ ≤ 10 := by
  filter_upwards [wuImprovementAt_uniform_eventually_attained upper k hk hδ hδhi] with N0 hN0
  intro s hs hs10
  have hs0 : 0 < s := by linarith
  have hlow := (hN0 s hs hs10).2.2
  have hE : wuImprovementAt upper k δ s N0 ∈ wuEventualImprovements upper k δ s :=
    ⟨N0, (hN0 s hs hs10).2.1⟩
  have hup := le_csSup (wuEventualImprovements_bddAbove upper k hδ hδhi hs hs10) hE
  have hdiv : wuImprovementAt upper k δ s N0 / s ≤
      wuImprovementAtInfinity upper k δ s / s := div_le_div_of_nonneg_right hup hs0.le
  have hnorm := wuImprovementAtInfinity_div_norm_le_ten upper k hk hδ hδhi hs hs10
  rw [Real.norm_eq_abs] at hnorm ⊢
  apply abs_le.2
  constructor
  · apply (le_div_iff₀ hs0).2
    linarith
  · exact hdiv.trans ((le_abs_self _).trans hnorm)

theorem wuImprovement_integral_threshold_limit (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    Tendsto (fun N0 : ℕ => ∫ t in a..b, wuImprovementAt upper k δ t N0 / t)
      atTop (𝓝 (∫ t in a..b, wuImprovementAtInfinity upper k δ t / t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 10)
  · filter_upwards [wuImprovementAt_eventually_intervalIntegrable upper k hk hδ hδhi ha hab hb]
      with N0 hN0
    exact hN0.def'.aestronglyMeasurable
  · filter_upwards [wuImprovementAt_uniform_div_norm_bound upper k hk hδ hδhi] with N0 hN0
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact hN0 t (ha.trans ht.1.le) (ht.2.trans hb)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact (wuImprovementAt_tendsto upper k hk hδ hδhi
      (ha.trans ht.1.le) (ht.2.trans hb)).div_const t

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBlockComparison

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem wu_reboxed_block_comparison (upper : Bool) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t α : ℝ, 2 ≤ s → 0 < t → t ≤ 10 →
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) ≤ α →
        α ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) →
      ∀ u : ℝ, 1 ≤ u → u ≤ 10 →
        wuImprovementComparison upper N δ
          (Fin.cons (primeWindow N (α / Δ) α) (convolutionWuWindows N Δ V))
          u (wuImprovementAt upper (k + 1) δ u N0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (wuImprovementAt_uniform_eventually_attained upper (k + 1) (by omega) hδ
      (show δ < 1 / 2 by linarith))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t α hs ht ht10 hαlo hαhi u hu hu10
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  obtain ⟨e, hbox⟩ := wuSourceBox_sorted_insertion (show 2 ≤ N by omega)
    hδ hδhi hb hs ht ht10 hαlo hαhi
  have hgain := (hT N0 ((le_max_right _ _).trans hN0) u hu hu10).2.1
  have hcmp := hgain N hN hN4 he (i + 1) Δ (Fin.cons α V ∘ e) hbox
  rw [convolutionWuWindows_permute, convolutionWuWindows_cons] at hcmp
  unfold wuImprovementComparison at hcmp ⊢
  rw [wuBoxPhi_permute, boxTheta_permute] at hcmp
  exact hcmp

theorem wu_reboxed_block_upper_lower (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t α : ℝ, 2 ≤ s → 0 < t → t ≤ 10 →
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t) ≤ α →
        α ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) →
      ∀ u : ℝ, 1 ≤ u → u ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let P := primeWindow N (α / Δ) α
        let S := ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ P, (sourceSieveCount N (d * p) ((d * p) * N)
            (wuLocalCutoff N δ (d * p) u) : ℝ)
        (wuLowerCoefficient u + wuImprovementAt false (k + 1) δ u N0) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (Fin.cons P W) ≤ S ∧
          S ≤ (wuUpperCoefficient u - wuImprovementAt true (k + 1) δ u N0) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (Fin.cons P W) := by
  obtain ⟨T1, hT1, hupper⟩ := wu_reboxed_block_comparison true k hδ hδhi
  obtain ⟨T2, _, hlower⟩ := wu_reboxed_block_comparison false k hδ hδhi
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t α hs ht ht10 hαlo hαhi u hu hu10
  have hu' := hupper N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t α hs ht ht10 hαlo hαhi u hu hu10
  have hl' := hlower N0 ((le_max_right _ _).trans hN0) N hN he
    i Δ V hb s t α hs ht ht10 hαlo hαhi u hu hu10
  simp only [wuImprovementComparison, Bool.false_eq_true, ite_false, ite_true,
    wuBoxPhi_cons] at hu' hl'
  exact ⟨hl', hu'⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerGeometry

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

open scoped Classical

noncomputable def truncatedSixthLowerAlpha : ℝ := 100 / 1327

noncomputable def truncatedSixthLowerBeta : ℝ := 25 / 206

noncomputable def truncatedSixthLowerSigma : ℝ := 1 / 2 - 3 * truncatedSixthLowerAlpha

noncomputable def truncatedSixthLowerLambda : ℝ := 1 / 2 - 2 * truncatedSixthLowerAlpha

noncomputable def truncatedSixthLowerC (δ : ℝ) : ℝ := 1 / 2 - δ

noncomputable def truncatedSixthLowerS (δ x y : ℝ) : ℝ :=
  (truncatedSixthLowerC δ - x - y) / truncatedSixthLowerAlpha

def truncatedSixthLowerRegion (δ x y : ℝ) : Prop :=
  truncatedSixthLowerAlpha ≤ x ∧ x ≤ truncatedSixthLowerBeta ∧
    truncatedSixthLowerBeta ≤ y ∧ y ≤ truncatedSixthLowerSigma ∧
    x + y ≤ truncatedSixthLowerC δ - 2 * truncatedSixthLowerAlpha

def truncatedSixthLowerAdmissibleRegion (δ x y : ℝ) : Prop :=
  truncatedSixthLowerRegion δ x y ∧ y ≤ truncatedSixthLowerC δ / 2

def truncatedSixthLowerWedge (δ x y : ℝ) : Prop :=
  truncatedSixthLowerRegion δ x y ∧ truncatedSixthLowerC δ / 2 < y

noncomputable def truncatedSixthLowerFdelta (δ : ℝ) : ℝ :=
  4 * ∫ x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
    ∫ y in truncatedSixthLowerBeta..truncatedSixthLowerSigma,
      if truncatedSixthLowerRegion δ x y then
        wuLowerCoefficient (truncatedSixthLowerS δ x y) /
          (x * y * (truncatedSixthLowerC δ - x - y)) else 0

noncomputable def truncatedSixthLowerHadmdelta (δ : ℝ) : ℝ :=
  4 * ∫ x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
    ∫ y in truncatedSixthLowerBeta..truncatedSixthLowerSigma,
      if truncatedSixthLowerAdmissibleRegion δ x y then
        wuImprovementLimit false δ (truncatedSixthLowerS δ x y) /
          (x * y * (truncatedSixthLowerC δ - x - y)) else 0

noncomputable def truncatedSixthLowerF6lin : ℝ := truncatedSixthLowerFdelta 0

theorem truncatedSixthLower_parameters :
    0 < truncatedSixthLowerAlpha ∧
      truncatedSixthLowerAlpha < truncatedSixthLowerBeta ∧
      truncatedSixthLowerBeta < truncatedSixthLowerSigma ∧
      truncatedSixthLowerSigma < 1 / 3 ∧
      0 < 2 * truncatedSixthLowerAlpha - truncatedSixthLowerBeta := by
  norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerBeta, truncatedSixthLowerSigma]

theorem truncatedSixthLower_region_bounds {δ x y : ℝ}
    (hδ : 0 ≤ δ) (h : truncatedSixthLowerRegion δ x y) :
    0 < x ∧ 0 < y ∧
      2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ - x - y ∧
      2 ≤ truncatedSixthLowerS δ x y ∧ truncatedSixthLowerS δ x y ≤ 5 := by
  obtain ⟨hx, _, hy, _, hsum⟩ := h
  have hp := truncatedSixthLower_parameters
  have hd : 2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ - x - y := by linarith
  refine ⟨hp.1.trans_le hx, (hp.1.trans hp.2.1).trans_le hy, hd, ?_, ?_⟩
  · exact (le_div_iff₀ hp.1).mpr hd
  · apply (div_le_iff₀ hp.1).mpr
    norm_num [truncatedSixthLowerC, truncatedSixthLowerAlpha, truncatedSixthLowerBeta] at *
    linarith

theorem truncatedSixthLower_prefix_slack {δ x y : ℝ}
    (h : truncatedSixthLowerRegion δ x y) :
    2 * x + y ≤ truncatedSixthLowerC δ -
      (2 * truncatedSixthLowerAlpha - truncatedSixthLowerBeta) := by
  obtain ⟨_, hx, _, _, hsum⟩ := h
  linarith

theorem truncatedSixthLower_depth_two {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    δ ^ 3 < truncatedSixthLowerAlpha := by
  have hpow := pow_le_pow_left₀ hδ.le hδhi.le 3
  norm_num [truncatedSixthLowerAlpha] at *
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerSieve

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem truncatedSixthLower_sifted_selected {N p q n : ℕ} {z : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ (p : ℝ)) (hzq : z ≤ (q : ℝ)) :
    Sifted ((p * q) * N) n z ↔ Sifted N n z := by
  rw [show (p * q) * N = N * p * q by ring,
    sifted_mul_modulus_of_le hq hzq, sifted_mul_modulus_of_le hp hzp]

theorem truncatedSixthLower_carrier_bridge {N p q : ℕ} {z : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ (p : ℝ)) (hzq : z ≤ (q : ℝ)) :
    sourceSieveCarrier N (p * q) ((p * q) * N) z = sieveCarrier N (p * q) N z ∧
      sourceSieveCarrier N (p * q) N z = sieveCarrier N (p * q) N z := by
  constructor
  · rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right (p * q) N)]
    ext r
    simp only [sieveCarrier, mem_filter,
      truncatedSixthLower_sifted_selected hp hq hzp hzq]
  · rw [sourceSieveCarrier_eq_ite, ite_eq_left]
    exact (sifted_mul_iff _ _ _ _).mpr
      ⟨sifted_prime_of_le hp hzp, sifted_prime_of_le hq hzq⟩

theorem truncatedSixthLower_local_product {N p q : ℕ} {z : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ (p : ℝ)) (hzq : z ≤ (q : ℝ)) :
    localSieveProduct ((p * q) * N) z = localSieveProduct N z := by
  have he : localSievePrimes ((p * q) * N) z = localSievePrimes N z := by
    ext r
    simp only [mem_localSievePrimes, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hrz, hr, _, hrN⟩
      exact ⟨hrz, hr, hrN⟩
    · rintro ⟨hrz, hr, hrN⟩
      have hrp : r < p := by exact_mod_cast hrz.trans_le hzp
      have hrq : r < q := by exact_mod_cast hrz.trans_le hzq
      exact ⟨hrz, hr, ⟨(Nat.coprime_primes hr hp).mpr (ne_of_lt hrp),
        (Nat.coprime_primes hr hq).mpr (ne_of_lt hrq)⟩, hrN⟩
  simp only [localSieveProduct, he]

theorem truncatedSixthLower_bounded_signed {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, Even N → 2 ≤ N → ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = log level / log z → 2 ≤ s → s ≤ 10 →
      (logarithmicIntegral N / (Nat.totient d : ℝ)) *
        ((jr1965f s - ρ) * localSieveProduct (d * N) z) +
        ordinaryRosserRemainder false N d (⌊level⌋₊ + 1) z ≤
          (sourceSieveCount N d (d * N) z : ℝ) := by
  obtain ⟨z0, hdensity⟩ := ordinaryRosser_lower_density_canonical_bounded_local hρ
  refine ⟨z0, ?_⟩
  intro N d he hN z level s hz0 hz hlevel hs hs2 hs10
  have hlogz : 0 < log z := log_pos (by linarith)
  have hzlevel : z ≤ level := by
    apply (log_le_log_iff (by linarith : 0 < z) hlevel).mp
    have hratio : 1 ≤ log level / log z := by rw [← hs]; linarith
    simpa only [one_mul] using (le_div_iff₀ hlogz).mp hratio
  have hlevelD : level < (⌊level⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one level
  have hfinite := ordinaryRosser_lower_finite (N := N) (d := d)
    (hzlevel.trans hlevelD.le)
  have hden := hdensity N d he z level s hz0 hz hlevel hs hs2 hs10
  have hX : 0 ≤ logarithmicIntegral N / (Nat.totient d : ℝ) :=
    div_nonneg (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0
      (by norm_num) (by exact_mod_cast hN)) (Nat.cast_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hden hX
  linarith

theorem truncatedSixthLower_pair_signed {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N p q : ℕ, Even N → 2 ≤ N →
      p.Prime → q.Prime → ∀ z level s : ℝ,
      z ≤ (p : ℝ) → z ≤ (q : ℝ) → z0 ≤ z → 2 ≤ z → 0 < level →
      s = log level / log z → 2 ≤ s → s ≤ 10 →
      (logarithmicIntegral N / (Nat.totient (p * q) : ℝ)) *
        ((jr1965f s - ρ) * localSieveProduct N z) +
        ordinaryRosserRemainder false N (p * q) (⌊level⌋₊ + 1) z ≤
          (sieveCount N (p * q) N z : ℝ) := by
  obtain ⟨z0, h⟩ := truncatedSixthLower_bounded_signed hρ
  refine ⟨z0, ?_⟩
  intro N p q he hN hp hq z level s hzp hzq hz0 hz hlevel hs hs2 hs10
  have hb := h N (p * q) he hN z level s hz0 hz hlevel hs hs2 hs10
  rw [truncatedSixthLower_local_product hp hq hzp hzq] at hb
  simpa only [sourceSieveCount, sieveCount,
    (truncatedSixthLower_carrier_bridge hp hq hzp hzq).1] using hb

end Wu2008DoubleSieve

end
