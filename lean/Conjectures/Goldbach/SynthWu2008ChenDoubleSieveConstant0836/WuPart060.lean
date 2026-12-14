import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart056
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart057

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega1Upper

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem wuOmega1Sum_eq_twice_Phi {i : ℕ} (N : ℕ) (δ t : ℝ)
    (W : Fin i → Finset ℕ) :
    wuOmega1Sum N δ t W = 2 * wuBoxPhi N δ W t := by
  unfold wuOmega1Sum wuOmega1 wuBoxPhi convolutionSieveCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem wu04_51 (k : ℕ) (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ t : ℝ, 1 ≤ t → t ≤ 10 →
        wuOmega1Sum N δ t (convolutionWuWindows N Δ V) ≤
          2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (wuImprovementAt_uniform_eventually_attained true k hk hδ hδhi)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N0 hN0 N hN he i Δ V hb t ht ht10
  have hcmp := (hT N0 ((le_max_right _ _).trans hN0) t ht ht10).2.1
    N hN ((le_max_left _ _).trans (hN0.trans hN)) he i Δ V hb
  change wuBoxPhi N δ (convolutionWuWindows N Δ V) t ≤
    (wuUpperCoefficient t - wuImprovementAt true k δ t N0) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) at hcmp
  rw [wuOmega1Sum_eq_twice_Phi, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcmp (by norm_num)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFFundamentalLemma

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

open scoped Classical

theorem exists_smallDensityDefects_fundamental_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (g : ArithmeticFunction ℝ),
          g.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P g K →
            let B := geometricSmallPrimes P D ε
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            lowerDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E ∧
            upperDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E := by
  obtain ⟨A, B, hA, hB, hactual⟩ := exists_actualT_exp_bound
  let C := max A (B * Real.exp (Real.sqrt 2))
  refine ⟨C, hA.trans_le (le_max_left _ _), ?_⟩
  intro ε hε hεsmall
  let T := max (max (Real.log 2) ((2 / ε) ^ 13)) (Real.exp 1)
  refine ⟨max 2 (Real.exp (T / ε)), le_max_left _ _, ?_⟩
  intro D hD P g hgm hg K hK hdim
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hlarge : T ≤ ε * Real.log D := by
    have h := Real.log_le_log (Real.exp_pos (T / ε))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at h
    exact (div_le_iff₀ hε).mp h |>.trans_eq (mul_comm _ _)
  have hb := (le_max_left _ _).trans hlarge
  have hl := (le_max_left _ _).trans hb
  let S := smallDensityBoundingSieve P D ε g hgm hg
  let ps := nonzeroDensityPrimes (geometricSmallPrimes P D ε) g
  let R := ⌈D ^ ε⌉₊
  let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
  have hL : 1 < D ^ ε := Real.one_lt_rpow (by linarith) hε
  have hu : 1 < D ^ (ε ^ 2) := Real.one_lt_rpow (by linarith) (sq_pos_of_pos hε)
  have hR : 2 ≤ R := by
    have : 1 < R := Nat.lt_ceil.mpr (by simpa using hL)
    omega
  have hs8 : 8 < s := (small_rounded_moving_range hD2 hε hεsmall hlarge).1
  have hs : 2 ≤ s := by linarith
  have hbudget : s ^ 13 ≤ Real.log (R : ℝ) :=
    small_rounded_power_budget hD2 hε hb
  have hlog : Real.exp 1 ≤ Real.log (R : ℝ) :=
    ((le_max_right _ _).trans hlarge).trans (log_ceil_rpow_bounds hD2 hl).1
  have hcut : (R : ℝ) ^ (1 / s) = D ^ (ε ^ 2) :=
    roundedSieveCoordinate_cutoff hL hu
  have hz : 2 ≤ ⌈(R : ℝ) ^ (1 / s)⌉₊ := by
    rw [hcut]
    exact (small_rounded_cutoff_bounds hD2 hε (by linarith)).1
  have hlocal : HasDimensionOneLocalProductBound S (max K 2) :=
    smallDensityBoundingSieve_hasDimensionOneLocalProductBound P D ε g hgm hg
      (hK.trans (le_max_left _ _))
      (dimensionOneProductBound_mono hdim (le_max_left _ _))
  have hV : suzukiVProduct S (⌈D ^ (ε ^ 2)⌉₊ : ℝ) =
      ∏ p ∈ geometricSmallPrimes P D ε, (1 - g p) :=
    densityBoundingSieve_suzukiVProduct (geometricSmallPrimes P D ε)
      (smallPrimes_prime P D ε) g hgm hg
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  have hV0 : 0 ≤ ∏ p ∈ geometricSmallPrimes P D ε, (1 - g p) :=
    Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hsingle (N : ℕ) (hN : 1 ≤ N) :
      suzukiActualT S N R ⌈D ^ (ε ^ 2)⌉₊ ≤
        (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) *
          (C * (Real.exp (-(1 / ε)) +
            Real.exp (Real.sqrt K - 1 / ε) *
              (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) := by
    have hdom : s ∈ KappaOneModel.parityDomain 2 N := by
      unfold KappaOneModel.parityDomain
      split_ifs <;> simp only [Set.mem_Ioi, Set.mem_Ici] <;> linarith
    have h := hactual S (max K 2) N R s (le_max_right _ _) hlocal
      hN hR hs hdom hbudget hlog hz
    rw [hcut, hV] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (small_rounded_error_bound A B K hA.le hB.le hD2 hε hl) hV0)
  have hid := smallDensityDefects_eq_suzukiActualT P hD2 hε
    (by linarith) g hgm hg
  dsimp only at hid ⊢
  rw [hid.1, hid.2]
  exact ⟨hsingle (2 * (ps.card + 1)) (by omega),
    hsingle (2 * ps.card + 1) (by omega)⟩

theorem exists_smallWeight_source_fundamental_density :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (ω : ArithmeticFunction ℝ),
          ω.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε,
            0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
            let B := geometricSmallPrimes P D ε
            let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            |(∑ d ∈ (B.prod id).divisors,
                lowerSmallWeight P D ε d * (ω d / (d : ℝ))) - V| ≤ V * E ∧
            |(∑ d ∈ (B.prod id).divisors,
                upperSmallWeight P D ε d * (ω d / (d : ℝ))) - V| ≤ V * E := by
  obtain ⟨C, hC, hbound⟩ := exists_smallDensityDefects_fundamental_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P ω hω hg K hK hdim
  have hD2 := hD₀.trans hD
  have h := hbound D hD P (primeDensity ω) (primeDensity_isMultiplicative hω)
    hg K hK hdim
  have hid := smallWeight_source_density_identities P hD2 hε hεsmall hω
  have hlo0 := lowerDensityDefect_nonneg (L := D ^ ε) (g := primeDensity ω)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => ⟨(hg p (by simpa using hp)).1, (hg p (by simpa using hp)).2.le⟩)
  have hup0 := upperDensityDefect_nonneg (L := D ^ ε) (g := primeDensity ω)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => ⟨(hg p (by simpa using hp)).1, (hg p (by simpa using hp)).2.le⟩)
  dsimp only at h ⊢
  rw [hid.1, hid.2]
  simpa only [primeDensity_apply, sub_sub_cancel_left, abs_neg, add_sub_cancel_left,
    abs_of_nonneg hlo0, abs_of_nonneg hup0] using h

theorem exists_smallWeight_source_density_sandwich :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (ω : ArithmeticFunction ℝ),
          ω.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε,
            0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
            let B := geometricSmallPrimes P D ε
            let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            let lo := ∑ d ∈ (B.prod id).divisors,
              lowerSmallWeight P D ε d * (ω d / (d : ℝ))
            let hi := ∑ d ∈ (B.prod id).divisors,
              upperSmallWeight P D ε d * (ω d / (d : ℝ))
            V * (1 - E) ≤ lo ∧ lo ≤ V ∧ V ≤ hi ∧
              hi ≤ V * (1 + E) ∧ hi - lo ≤ 2 * V * E := by
  obtain ⟨C, hC, hbound⟩ := exists_smallWeight_source_fundamental_density
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P ω hω hg K hK hdim
  have habs := hbound D hD P ω hω hg K hK hdim
  have hbracket := smallWeight_density_bracket P (hD₀.trans hD) hε hεsmall
    (primeDensity_isMultiplicative hω) (fun p hp => ⟨(hg p hp).1, (hg p hp).2.le⟩)
  dsimp only at habs ⊢
  have hlo := (abs_le.mp habs.1).1
  have hhi := (abs_le.mp habs.2).2
  refine ⟨?_, hbracket.1, hbracket.2, ?_, ?_⟩ <;> nlinarith

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSignedDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open scoped Classical

noncomputable def smallWeightDensity (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
    (if upper then upperSmallWeight P D ε d else lowerSmallWeight P D ε d) * g d

noncomputable def signedFamilyDensity (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ (P.prod id).divisors, signedFamilyAggregate upper P D ε label d * g d

noncomputable def roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p

noncomputable def negativeRoughMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R.powerset,
    (if Even r.card then 0 else -normalizedSignedSet upper b c D r) * ∏ p ∈ r, g p

private theorem wu1742_smallWeightDensity_eq_powerset (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    smallWeightDensity upper P D ε g =
      ∑ a ∈ (geometricSmallPrimes P D ε).powerset,
        (if upper then upperSmallWeight P D ε (a.prod id)
          else lowerSmallWeight P D ε (a.prod id)) * ∏ p ∈ a, g p := by
  let B := geometricSmallPrimes P D ε
  have hsf := primeProduct_squarefree B (smallPrimes_prime P D ε)
  have hpf : (B.prod id).primeFactors = B := Nat.primeFactors_prod (smallPrimes_prime P D ε)
  rw [smallWeightDensity, sum_divisors_eq_sum_powerset hsf]
  change (∑ a ∈ (B.prod id).primeFactors.powerset, _) = _
  rw [hpf]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  exact hg.map_prod_of_subset_primeFactors (B.prod id) a
    (by simpa only [hpf] using mem_powerset.mp ha)

private theorem wu1742_prod_partition (s B : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ s, g p) = (∏ p ∈ s \ B, g p) * ∏ p ∈ s ∩ B, g p := by
  rw [← Finset.prod_union]
  · rw [sdiff_union_inter]
  · exact Finset.disjoint_left.mpr
      (fun p hp hq => (mem_sdiff.mp hp).2 (mem_inter.mp hq).2)

theorem signedFamilyDensity_partition (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    signedFamilyDensity upper P D ε label g =
      ∑ r ∈ (P \ geometricSmallPrimes P D ε).powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
        (if LooseSign upper r.card then smallWeightDensity true P D ε g
          else smallWeightDensity false P D ε g) * ∏ p ∈ r, g p := by
  let B := geometricSmallPrimes P D ε
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  have hsf := primeProduct_squarefree P hP
  have hpf : (P.prod id).primeFactors = P := Nat.primeFactors_prod hP
  have hB : B ⊆ P := Finset.filter_subset _ _
  rw [signedFamilyDensity, sum_divisors_eq_sum_powerset hsf, hpf]
  calc
    _ = ∑ s ∈ P.powerset,
        normalizedSignedSet upper b c D (s \ B) *
        signedSmallWeight upper P D ε (s \ B).card ((s ∩ B).prod id) *
        ((∏ p ∈ s \ B, g p) * ∏ p ∈ s ∩ B, g p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := mem_powerset.mp hs
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP p (hs' hp)
      have hspF : (s.prod id).primeFactors = s := Nat.primeFactors_prod hsp
      have hgs : g (s.prod id) = ∏ p ∈ s, g p :=
        hg.map_prod_of_subset_primeFactors (P.prod id) s
          (by simpa only [hpf] using hs')
      rw [signedFamilyAggregate_squarefree_normalized upper P label hD hε hlabel hhead
        (primeProduct_squarefree s hsp) (by simpa only [hspF] using hs'),
        hspF, hgs, wu1742_prod_partition s B g]
    _ = ∑ r ∈ (P \ B).powerset, ∑ a ∈ B.powerset,
        normalizedSignedSet upper b c D r *
        signedSmallWeight upper P D ε r.card (a.prod id) *
        ((∏ p ∈ r, g p) * ∏ p ∈ a, g p) := by
      simpa only [Finset.inter_eq_right.mpr hB] using
        sum_powerset_partition P B (fun r a =>
          normalizedSignedSet upper b c D r *
          signedSmallWeight upper P D ε r.card (a.prod id) *
          ((∏ p ∈ r, g p) * ∏ p ∈ a, g p))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [wu1742_smallWeightDensity_eq_powerset true P D ε hg,
        wu1742_smallWeightDensity_eq_powerset false P D ε hg]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      unfold signedSmallWeight
      by_cases hr : LooseSign upper r.card <;> simp only [hr, ite_false, ite_true]
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring

private theorem wu1742_coefficient_small_replacement (upper : Bool) (b c : ℕ → ℝ)
    (D lo hi : ℝ) (r : Finset ℕ) :
    normalizedSignedSet upper b c D r * (if LooseSign upper r.card then hi else lo) =
      (if upper then hi else lo) * normalizedSignedSet upper b c D r +
        (if upper then 1 else -1) * (hi - lo) *
          (if Even r.card then 0 else -normalizedSignedSet upper b c D r) := by
  cases upper <;> by_cases heven : Even r.card <;>
    simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      LooseSign, Bool.false_eq_true, ite_false, ite_true, heven, not_true_eq_false,
      not_false_eq_true] <;> split_ifs <;> ring

theorem signedFamilyDensity_replacement_identity (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    let B := geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (label p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    signedFamilyDensity upper P D ε label g =
      smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g +
        (if upper then 1 else -1) *
          (smallWeightDensity true P D ε g - smallWeightDensity false P D ε g) *
          negativeRoughMass upper b c D (P \ B) g := by
  dsimp only
  rw [signedFamilyDensity_partition upper P hP label hD hε hlabel hhead hg]
  simp only [roughSignedDensity, negativeRoughMass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [wu1742_coefficient_small_replacement]
  cases upper <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

theorem negativeRoughMass_bounds (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    0 ≤ negativeRoughMass upper b c D R g ∧
      negativeRoughMass upper b c D R g ≤ ∏ p ∈ R, (1 + g p) := by
  have hcoeff : ∀ r : Finset ℕ,
      0 ≤ (if Even r.card then (0 : ℝ) else -normalizedSignedSet upper b c D r) ∧
        (if Even r.card then (0 : ℝ) else -normalizedSignedSet upper b c D r) ≤ 1 := by
    intro r
    cases upper <;> by_cases heven : Even r.card <;>
      simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
        Bool.false_eq_true, ite_false, ite_true, heven] <;> (try split_ifs) <;> norm_num
  have hprod : ∀ r ∈ R.powerset, 0 ≤ ∏ p ∈ r, g p :=
    fun r hr => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hr hp))
  constructor
  · exact Finset.sum_nonneg
      (fun r hr => mul_nonneg (hcoeff r).1 (hprod r hr))
  · rw [Finset.prod_one_add]
    exact Finset.sum_le_sum (fun r hr => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoeff r).2 (hprod r hr))

theorem exists_signedFamilyDensity_replacement_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
                let E := C * (Real.exp (-(1 / ε)) +
                  Real.exp (Real.sqrt K - 1 / ε) *
                    (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                0 ≤ (if upper then 1 else -1) * δ ∧
                  |δ| ≤ 2 * V * E * ∏ p ∈ P \ B, (1 + ω p / (p : ℝ)) := by
  obtain ⟨C, hC, hfund⟩ := exists_smallWeight_source_density_sandwich
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hfund⟩ := hfund ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hD2 : 2 ≤ D := hD₀.trans hD
  have hsmall := hfund D hD P ω hω
    (fun p hp => hg p (Finset.mem_filter.mp hp).1) K hK hdim
  let B := geometricSmallPrimes P D ε
  let label := geometricSieveLabel D ε
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  let g := primeDensity ω
  let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
  let E := C * (Real.exp (-(1 / ε)) +
    Real.exp (Real.sqrt K - 1 / ε) * (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
  let gap := smallWeightDensity true P D ε g - smallWeightDensity false P D ε g
  have hgap0 : 0 ≤ gap := by
    dsimp only at hsmall
    dsimp [gap, smallWeightDensity, g]
    linarith [hsmall.2.1, hsmall.2.2.1]
  have hgap : gap ≤ 2 * V * E := by
    simpa only [gap, smallWeightDensity, Bool.false_eq_true, ite_false, ite_true,
      g, primeDensity_apply] using hsmall.2.2.2.2
  have hmax0 : 0 ≤ 2 * V * E := hgap0.trans hgap
  have hm := negativeRoughMass_bounds upper b c D (P \ B) g
    (fun p hp => (hg p (Finset.mem_sdiff.mp hp).1).1)
  have hid := signedFamilyDensity_replacement_identity upper P hP label hD2 hε
    (geometricSieveLabel_mem P hP (by linarith) hε)
    (geometricSieveLabel_head_lt P hP (by linarith) hε hcut)
    (primeDensity_isMultiplicative hω)
  change signedFamilyDensity upper P D ε label g =
    smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g +
      (if upper then 1 else -1) * gap * negativeRoughMass upper b c D (P \ B) g at hid
  have hcost : gap * negativeRoughMass upper b c D (P \ B) g ≤
      2 * V * E * ∏ p ∈ P \ B, (1 + g p) :=
    mul_le_mul hgap hm.2 hm.1 hmax0
  change 0 ≤ (if upper then 1 else -1) *
      (signedFamilyDensity upper P D ε label g -
        smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g) ∧
    |signedFamilyDensity upper P D ε label g -
      smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g| ≤
      2 * V * E * ∏ p ∈ P \ B, (1 + g p)
  rw [hid, add_sub_cancel_left]
  have hn := mul_nonneg hgap0 hm.1
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul,
    neg_mul, abs_neg, neg_neg, abs_of_nonneg hn] <;> exact ⟨hn, hcost⟩

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFRoughEuler

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open scoped Classical

private theorem wu1744_plusProduct_le_euler_mul_square {g : ℕ → ℝ}
    (R : Finset ℕ) {A : ℝ}
    (hg : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1)
    (hA : (∏ p ∈ R, (1 - g p))⁻¹ ≤ A) :
    (∏ p ∈ R, (1 + g p)) ≤ (∏ p ∈ R, (1 - g p)) * A ^ 2 := by
  let V := ∏ p ∈ R, (1 - g p)
  have hV : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr (hg p hp).2
  have hprod : (∏ p ∈ R, (1 + g p)) * V ≤ 1 := by
    rw [show V = ∏ p ∈ R, (1 - g p) from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_one₀
      (fun p hp => mul_nonneg (by linarith [(hg p hp).1])
        (sub_nonneg.mpr (hg p hp).2.le))
      (fun p _ => by nlinarith [sq_nonneg (g p)])
  have hAV : 1 ≤ A * V := (inv_le_iff_one_le_mul₀ hV).mp hA
  have hpow : 1 ≤ (A * V) ^ 2 := one_le_pow₀ hAV
  apply (mul_le_mul_iff_left₀ hV).mp
  nlinarith [show (A * V) ^ 2 = V * (V * A ^ 2) by ring]

theorem roughEulerProduct_le_normalized (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ≤
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 2 := by
  let u := D ^ (ε ^ 2)
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hD0 _
  have hlogu : Real.log u = ε ^ 2 * Real.log D := Real.log_rpow hD0 _
  have hu2 : 2 ≤ u := by
    have hexp : Real.exp 1 ≤ u := by
      apply (Real.log_le_log_iff (Real.exp_pos _) hu0).mp
      simpa only [Real.log_exp, hlogu] using hlarge
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact htwo.trans hexp
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have huD : u < D := by
    calc
      u < D ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) hε2
      _ = D := Real.rpow_one _
  have hsqrt : Real.sqrt D ≤ D := by
    nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
  have heq : P \ geometricSmallPrimes P D ε =
      P.filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpP, hpB⟩ := Finset.mem_sdiff.mp hp
      have hlow : u ≤ (p : ℝ) := by
        by_contra hn
        exact hpB (Finset.mem_filter.mpr ⟨hpP, hP p hpP, lt_of_not_ge hn⟩)
      exact Finset.mem_filter.mpr
        ⟨hpP, hP p hpP, hlow, (hcut p hp).trans_le hsqrt⟩
    · intro hp
      obtain ⟨hpP, _, hlow, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpP, fun hpB =>
        (not_lt_of_ge hlow) (Finset.mem_filter.mp hpB).2.2⟩
  apply wu1744_plusProduct_le_euler_mul_square _
    (fun p hp => hg p (Finset.mem_sdiff.mp hp).1)
  rw [heq, ← Finset.prod_inv_distrib]
  have h := hdim u D hu2 huD
  rw [hlogu] at h
  convert h using 1
  field_simp

private theorem wu1744_eulerProduct_small_mul_rough (P : Finset ℕ) (D ε : ℝ)
    (g : ℕ → ℝ) :
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) =
        ∏ p ∈ P, (1 - g p) := by
  have hB : geometricSmallPrimes P D ε ⊆ P := Finset.filter_subset _ _
  rw [mul_comm, ← Finset.prod_union Finset.sdiff_disjoint,
    Finset.sdiff_union_of_subset hB]

theorem exists_signedFamilyDensity_replacement_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (Real.exp (-(1 / ε)) +
                  Real.exp (Real.sqrt K - 1 / ε) *
                    (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                1 ≤ ε ^ 2 * Real.log D ∧
                  0 ≤ (if upper then 1 else -1) * δ ∧
                    |δ| ≤ 2 * V * E / ε ^ 4 *
                      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_signedFamilyDensity_replacement_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₁, hD₁, hbound⟩ := hbound ε hε hεsmall
  refine ⟨max D₁ (Real.exp (1 / ε ^ 2)), hD₁.trans (le_max_left _ _), ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hDold : D₁ ≤ D := (le_max_left _ _).trans hD
  have hD2 : 2 ≤ D := hD₁.trans hDold
  have hlarge : 1 ≤ ε ^ 2 * Real.log D := by
    have hh := Real.log_le_log (Real.exp_pos (1 / ε ^ 2))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hh |>.trans_eq (mul_comm _ _)
  have h := hbound D hDold P hP hcut ω hω hg K hK hdim upper
  have he := roughEulerProduct_le_normalized P hP hD2 hε hεsmall hlarge
    hcut (g := primeDensity ω) hg hdim
  dsimp only at h ⊢
  refine ⟨hlarge, h.1, h.2.trans ?_⟩
  simp only [primeDensity_apply] at he
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) from by
      have hV : 0 < ∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ)) :=
        Finset.prod_pos (fun p hp =>
        sub_pos.mpr (hg p (Finset.mem_filter.mp hp).1).2)
      have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
      positivity)
  have hid := wu1744_eulerProduct_small_mul_rough P D ε (primeDensity ω)
  simp only [primeDensity_apply] at hid
  convert hmul using 1
  rw [show 2 * (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) / ε ^ 4 *
      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 =
    2 * ((∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ)))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) / ε ^ 4 *
      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 by rw [hid]]
  ring

private theorem wu1744_exp_neg_inv_div_fourth_le {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(1 / ε)) / ε ^ 4 ≤ 120 * ε := by
  have hpow := Real.pow_div_factorial_le_exp (1 / ε) (by positivity) 5
  norm_num only [Nat.factorial] at hpow
  have hm := mul_le_mul_of_nonneg_left hpow
    (by positivity : (0 : ℝ) ≤ 120 * ε ^ 5)
  have hid : 120 * ε ^ 5 * ((1 / ε) ^ 5 / (120 : ℝ)) = 1 := by
    field_simp
  rw [hid] at hm
  rw [div_le_iff₀ (pow_pos hε 4), Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  convert hm using 1
  ring

theorem roughEuler_replacement_scalar {ε L K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L) (hK : 0 ≤ K)
    (ht : 1 ≤ ε ^ 2 * L) :
    (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
      (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 *
        (1 + K / (ε ^ 2 * L)) ^ 2 ≤
      120 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))) := by
  let t := ε ^ 2 * L
  let x := t ^ (-(1 / 3 : ℝ))
  let a := Real.exp (Real.sqrt K)
  let b := Real.exp (2 * K)
  let H := Real.exp (6 * K + 2)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hx1 : x ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) ht
        (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  have htinv : t⁻¹ ≤ x := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have htinvsq : (t⁻¹) ^ 2 ≤ x := by
    have hi : t⁻¹ ≤ 1 := by
      simpa using (inv_le_one₀ ht0).mpr ht
    nlinarith [inv_nonneg.mpr ht0.le]
  have hpoly : 2 * K + K ^ 2 ≤ b := by
    have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + K) he 2
    have hb : Real.exp K ^ 2 = b := by
      dsimp [b]
      rw [show 2 * K = K + K by ring, Real.exp_add]
      ring
    rw [hb] at hs
    nlinarith
  have hfactor : (1 + K / t) ^ 2 ≤ 1 + b * x := by
    have hi := mul_le_mul_of_nonneg_left htinv (by positivity : 0 ≤ 2 * K)
    have hisq := mul_le_mul_of_nonneg_left htinvsq (sq_nonneg K)
    have hp := mul_le_mul_of_nonneg_right hpoly hx0
    rw [div_eq_mul_inv]
    nlinarith
  have hy : (ε * L) ^ (-(1 / 3 : ℝ)) ≤ x := by
    apply Real.rpow_le_rpow_of_nonpos ht0
    · dsimp [t]
      nlinarith [mul_nonneg (sq_nonneg ε) hL.le]
    · norm_num
  have hsqrt : Real.sqrt K ≤ K + 1 := by
    nlinarith [Real.sq_sqrt hK, Real.sqrt_nonneg K, sq_nonneg (K - 1)]
  have ha : a ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hb : b ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hab : a * b ≤ H := by
    dsimp [a, b, H]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  have hcombine : (1 + a * x) * (1 + b * x) ≤ 1 + 3 * H * x := by
    have hxx : x ^ 2 ≤ x := by nlinarith
    have hxmul := mul_le_mul_of_nonneg_left hxx (mul_nonneg ha0 hb0)
    have hax := mul_le_mul_of_nonneg_right ha hx0
    have hbx := mul_le_mul_of_nonneg_right hb hx0
    have habx := mul_le_mul_of_nonneg_right hab hx0
    nlinarith
  have hbudget : x / ε ^ 4 ≤ (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
    have hep : ε ^ 12 ≤ ε ^ 2 := by
      have hh := pow_le_pow_left₀ hε.le hε1 10
      norm_num at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
        show ε ^ 12 = ε ^ 2 * ε ^ 10 by ring]
    have hx : x ≤ (ε ^ 12 * L) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right hep hL.le) (by norm_num)
    have heq : (ε ^ 12 * L) ^ (-(1 / 3 : ℝ)) =
        (ε ^ 4)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL.le,
        ← Real.rpow_natCast_mul hε.le]
      norm_num
    rw [heq] at hx
    have hh := div_le_div_of_nonneg_right hx (pow_nonneg hε.le 4)
    calc
      x / ε ^ 4 ≤ (ε ^ 4)⁻¹ * L ^ (-(1 / 3 : ℝ)) / ε ^ 4 := hh
      _ = (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by ring
  have hneg : Real.exp (-(1 / ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsource :
      Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * L) ^ (-(1 / 3 : ℝ)) ≤
          Real.exp (-(1 / ε)) * (1 + a * x) := by
    have hh := mul_le_mul_of_nonneg_left hy
      (Real.exp_pos (Real.sqrt K - 1 / ε)).le
    rw [sub_eq_add_neg, Real.exp_add] at hh ⊢
    dsimp [a]
    nlinarith
  have htotal :
      (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 *
          (1 + K / t) ^ 2 ≤
        Real.exp (-(1 / ε)) / ε ^ 4 * (1 + 3 * H * x) := by
    calc
      _ ≤ (Real.exp (-(1 / ε)) * (1 + a * x) / ε ^ 4) * (1 + b * x) :=
        mul_le_mul (div_le_div_of_nonneg_right hsource (pow_nonneg hε.le 4))
          hfactor (sq_nonneg _) (by positivity)
      _ = Real.exp (-(1 / ε)) / ε ^ 4 * ((1 + a * x) * (1 + b * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcombine (by positivity)
  have hdec := wu1744_exp_neg_inv_div_fourth_le hε
  have htail :
      Real.exp (-(1 / ε)) / ε ^ 4 * (3 * H * x) ≤
        3 * H * ((ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ))) := by
    calc
      _ = 3 * H * (Real.exp (-(1 / ε)) * (x / ε ^ 4)) := by ring
      _ ≤ 3 * H * (x / ε ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hneg (div_nonneg hx0 (pow_nonneg hε.le 4))
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)
  have htail0 : 0 ≤ (ε ^ 8)⁻¹ * H * L ^ (-(1 / 3 : ℝ)) := by positivity
  change _ ≤ 120 * (ε + (ε ^ 8)⁻¹ * H * L ^ (-(1 / 3 : ℝ)))
  change (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
    (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 * (1 + K / t) ^ 2 ≤ _
  nlinarith

theorem exists_signedFamilyDensity_replacement_target :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                0 ≤ (if upper then 1 else -1) * δ ∧
                  |δ| ≤ V * C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                    (Real.log D) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_signedFamilyDensity_replacement_normalized
  refine ⟨240 * C, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hD2 : 2 ≤ D := hD₀.trans hD
  have h := hbound D hD P hP hcut ω hω hg K hK hdim upper
  dsimp only at h ⊢
  refine ⟨h.2.1, h.2.2.trans ?_⟩
  have hs := roughEuler_replacement_scalar hε (by linarith : ε ≤ 1)
    (Real.log_pos (by linarith : 1 < D)) hK h.1
  have hV : 0 < ∏ p ∈ P, (1 - ω p / (p : ℝ)) :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * (∏ p ∈ P, (1 - ω p / (p : ℝ))) * C by positivity)
  convert hm using 1 <;> ring

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFRoughComparison

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset

open scoped Classical

noncomputable def ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
  if upper then SmallRosser.upperSetWeight D s else SmallRosser.setWeight D s

noncomputable def roughOrdinaryDensity (upper : Bool) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p

def RoughCollision (b : ℕ → ℝ) (s : Finset ℕ) : Prop :=
  ¬Set.InjOn b (↑s : Set ℕ)

def RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : Prop :=
  RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s

noncomputable def roughCollisionSets (b : ℕ → ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) :=
  R.powerset.filter (RoughCollision b)

noncomputable def roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) : Finset (Finset ℕ) :=
  R.powerset.filter (RoughBoundaryCrossing upper b c D)

noncomputable def roughCollisionMass (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ roughCollisionSets b R, ∏ p ∈ s, g p

noncomputable def roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p

theorem roughBoundaryCrossing_iff (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) :
    RoughBoundaryCrossing upper b c D s ↔
      RoundedSupport upper b D s ∧
        (((∏ p ∈ s, b p) < D ∧ D ≤ ∏ p ∈ s, c p) ∨
          ∃ p ∈ s,
            (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) ∧
            (∏ q ∈ s.filter (fun q => p ≤ q), b q) * b p ^ 2 < D ∧
            D ≤ (∏ q ∈ s.filter (fun q => p ≤ q), c q) * c p ^ 2) := by
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨hb, ?_⟩
    by_cases hprod : (∏ p ∈ s, c p) < D
    · have hbad : ¬RoundedSetAdmissible upper c D s :=
        fun h => hc ⟨hprod, h⟩
      simp only [RoundedSetAdmissible, not_forall, not_lt] at hbad
      obtain ⟨p, hp, hpar, hfail⟩ := hbad
      exact Or.inr ⟨p, hp, hpar, hb.2 p hp hpar, hfail⟩
    · exact Or.inl ⟨hb.1, le_of_not_gt hprod⟩
  · rintro ⟨hb, hbad⟩
    refine ⟨hb, ?_⟩
    intro hc
    rcases hbad with hprod | ⟨p, hp, hpar, _, hfail⟩
    · exact (not_lt_of_ge hprod.2) hc.1
    · exact (not_lt_of_ge hfail) (hc.2 p hp hpar)

theorem ordinaryRoughSet_eq_support (upper : Bool) (D : ℝ) (s : Finset ℕ) :
    ordinaryRoughSet upper D s =
      if RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s then
        (if Even s.card then 1 else -1) else 0 := by
  cases upper <;>
    simp only [ordinaryRoughSet, Bool.false_eq_true, ite_false, ite_true,
      SmallRosser.setWeight, SmallRosser.upperSetWeight,
      roundedSupport_cast_lower_iff, roundedSupport_cast_upper_iff]

theorem normalizedSignedSet_eq_ordinaryRoughSet_of_good
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p)
    (hcollision : ¬RoughCollision b s)
    (hboundary : ¬RoughBoundaryCrossing upper b c D s) :
    normalizedSignedSet upper b c D s = ordinaryRoughSet upper D s := by
  have hinj : Set.InjOn b (↑s : Set ℕ) := not_not.mp hcollision
  have hbc : RoundedSupport upper b D s ↔ RoundedSupport upper c D s :=
    ⟨fun h => Classical.byContradiction (fun hc => hboundary ⟨h, hc⟩),
      roundedSupport_mono hb (fun p hp => (hbp p hp).trans (hpc p hp))⟩
  have hcast : RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s ↔
      RoundedSupport upper b D s :=
    ⟨roundedSupport_mono hb hbp,
      fun h => roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc (hbc.mp h)⟩
  rw [ordinaryRoughSet_eq_support, hcast]
  cases upper <;>
    simp only [normalizedSignedSet, Bool.false_eq_true, ite_false, ite_true,
      normalizedUpperSet, normalizedLowerSet, TightRoundedSupport, hinj, true_and,
      ← hbc] <;> split_ifs <;> rfl

theorem normalizedSignedSet_abs_sub_le_one (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (s : Finset ℕ) :
    |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤ 1 := by
  cases upper <;> by_cases heven : Even s.card <;>
    simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      ordinaryRoughSet, SmallRosser.upperSetWeight, SmallRosser.setWeight,
      Bool.false_eq_true, ite_false, ite_true, heven] <;> split_ifs <;> norm_num

theorem normalizedSignedSet_directed_nonneg
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    0 ≤ (if upper then 1 else -1) *
      (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) := by
  cases upper <;>
    simp only [normalizedSignedSet, ordinaryRoughSet, Bool.false_eq_true,
      ite_false, ite_true, one_mul, neg_one_mul]
  · linarith [normalizedLowerSet_le_setWeight hb hbp hpc (D := D)]
  · exact sub_nonneg.mpr (upperSetWeight_le_normalizedUpperSet hb hbp hpc)

theorem normalizedSignedSet_abs_sub_le_bad
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤
      (if RoughCollision b s then 1 else 0) +
        (if RoughBoundaryCrossing upper b c D s then 1 else 0) := by
  have hunit := normalizedSignedSet_abs_sub_le_one upper b c D s
  by_cases hc : RoughCollision b s <;>
    by_cases hx : RoughBoundaryCrossing upper b c D s <;>
    simp only [hc, hx, ite_true, ite_false]
  · linarith
  · linarith
  · linarith
  · rw [normalizedSignedSet_eq_ordinaryRoughSet_of_good hb hbp hpc hc hx]
    norm_num

theorem roughSignedDensity_comparison
    (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ)
    (hb : ∀ p ∈ R, 0 ≤ b p)
    (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p)
    (hg : ∀ p ∈ R, 0 ≤ g p) :
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
  have hid :
      (if upper then (1 : ℝ) else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) =
        ∑ s ∈ R.powerset, ((if upper then 1 else -1) *
          (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s)) *
          ∏ p ∈ s, g p := by
    simp only [roughSignedDensity, roughOrdinaryDensity, ← Finset.sum_sub_distrib,
      Finset.mul_sum, sub_mul, mul_assoc]
  rw [hid]
  have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
    fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  constructor
  · apply Finset.sum_nonneg
    intro s hs
    exact mul_nonneg
      (normalizedSignedSet_directed_nonneg
        (fun p hp => hb p (mem_powerset.mp hs hp))
        (fun p hp => hbp p (mem_powerset.mp hs hp))
        (fun p hp => hpc p (mem_powerset.mp hs hp))) (hprod s hs)
  · simp only [roughCollisionMass, roughBoundaryMass, roughCollisionSets,
      roughBoundarySets, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    have hbad := normalizedSignedSet_abs_sub_le_bad
      (upper := upper) (D := D)
      (fun p hp => hb p (mem_powerset.mp hs hp))
      (fun p hp => hbp p (mem_powerset.mp hs hp))
      (fun p hp => hpc p (mem_powerset.mp hs hp))
    have hsign : (if upper then (1 : ℝ) else -1) *
        (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) ≤
        |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| := by
      cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        one_mul, neg_one_mul]
      · exact neg_le_abs _
      · exact le_abs_self _
    convert mul_le_mul_of_nonneg_right (hsign.trans hbad) (hprod s hs) using 1
    simp only [add_mul, ite_mul, one_mul, zero_mul]

theorem sum_powerset_superset_prod (R A : Finset ℕ) (hA : A ⊆ R)
    (g : ℕ → ℝ) :
    (∑ s ∈ R.powerset.filter (fun s => A ⊆ s), ∏ p ∈ s, g p) =
      (∏ p ∈ A, g p) * ∏ p ∈ R \ A, (1 + g p) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_bij (fun s _ => s \ A)
  · intro s hs
    exact mem_powerset.mpr
      (fun p hp => mem_sdiff.mpr
        ⟨mem_powerset.mp (mem_filter.mp hs).1 (mem_sdiff.mp hp).1,
          (mem_sdiff.mp hp).2⟩)
  · intro s hs t ht heq
    calc
      s = s \ A ∪ A := (sdiff_union_of_subset (mem_filter.mp hs).2).symm
      _ = t \ A ∪ A := congrArg (fun u => u ∪ A) heq
      _ = t := sdiff_union_of_subset (mem_filter.mp ht).2
  · intro t ht
    have hsub := mem_powerset.mp ht
    have hdis : Disjoint t A := disjoint_left.mpr
      (fun p hp hpa => (mem_sdiff.mp (hsub hp)).2 hpa)
    refine ⟨t ∪ A, mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩, ?_⟩
    · exact union_subset
        (fun p hp => (mem_sdiff.mp (hsub hp)).1) hA
    · exact union_sdiff_cancel_right hdis
  · intro s hs
    simpa only [mul_comm] using (Finset.prod_sdiff (f := g) (mem_filter.mp hs).2).symm

theorem sum_powerset_contains_pair_prod (R : Finset ℕ) (g : ℕ → ℝ)
    {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) :
    (∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r) =
      g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
  have hpair : ({p, q} : Finset ℕ) ⊆ R :=
    insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩
  simpa only [insert_subset_iff, singleton_subset_iff, Finset.prod_pair hpq] using
    sum_powerset_superset_prod R {p, q} hpair g

theorem roughCollision_iff_exists_pair (b : ℕ → ℝ) (s : Finset ℕ) :
    RoughCollision b s ↔ ∃ p ∈ s, ∃ q ∈ s, p < q ∧ b p = b q := by
  constructor
  · intro hc
    by_contra hn
    apply hc
    intro p hp q hq heq
    by_contra hpq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hn ⟨p, hp, q, hq, hlt, heq⟩
    · exact hn ⟨q, hq, p, hp, hgt, heq.symm⟩
  · rintro ⟨p, hp, q, hq, hpq, heq⟩ hinj
    exact (ne_of_lt hpq) (hinj hp hq heq)

noncomputable def roughCollisionPairMass (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g p * g q

theorem roughCollisionMass_le_pair_euler (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    roughCollisionMass b R g ≤
      (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
  have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
    fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  calc
    roughCollisionMass b R g =
        ∑ s ∈ R.powerset, if RoughCollision b s then ∏ p ∈ s, g p else 0 := by
      simp only [roughCollisionMass, roughCollisionSets, Finset.sum_filter]
    _ ≤ ∑ s ∈ R.powerset, ∑ p ∈ R,
        ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
          if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      have hw := hprod s hs
      have hterm : ∀ p q : ℕ,
          0 ≤ (if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0) :=
        fun _ _ => by split_ifs <;> positivity
      by_cases hc : RoughCollision b s
      · rw [ite_eq_left hc]
        obtain ⟨p, hp, q, hq, hpq, heq⟩ :=
          (roughCollision_iff_exists_pair b s).mp hc
        have hqR : q ∈ R.filter (fun q => p < q ∧ b p = b q) :=
          mem_filter.mpr ⟨mem_powerset.mp hs hq, hpq, heq⟩
        have hinner := Finset.single_le_sum (fun q _ => hterm p q) hqR
        have houter := Finset.single_le_sum
          (f := fun p => ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
            if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0)
          (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q)) (mem_powerset.mp hs hp)
        apply le_trans _ houter
        simpa only [hp, hq, and_self, ite_true] using hinner
      · rw [ite_eq_right hc]
        exact Finset.sum_nonneg
          (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q))
    _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        ∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      exact sum_powerset_contains_pair_prod R g hp (mem_filter.mp hq).1
        (ne_of_lt (mem_filter.mp hq).2.1)
    _ ≤ ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        (∏ r ∈ R, (1 + g r)) * (g p * g q) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      have hE : (∏ r ∈ R \ {p, q}, (1 + g r)) ≤ ∏ r ∈ R, (1 + g r) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ sdiff_subset
          (fun r hr => by linarith [hg r (mem_sdiff.mp hr).1])
          (fun r hr _ => by linarith [hg r hr])
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hE (mul_nonneg (hg p hp) (hg q (mem_filter.mp hq).1))
    _ = (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
      simp only [roughCollisionPairMass, Finset.mul_sum]

theorem roughSignedDensity_canonical_comparison
    (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P \ geometricSmallPrimes P D ε, 0 ≤ g p) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
  dsimp only
  apply roughSignedDensity_comparison
  · intro p _
    exact (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
  · intro p hp
    exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
      (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
  · intro p hp
    exact (geometricPrimeBox_upper P (by linarith) _ p
      (geometricSieveLabel_mem P hP hD hε p hp)).le
  · exact hg

theorem roughSignedDensity_canonical_pair_bound
    (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P \ geometricSmallPrimes P D ε, 0 ≤ g p) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g +
          roughBoundaryMass upper b c D R g := by
  dsimp only
  obtain ⟨h0, h1⟩ := roughSignedDensity_canonical_comparison upper P hP hD hε g hg
  exact ⟨h0, h1.trans (add_le_add (roughCollisionMass_le_pair_euler _ _ g hg) le_rfl)⟩

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCollisionAnalytic

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset SmallRosser

open scoped Classical

namespace CollisionAnalytic

theorem sum_le_inverseProduct_sub_one (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ S, g p) ≤ (∏ p ∈ S, (1 - g p)⁻¹) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hgp := hg p (mem_insert_self _ _)
      have hgS : ∀ q ∈ S, 0 ≤ g q ∧ g q < 1 :=
        fun q hq => hg q (mem_insert_of_mem hq)
      have hi := ih hgS
      have hsum : 0 ≤ ∑ q ∈ S, g q := sum_nonneg (fun q hq => (hgS q hq).1)
      have hfactor : 1 + g p ≤ (1 - g p)⁻¹ := by
        rw [inv_eq_one_div]
        apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
        nlinarith [sq_nonneg (g p)]
      rw [sum_insert hp, prod_insert hp]
      have hm := mul_le_mul_of_nonneg_left (show 1 + ∑ q ∈ S, g q ≤
          ∏ q ∈ S, (1 - g q)⁻¹ by linarith)
        (inv_nonneg.mpr (sub_nonneg.mpr hgp.2.le))
      have hn := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ 1 + ∑ q ∈ S, g q by positivity)
      nlinarith [mul_nonneg hgp.1 hsum]

theorem interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ} {K w z : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) (hw : 2 ≤ w) (hwz : w < z)
    (hS : S ⊆ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) :
    (∑ p ∈ S, g p) ≤ Real.log z / Real.log w * (1 + K / Real.log w) - 1 := by
  have hs := sum_le_inverseProduct_sub_one S g
    (fun p hp => hg p (mem_filter.mp (hS hp)).1)
  apply hs.trans
  apply sub_le_sub_right
  apply le_trans _ (hdim w z hw hwz)
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hS
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hS hp)).1).2.le)
  · intro p hp _
    exact (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])

theorem rough_parameters {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hεsmall : ε < 1 / 8) (hlarge : 1 ≤ ε ^ 2 * Real.log D) :
    2 ≤ D ^ (ε ^ 2) ∧ D ^ (ε ^ 2) < D ∧
      0 < Real.log D ∧ Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D := by
  have hD0 : 0 < D := by linarith
  have hlog : Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D :=
    Real.log_rpow hD0 _
  have hu : Real.exp 1 ≤ D ^ (ε ^ 2) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hD0 _)).mp
    simpa only [Real.log_exp, hlog] using hlarge
  refine ⟨(by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hu,
    ?_, Real.log_pos (by linarith), hlog⟩
  calc
    D ^ (ε ^ 2) < D ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by nlinarith)
    _ = D := Real.rpow_one _

theorem rough_prime_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D ε : ℝ) {p : ℕ} (hp : p ∈ P \ geometricSmallPrimes P D ε) :
    D ^ (ε ^ 2) ≤ (p : ℝ) := by
  by_contra h
  exact (mem_sdiff.mp hp).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1, lt_of_not_ge h⟩)

theorem sameBox_partner_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε K : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K)
    {p : ℕ} (hp : p ∈ P \ geometricSmallPrimes P D ε) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun q => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε q)
    (∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g q) ≤
      ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D) := by
  dsimp only
  have hpar := rough_parameters hD hε hεsmall hlarge
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_sdiff.mp hp).1).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) < p := by linarith
  have hθ : 0 < ε ^ 9 := pow_pos hε 9
  have hθ1 : ε ^ 9 ≤ 1 := by
    simpa using pow_le_pow_left₀ hε.le (by linarith : ε ≤ 1) 9
  have hwidth : (p : ℝ) < (p : ℝ) ^ (1 + ε ^ 9) := by
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  have hsum := interval_sum_le P
    ((P \ geometricSmallPrimes P D ε).filter (fun q => p < q ∧
      geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) =
        geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε q)))
    hg hdim hp2 hwidth (by
      intro q hq
      obtain ⟨hqR, hpq, heq⟩ := mem_filter.mp hq
      have hbp := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
        (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
      have hqu := geometricPrimeBox_upper P (by linarith) _ q
        (geometricSieveLabel_mem P hP (by linarith) hε q hqR)
      rw [← heq] at hqu
      refine mem_filter.mpr ⟨(mem_sdiff.mp hqR).1, hP q (mem_sdiff.mp hqR).1,
        ?_, hqu.trans_le ?_⟩
      · exact_mod_cast hpq.le
      · exact Real.rpow_le_rpow
          ((by norm_num : (0 : ℝ) ≤ 1).trans
            (geometricLower_one_le (by linarith) hθ.le _))
          hbp (by positivity))
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hloglow : ε ^ 2 * Real.log D ≤ Real.log (p : ℝ) := by
    rw [← hpar.2.2.2]
    exact Real.log_le_log (by positivity)
      (rough_prime_lower P hP D ε hp)
  have ht0 : 0 < ε ^ 2 * Real.log D := by positivity
  have hdiv : K / Real.log (p : ℝ) ≤ K / (ε ^ 2 * Real.log D) :=
    div_le_div_of_nonneg_left hK ht0 hloglow
  rw [Real.log_rpow hp0, mul_div_cancel_right₀ _ (ne_of_gt hlogp)] at hsum
  have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1 + ε ^ 9)
  have hn := mul_le_mul_of_nonneg_right (show 1 + ε ^ 9 ≤ 2 by linarith)
    (div_nonneg hK ht0.le)
  apply hsum.trans
  calc
    (1 + ε ^ 9) * (1 + K / Real.log (p : ℝ)) - 1 =
        ε ^ 9 + (1 + ε ^ 9) * (K / Real.log (p : ℝ)) := by ring
    _ ≤ ε ^ 9 + 2 * (K / (ε ^ 2 * Real.log D)) := add_le_add le_rfl (hm.trans hn)
    _ = _ := by ring

theorem roughCollisionPairMass_le_dimensionOne (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughCollisionPairMass b R g ≤
      (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) := by
  dsimp only
  have hpar := rough_parameters hD hε hεsmall hlarge
  have hsum := interval_sum_le P (P \ geometricSmallPrimes P D ε)
    hg hdim hpar.1 hpar.2.1 (by
      intro p hp
      refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
        rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D])
  rw [hpar.2.2.2] at hsum
  have htotal : (∑ p ∈ P \ geometricSmallPrimes P D ε, g p) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
    have hid : Real.log D / (ε ^ 2 * Real.log D) *
        (1 + K / (ε ^ 2 * Real.log D)) =
          (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      field_simp [ne_of_gt hpar.2.2.1]
    rw [hid] at hsum
    linarith
  calc
    _ ≤ ∑ p ∈ P \ geometricSmallPrimes P D ε,
        g p * (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) := by
      unfold roughCollisionPairMass
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sameBox_partner_sum_le P hP hD hε hεsmall hlarge hK hg hdim hp)
        (hg p (mem_sdiff.mp hp).1).1
    _ = (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
        ∑ p ∈ P \ geometricSmallPrimes P D ε, g p := by rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal (by positivity)

end CollisionAnalytic

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalytic

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset SmallRosser

open scoped Classical

namespace BoundaryAnalytic

theorem log_interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ}
    {K t l r δ : ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (hl : t ≤ l) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hwidth : r - l ≤ δ * t)
    (hS : ∀ p ∈ S, p ∈ P ∧ p.Prime ∧ l ≤ Real.log p ∧ Real.log p < r) :
    (∑ p ∈ S, g p) ≤ δ + 2 * K / t := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le ht0 hl
  by_cases hlr : l < r
  · have htwo : (2 : ℝ) ≤ Real.exp l := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp l := Real.exp_le_exp.mpr (ht.trans hl)
    have hs := CollisionAnalytic.interval_sum_le P S hg hdim htwo
      (Real.exp_lt_exp.mpr hlr) (by
        intro p hp
        obtain ⟨hpP, hprime, hpL, hpR⟩ := hS p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        refine mem_filter.mpr ⟨hpP, hprime, ?_, ?_⟩
        · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hpL
        · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hpR)
    simp only [Real.log_exp] at hs
    have hratio : r / l ≤ 1 + δ := by
      apply (div_le_iff₀ hl0).mpr
      have hm := mul_le_mul_of_nonneg_left hl hδ
      nlinarith
    have hquot : K / l ≤ K / t := div_le_div_of_nonneg_left hK ht0 hl
    have hprod := mul_le_mul hratio (show 1 + K / l ≤ 1 + K / t by linarith)
      (by positivity : 0 ≤ 1 + K / l) (by positivity : 0 ≤ 1 + δ)
    have htwo' := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith)
      (div_nonneg hK ht0.le)
    rw [mul_div_assoc]
    nlinarith
  · have hzero : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hs := hS p hp
      exact (not_lt_of_ge (le_of_not_gt hlr)) (hs.2.2.1.trans_lt hs.2.2.2)
    rw [hzero, sum_empty]
    positivity

def Window (D a x k : ℝ) (b : ℕ → ℝ) (p : ℕ) : Prop :=
  Real.log D / a ≤ x + k * Real.log (b p) ∧
    x + k * Real.log (b p) < Real.log D

theorem window_sum_le (P R : Finset ℕ) {D ε K x k : ℝ} {b : ℕ → ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
      (p : ℝ) < b p ^ (1 + ε ^ 9))
    (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∑ p ∈ R.filter (Window D (1 + ε ^ 9) x k b), g p) ≤
      3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) := by
  let a := 1 + ε ^ 9
  let t := ε ^ 2 * Real.log D
  let l := max t ((Real.log D / a - x) / k)
  let r := a * (Real.log D - x) / k
  have hpar := CollisionAnalytic.rough_parameters hD hε hεsmall hlarge
  have he9 : 0 < ε ^ 9 := pow_pos hε _
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have hk0 : 0 < k := by linarith
  have he7 : ε ^ 7 ≤ 1 / 8 := by
    calc
      ε ^ 7 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by omega)
      _ ≤ 1 / 8 := by simpa using hεsmall.le
  have hdelta : 0 ≤ 3 * ε ^ 7 := by positivity
  have hadiff : a - 1 / a ≤ 3 * ε ^ 9 := by
    have hh : 1 - 2 * ε ^ 9 ≤ 1 / a := by
      apply (le_div_iff₀ ha0).mpr
      dsimp [a]
      nlinarith [sq_nonneg (ε ^ 9)]
    dsimp [a] at *
    linarith
  have hwidth : r - l ≤ (3 * ε ^ 7) * t := by
    have hlow : Real.log D / a - x ≤ k * l := by
      have hh := le_max_right t ((Real.log D / a - x) / k)
      exact (div_le_iff₀ hk0).mp hh |>.trans_eq (mul_comm _ _)
    have hreq : k * r = a * (Real.log D - x) := by
      dsimp [r]
      field_simp
    have hd : k * (r - l) ≤ (a - 1 / a) * Real.log D := by
      have hdiv : Real.log D / a = (1 / a) * Real.log D := by ring
      rw [hdiv] at hlow
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hx]
    have hm := mul_le_mul_of_nonneg_right hadiff hpar.2.2.1.le
    have hid : (3 * ε ^ 7) * t = 3 * ε ^ 9 * Real.log D := by dsimp [t]; ring
    rw [hid]
    by_cases hrl : 0 ≤ r - l
    · nlinarith [mul_nonneg (sub_nonneg.mpr hk) hrl]
    · exact (le_of_not_ge hrl).trans
        (mul_nonneg (by positivity) hpar.2.2.1.le)
  apply log_interval_sum_le P _ hg hdim hK hlarge (le_max_left _ _)
    hdelta (by linarith) hwidth
  intro p hp
  obtain ⟨hpR, hpw⟩ := mem_filter.mp hp
  obtain ⟨hb1, hbp, hpb⟩ := hb p hpR
  have hb0 : 0 < b p := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p (hR hpR)).pos
  have hlogbp := Real.log_le_log hb0 hbp
  have hlogpb := Real.log_lt_log hp0 hpb
  rw [Real.log_rpow hb0] at hlogpb
  refine ⟨hR hpR, hP p (hR hpR), max_le ?_ ?_, ?_⟩
  · rw [← hpar.2.2.2]
    exact Real.log_le_log (by positivity) (hrough p hpR)
  · apply (div_le_iff₀ hk0).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogbp hk0.le
    dsimp [Window] at hpw
    dsimp [a]
    nlinarith [hpw.1]
  · apply (lt_div_iff₀ hk0).mpr
    dsimp [Window] at hpw
    have hmul := mul_lt_mul_of_pos_left hpw.2 ha0
    have hmul' := mul_lt_mul_of_pos_left hlogpb hk0
    dsimp [a] at *
    nlinarith

end BoundaryAnalytic

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

open ArithmeticFunction Finset SmallRosser SwitchingPrinciple

open SuzukiFiniteContinuousLayers SwitchingPrinciple.SuzukiLemma144KappaOne

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical

theorem roughOrdinaryDensity_lower (D : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    roughOrdinaryDensity false D B g = lowerSetDensity D g B := by
  simp only [roughOrdinaryDensity, ordinaryRoughSet, Bool.false_eq_true,
    ite_false, lowerSetDensity]

theorem roughOrdinaryDensity_upper (D : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    roughOrdinaryDensity true D B g = upperSetDensity D g B := by
  simp only [roughOrdinaryDensity, ordinaryRoughSet, ite_true, upperSetDensity]

theorem exp_sqrt_max_two_le_target {K : ℝ} (hK : 0 ≤ K) :
    Real.exp (Real.sqrt (max K 2)) ≤ Real.exp (6 * K + 2) := by
  apply Real.exp_le_exp.mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  apply max_le <;> nlinarith [sq_nonneg K]

theorem dimensionOneProductBound_subset {P B : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (hBP : B ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    DimensionOneProductBound B g K := by
  intro w z hw hwz
  apply le_trans _ (hdim w z hw hwz)
  apply prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset_filter _ hBP)
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (hBP (mem_filter.mp hp).1)).2.le)
  · intro p hp _
    have hgp := hg p (mem_filter.mp hp).1
    apply (one_le_inv₀ (sub_pos.mpr hgp.2)).mpr
    linarith [hgp.1]

theorem exists_roughOrdinaryDensity_ff_of_powerBudget :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Finset ℕ) (_hB : ∀ p ∈ B, p.Prime)
        (g : ArithmeticFunction ℝ) (_hgm : g.IsMultiplicative),
        (∀ p ∈ B, 0 ≤ g p ∧ g p < 1) →
        ∀ D z K : ℝ, 1 < D → 1 < z → z ≤ D →
          (∀ p ∈ B, (p : ℝ) < z) →
          0 ≤ K → DimensionOneProductBound B g K →
          2 ≤ Real.log D / Real.log z →
          (roundedSieveCoordinate D z) ^ 13 ≤ Real.log (⌈D⌉₊ : ℝ) →
          Real.exp 1 ≤ Real.log (⌈D⌉₊ : ℝ) →
          let V := ∏ p ∈ B, (1 - g p)
          let E := C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))
          V * (jr1965f (Real.log D / Real.log z) - E) ≤
              roughOrdinaryDensity false D B g ∧
          roughOrdinaryDensity true D B g ≤
              V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨Cmin, _hmin, hsource⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract
      sourceParameters_twelve_third_five
  obtain ⟨_C145, _Clow, C, _h145, _hlow, hC, hsource⟩ := hsource Cmin le_rfl
  let A := C * Real.exp 1 * jrHatDecayConstant
  have hC0 : 0 ≤ C := by linarith
  have hdecay0 : 0 ≤ jrHatDecayConstant := jrHatDecayConstant_pos.le
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC0 (Real.exp_pos 1).le) hdecay0
  refine ⟨A, mul_pos (mul_pos (by linarith) (Real.exp_pos 1))
    jrHatDecayConstant_pos, ?_⟩
  intro B hB g hgm hg D z K hD hz hzD hcut hK hdim hs hbudget hlog
  let S := densityBoundingSieve B hB g hgm hg
  let T := nonzeroDensityPrimes B g
  let s := roundedSieveCoordinate D z
  let r := ⌈D⌉₊
  let V := ∏ p ∈ B, (1 - g p)
  let E := A * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))
  have hr : 2 ≤ r := by
    have : 1 < r := Nat.lt_ceil.mpr (by simpa using hD)
    omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlogs : Real.log D ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by linarith) (Nat.le_ceil D)
  have hss : Real.log D / Real.log z ≤ s :=
    div_le_div_of_nonneg_right hlogs hlogz.le
  have hs2 : 2 ≤ s := hs.trans hss
  have hroot : (r : ℝ) ^ (1 / s) = z := roundedSieveCoordinate_cutoff hD hz
  have hzceil : 2 ≤ ⌈(r : ℝ) ^ (1 / s)⌉₊ := by
    rw [hroot]
    have : 1 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
    omega
  have hlocal : HasDimensionOneLocalProductBound S (max K 2) :=
    densityBoundingSieve_hasDimensionOneLocalProductBound B hB g hgm hg
      (hK.trans (le_max_left _ _))
      (dimensionOneProductBound_mono hdim (le_max_left _ _))
  have hV : suzukiVProduct S (⌈z⌉₊ : ℝ) = V :=
    densityBoundingSieve_suzukiVProduct B hB g hgm hg hcut
  have hV0 : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hsSigma : s ≤ sourceSigma (r : ℝ) 12 :=
    moving_range_of_power_budget hr0 (by linarith) hbudget hlog
  have herror (N : ℕ) :
      C * Real.exp (Real.sqrt (max K 2)) *
          errorEnvelope jr1965Section13HatLayers N (r : ℝ) 12 s *
          (Real.log (r : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ E := by
    have henv := jr_errorEnvelope_le_exp N hs2 hbudget
    have hdec : Real.exp (-s) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -s ≤ 0 by linarith)
    have hhat : errorEnvelope jr1965Section13HatLayers N (r : ℝ) 12 s ≤
        Real.exp 1 * jrHatDecayConstant := by
      apply henv.trans
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [jrHatDecayConstant_pos]) (Real.exp_pos 1).le
    have hpow : (Real.log (r : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
        (Real.log D) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlogD hlogs (by norm_num)
    calc
      _ ≤ C * Real.exp (Real.sqrt (max K 2)) *
          (Real.exp 1 * jrHatDecayConstant) *
          (Real.log D) ^ (-(1 / 3 : ℝ)) := by
        apply mul_le_mul
          (mul_le_mul_of_nonneg_left hhat (mul_nonneg hC0 (Real.exp_pos _).le))
          hpow (Real.rpow_nonneg (hlogD.le.trans hlogs) _) (by positivity)
      _ = A * Real.exp (Real.sqrt (max K 2)) *
          (Real.log D) ^ (-(1 / 3 : ℝ)) := by dsimp [A]; ring
      _ ≤ E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_sqrt_max_two_le_target hK) hA0)
        (Real.rpow_nonneg hlogD.le _)
  have hbound (N : ℕ) (hN : 1 ≤ N) :
      suzukiActualT S N r ⌈z⌉₊ ≤ V * (finiteSourceLayer 1 2 N s + E) := by
    have hdom : s ∈ KappaOneModel.parityDomain 2 N := by
      unfold KappaOneModel.parityDomain
      split_ifs <;> simp only [Set.mem_Ioi, Set.mem_Ici] <;> linarith
    have h := hsource S (max K 2) (le_max_right _ _) hlocal N hN r hr hr
      s hdom hsSigma hzceil
    rw [hroot, hV] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (herror N)) hV0)
  have hlow := hbound (2 * (T.card + 1)) (by omega)
  have hupp := hbound (2 * T.card + 1) (by omega)
  have hlowMass := finiteSourceLayer_even_le_one_sub_jr1965f (T.card + 1) hs2
  have huppMass := finiteSourceLayer_odd_le_jr1965F_sub_one T.card hs2
  have hlow' := hlow.trans
    (mul_le_mul_of_nonneg_left (add_le_add hlowMass (le_refl E)) hV0)
  have hupp' := hupp.trans
    (mul_le_mul_of_nonneg_left (add_le_add huppMass (le_refl E)) hV0)
  have hmonoF := antitoneOn_jr1965F
    (show 0 < Real.log D / Real.log z by linarith)
    (show 0 < s by linarith) hss
  have hmonof := monotoneOn_jr1965f
    (show 0 < Real.log D / Real.log z by linarith)
    (show 0 < s by linarith) hss
  have hmonoFV := mul_le_mul_of_nonneg_left hmonoF hV0
  have hmonofV := mul_le_mul_of_nonneg_left hmonof hV0
  have hid := densityBoundingSieve_actual_densities B hB g hgm hg hD hzD hcut
  dsimp only at hid ⊢
  rw [roughOrdinaryDensity_lower, roughOrdinaryDensity_upper, hid.1, hid.2]
  change V * (jr1965f (Real.log D / Real.log z) - E) ≤
      V - suzukiActualT S (2 * (T.card + 1)) r ⌈z⌉₊ ∧
    V + suzukiActualT S (2 * T.card + 1) r ⌈z⌉₊ ≤
      V * (jr1965F (Real.log D / Real.log z) + E)
  change V * jr1965F s ≤ V * jr1965F (Real.log D / Real.log z) at hmonoFV
  change V * jr1965f (Real.log D / Real.log z) ≤ V * jr1965f s at hmonofV
  constructor
  · nlinarith only [hlow', hmonofV]
  · nlinarith only [hupp', hmonoFV]

end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalyticMass

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset SmallRosser

open scoped Classical

namespace BoundaryAnalytic

theorem product_crossing_window {D a : ℝ} {b : ℕ → ℝ}
    {A : Finset ℕ} {p n : ℕ} (hD : 0 < D) (ha : 0 < a)
    (hb : ∀ q ∈ A, 0 < b q) (hp : p ∈ A)
    (hlo : (∏ q ∈ A, b q) * b p ^ n < D)
    (hhi : D ≤ (∏ q ∈ A, b q ^ a) * (b p ^ a) ^ n) :
    Window D a (∑ q ∈ A.erase p, Real.log (b q)) (n + 1) b p := by
  have hbp := hb p hp
  have hprod : 0 < ∏ q ∈ A, b q := prod_pos hb
  have hprod' : 0 < ∏ q ∈ A, b q ^ a :=
    prod_pos (fun q hq => Real.rpow_pos_of_pos (hb q hq) _)
  have hl := Real.log_lt_log (mul_pos hprod (pow_pos hbp _)) hlo
  have hh := Real.log_le_log hD hhi
  rw [Real.log_mul (ne_of_gt hprod) (ne_of_gt (pow_pos hbp _)),
    Real.log_prod (fun q hq => ne_of_gt (hb q hq)), Real.log_pow] at hl
  rw [Real.log_mul (ne_of_gt hprod')
      (ne_of_gt (pow_pos (Real.rpow_pos_of_pos hbp a) _)),
    Real.log_prod (fun q hq => ne_of_gt (Real.rpow_pos_of_pos (hb q hq) a)),
    Real.log_pow, Real.log_rpow hbp] at hh
  have heq : (∑ q ∈ A, Real.log (b q ^ a)) =
      a * ∑ q ∈ A, Real.log (b q) := by
    rw [mul_sum]
    exact sum_congr rfl (fun q hq => Real.log_rpow (hb q hq) _)
  rw [heq] at hh
  have hs := sum_erase_add A (fun q => Real.log (b q)) hp
  unfold Window
  constructor
  · apply (div_le_iff₀ ha).mpr
    nlinarith
  · nlinarith

theorem crossing_witness {upper : Bool} {D a : ℝ} {b : ℕ → ℝ}
    {s : Finset ℕ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ s, 0 < b p)
    (hc : RoughBoundaryCrossing upper b (fun p => b p ^ a) D s) :
    ∃ k ∈ ({1, 3} : Finset ℕ), ∃ A ⊆ s, ∃ p ∈ A,
      Window D a (∑ q ∈ A.erase p, Real.log (b q)) k b p := by
  obtain ⟨_, hcross⟩ := (roughBoundaryCrossing_iff _ _ _ _ _).mp hc
  rcases hcross with hfull | ⟨p, hp, _, hlo, hhi⟩
  · have hs : s.Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      simp only [he, prod_empty] at hfull
      linarith
    obtain ⟨p, hp⟩ := hs
    refine ⟨1, by simp, s, subset_rfl, p, hp, ?_⟩
    simpa using product_crossing_window (n := 0) (by linarith) ha hb hp
      (by simpa using hfull.1) (by simpa using hfull.2)
  · refine ⟨3, by simp, s.filter (fun q => p ≤ q), filter_subset _ _, p,
      mem_filter.mpr ⟨hp, le_rfl⟩, ?_⟩
    convert product_crossing_window (n := 2) (by linarith) ha
      (fun q hq => hb q (mem_filter.mp hq).1) (mem_filter.mpr ⟨hp, le_rfl⟩) hlo hhi
      using 1
    norm_num

abbrev Index := ℕ × Finset ℕ × Finset ℕ × ℕ

def reconstruct (i : Index) : Finset ℕ :=
  insert i.2.2.2 (i.2.1 ∪ i.2.2.1)

def indices (R : Finset ℕ) : Finset Index :=
  ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R))

def Valid (D a : ℝ) (b : ℕ → ℝ) (i : Index) : Prop :=
  Disjoint i.2.1 i.2.2.1 ∧ i.2.2.2 ∉ i.2.1 ∪ i.2.2.1 ∧
    Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2

theorem boundary_subset_image (R : Finset ℕ) {upper : Bool} {D a : ℝ}
    {b : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ R, 0 < b p) :
    roughBoundarySets upper b (fun p => b p ^ a) D R ⊆
      ((indices R).filter (Valid D a b)).image reconstruct := by
  intro s hs
  obtain ⟨hsR, hc⟩ := mem_filter.mp hs
  have hsR' := mem_powerset.mp hsR
  obtain ⟨k, hk, A, hAs, p, hp, hw⟩ :=
    crossing_witness hD ha (fun p hp => hb p (hsR' hp)) hc
  let S := A.erase p
  let T := s \ A
  have hSR : S ⊆ R := (erase_subset _ _).trans (hAs.trans hsR')
  have hTR : T ⊆ R := sdiff_subset.trans hsR'
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro q hqS hqT
    exact (mem_sdiff.mp hqT).2 (mem_of_mem_erase hqS)
  have hpnot : p ∉ S ∪ T := by simp [S, T, hp]
  have hrecon : reconstruct (k, S, T, p) = s := by
    unfold reconstruct
    change insert p (A.erase p ∪ (s \ A)) = s
    rw [← insert_union, insert_erase hp, union_sdiff_of_subset hAs]
  apply mem_image.mpr
  refine ⟨(k, S, T, p), mem_filter.mpr ⟨?_, hdis, hpnot, hw⟩, hrecon⟩
  exact mem_product.mpr ⟨hk, mem_product.mpr ⟨mem_powerset.mpr hSR,
    mem_product.mpr ⟨mem_powerset.mpr hTR, hsR' (hAs hp)⟩⟩⟩

theorem reconstruct_subset {R : Finset ℕ} {i : Index} (hi : i ∈ indices R) :
    reconstruct i ⊆ R := by
  obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
      i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
    simpa only [indices, mem_product, mem_powerset] using hi
  exact insert_subset hp (union_subset hS hT)

theorem mass_le_window_sums (upper : Bool) (R : Finset ℕ) {D a : ℝ}
    {b g : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ R, 0 < b p) (hg : ∀ p ∈ R, 0 ≤ g p) :
    roughBoundaryMass upper b (fun p => b p ^ a) D R g ≤
      ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
          ∑ p ∈ R.filter (Window D a (∑ q ∈ S, Real.log (b q)) k b), g p := by
  let I := (indices R).filter (Valid D a b)
  let w := fun i : Index => g i.2.2.2 * (∏ q ∈ i.2.1, g q) *
    ∏ q ∈ i.2.2.1, g q
  have hnon : ∀ s ∈ I.image reconstruct, 0 ≤ ∏ p ∈ s, g p := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact prod_nonneg (fun p hp => hg p (reconstruct_subset (mem_filter.mp hi).1 hp))
  calc
    _ ≤ ∑ s ∈ I.image reconstruct, ∏ p ∈ s, g p :=
      sum_le_sum_of_subset_of_nonneg (boundary_subset_image R hD ha hb)
        (fun s hs _ => hnon s hs)
    _ ≤ ∑ i ∈ I, ∏ p ∈ reconstruct i, g p :=
      sum_image_le_of_nonneg hnon
    _ = ∑ i ∈ I, w i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hdis, hp, _⟩ := (mem_filter.mp hi).2
      dsimp [w, reconstruct]
      rw [prod_insert hp, prod_union hdis]
      ring
    _ ≤ ∑ i ∈ indices R,
        if Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2
        then w i else 0 := by
      rw [show I = (indices R).filter (Valid D a b) from rfl, sum_filter]
      apply sum_le_sum
      intro i hi
      have hw : 0 ≤ w i := by
        obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
            i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
          simpa only [indices, mem_product, mem_powerset] using hi
        exact mul_nonneg (mul_nonneg (hg _ hp)
          (prod_nonneg (fun p hp => hg p (hS hp))))
          (prod_nonneg (fun p hp => hg p (hT hp)))
      by_cases hv : Valid D a b i
      · simp only [hv, hv.2.2, ite_true, le_refl]
      · simp only [hv, ite_false]
        split_ifs <;> linarith
    _ = _ := by
      simp only [indices, sum_product]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro p _
      dsimp [w]
      split_ifs <;> ring

theorem mass_le_dimensionOne (upper : Bool) (P R : Finset ℕ)
    {D ε K : ℝ} {b : ℕ → ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
      (p : ℝ) < b p ^ (1 + ε ^ 9))
    (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
  let B := 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)
  have hprod : ∀ S ∈ R.powerset, 0 ≤ ∏ p ∈ S, g p :=
    fun S hS => prod_nonneg (fun p hp => (hg p (hR (mem_powerset.mp hS hp))).1)
  calc
    _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
          ∑ p ∈ R.filter (Window D (1 + ε ^ 9)
            (∑ q ∈ S, Real.log (b q)) k b), g p :=
      mass_le_window_sums upper R (by linarith) (by positivity)
        (fun p hp => lt_of_lt_of_le zero_lt_one (hb p hp).1)
        (fun p hp => (hg p (hR hp)).1)
    _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) * B := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro T hT
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hprod S hS) (hprod T hT))
      apply window_sum_le P R hD hε hεsmall hlarge hK hR hP
        (sum_nonneg (fun p hp => Real.log_nonneg (hb p (mem_powerset.mp hS hp)).1))
        ?_ hb hrough hg hdim
      have hk' : k = 1 ∨ k = 3 := by simpa only [mem_insert, mem_singleton] using hk
      rcases hk' with rfl | rfl <;> norm_num
    _ = _ := by
      simp only [← sum_mul, ← mul_sum]
      rw [← prod_one_add]
      norm_num
      dsimp [B]
      ring

theorem roughBoundaryMass_le_dimensionOne (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
  dsimp only
  apply mass_le_dimensionOne upper P _ hD hε hεsmall hlarge hK
    sdiff_subset hP ?_ (fun p hp => CollisionAnalytic.rough_prime_lower P hP D ε hp)
    hg hdim
  intro p hp
  refine ⟨geometricLower_one_le (by linarith) (by positivity) _, ?_, ?_⟩
  · exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
      (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
  · exact geometricPrimeBox_upper P (by linarith) _ p
      (geometricSieveLabel_mem P hP (by linarith) hε p hp)

end BoundaryAnalytic

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensityTarget

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

open ArithmeticFunction Finset SmallRosser

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical

theorem coarseCoordinate_sqrt_bounds {D z : ℝ} (hD : 2 ≤ D)
    (hz : 2 ≤ z) (hzD : z ≤ Real.sqrt D) :
    z ≤ D ∧ 2 ≤ Real.log D / Real.log z := by
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (by linarith)
  have hsqrt0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hsq : z ^ 2 ≤ D := by nlinarith
  have hlog : Real.log (z ^ 2) ≤ Real.log D :=
    Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  refine ⟨by nlinarith, ?_⟩
  exact (le_div_iff₀ (Real.log_pos (by linarith : 1 < z))).mpr hlog

theorem coarse_rounded_power_budget {D ε z : ℝ} (hD : 2 ≤ D)
    (hε : 0 < ε) (hz : 1 < z) (huz : D ^ (ε ^ 2) ≤ z)
    (hlarge : (2 / ε ^ 2) ^ 13 ≤ Real.log D) :
    (roundedSieveCoordinate D z) ^ 13 ≤ Real.log (⌈D⌉₊ : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlog2 : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) hD
  have hceil :
      Real.log D ≤ Real.log (⌈D⌉₊ : ℝ) ∧
        Real.log (⌈D⌉₊ : ℝ) ≤ 2 * Real.log D := by
    simpa only [Real.rpow_one, one_mul] using
      log_ceil_rpow_bounds (ε := 1) hD (by simpa only [one_mul] using hlog2)
  have hlogu : ε ^ 2 * Real.log D ≤ Real.log z := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hD0 _) huz
    simpa only [Real.log_rpow hD0] using h
  have hs0 : 0 ≤ roundedSieveCoordinate D z :=
    (roundedSieveCoordinate_pos (by linarith) hz).le
  have hs : roundedSieveCoordinate D z ≤ 2 / ε ^ 2 := by
    apply (div_le_iff₀ hlogz).mpr
    have hm := mul_le_mul_of_nonneg_left hlogu (show 0 ≤ 2 / ε ^ 2 by positivity)
    have hid : 2 / ε ^ 2 * (ε ^ 2 * Real.log D) = 2 * Real.log D := by
      field_simp
    rw [hid] at hm
    exact hceil.2.trans hm
  exact (pow_le_pow_left₀ hs0 hs 13).trans (hlarge.trans hceil.1)

theorem roughOrdinaryDensity_empty (upper : Bool) {D : ℝ} (hD : 1 < D)
    (g : ℕ → ℝ) :
    roughOrdinaryDensity upper D ∅ g = 1 := by
  cases upper <;>
    simp [roughOrdinaryDensity, ordinaryRoughSet, setWeight, upperSetWeight,
      LowerAdmissibleSet, UpperAdmissibleSet, hD]

theorem exists_roughOrdinaryDensity_ff_target :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          ∀ (g : ArithmeticFunction ℝ), g.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt D →
              (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P g K →
                let R := P \ geometricSmallPrimes P D ε
                let V := ∏ p ∈ R, (1 - g p)
                let E := C * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  (Real.log D) ^ (-(1 / 3 : ℝ))
                V * (jr1965f (Real.log D / Real.log z) - E) ≤
                    roughOrdinaryDensity false D R g ∧
                roughOrdinaryDensity true D R g ≤
                    V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨C, hC, hbound⟩ := exists_roughOrdinaryDensity_ff_of_powerBudget
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  let M := max ((2 / ε ^ 2) ^ 13) (Real.exp 1)
  refine ⟨max 2 (Real.exp M), le_max_left _ _, ?_⟩
  intro D hD P hP g hgm hg z hz hzD hcut K hK hdim
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hD1 : 1 < D := by linarith
  have hz1 : 1 < z := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hlarge : M ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos M) ((le_max_right _ _).trans hD)
    simpa only [Real.log_exp] using h
  have hceil : Real.log D ≤ Real.log (⌈D⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) (Nat.le_ceil D)
  obtain ⟨hzD', hs2⟩ := coarseCoordinate_sqrt_bounds hD2 hz hzD
  let R := P \ geometricSmallPrimes P D ε
  let V := ∏ p ∈ R, (1 - g p)
  let E := C * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
    (Real.log D) ^ (-(1 / 3 : ℝ))
  have hR : R ⊆ P := sdiff_subset
  have hgR : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1 := fun p hp => hg p (hR hp)
  have hV0 : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hgR p hp).2.le)
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hlogD.le _)
  change V * (jr1965f (Real.log D / Real.log z) - E) ≤
      roughOrdinaryDensity false D R g ∧
    roughOrdinaryDensity true D R g ≤ V * (jr1965F (Real.log D / Real.log z) + E)
  by_cases huz : D ^ (ε ^ 2) ≤ z
  · have hbudget := coarse_rounded_power_budget hD2 hε hz1 huz
      ((le_max_left _ _).trans hlarge)
    have hlog : Real.exp 1 ≤ Real.log (⌈D⌉₊ : ℝ) :=
      ((le_max_right _ _).trans hlarge).trans hceil
    have h := hbound R (fun p hp => hP p (hR hp)) g hgm hgR D z K
      hD1 hz1 hzD' hcut hK (dimensionOneProductBound_subset hR hg hdim)
      hs2 hbudget hlog
    have heps : 1 ≤ (ε ^ 8)⁻¹ :=
      (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le (by linarith))
    have hE :
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ)) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogD.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left heps hC.le
    have hVE := mul_le_mul_of_nonneg_left hE hV0
    dsimp only at h
    change V * (jr1965f (Real.log D / Real.log z) -
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))) ≤
          roughOrdinaryDensity false D R g ∧
      roughOrdinaryDensity true D R g ≤ V * (jr1965F (Real.log D / Real.log z) +
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))) at h
    constructor <;> nlinarith [h.1, h.2]
  · have hRempty : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpP := hR hp
      have hpsmall : p ∈ geometricSmallPrimes P D ε :=
        mem_filter.mpr ⟨hpP, hP p hpP, (hcut p hp).trans (lt_of_not_ge huz)⟩
      exact (mem_sdiff.mp hp).2 hpsmall
    have hV : V = 1 := by simp only [V, hRempty, prod_empty]
    rw [hRempty, hV, roughOrdinaryDensity_empty false hD1,
      roughOrdinaryDensity_empty true hD1, one_mul, one_mul]
    constructor
    · linarith [jr1965f_le_one (show 1 ≤ Real.log D / Real.log z by linarith)]
    · linarith [one_le_jr1965F (show 1 ≤ Real.log D / Real.log z by linarith)]

end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalyticTarget

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset SmallRosser

open scoped Classical

namespace BoundaryAnalytic

theorem boundary_scalar {ε L K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L) (hK : 0 ≤ K) (ht : 1 ≤ ε ^ 2 * L) :
    2 * ((1 + K / (ε ^ 2 * L)) / ε ^ 2) ^ 3 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * L)) ≤
      10 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ))) := by
  let t := ε ^ 2 * L
  let x := t ^ (-(1 / 3 : ℝ))
  let H := Real.exp (6 * K + 2)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hi0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hi1 : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht
  have hix : t⁻¹ ≤ x := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hi2 : t⁻¹ ^ 2 ≤ x := by nlinarith
  have hi3 : t⁻¹ ^ 3 ≤ x := by
    have hh : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
    have hm := mul_le_mul_of_nonneg_right hh hi0
    nlinarith
  have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he3 : (1 + K) ^ 3 ≤ Real.exp (3 * K) := by
    calc
      _ ≤ Real.exp K ^ 3 := pow_le_pow_left₀ (by linarith) he 3
      _ = _ := by
        rw [show 3 * K = K + K + K by ring, Real.exp_add, Real.exp_add]
        ring
  have hf : (1 + K / t) ^ 3 ≤ 1 + Real.exp (3 * K) * x := by
    have h1 := mul_le_mul_of_nonneg_left hix (show 0 ≤ 3 * K by positivity)
    have h2 := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ 3 * K ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hi3 (pow_nonneg hK 3)
    have h4 := mul_le_mul_of_nonneg_right he3 hx0
    rw [div_eq_mul_inv]
    nlinarith
  have hf' : (1 + K / t) ^ 3 ≤ Real.exp (3 * K) := by
    apply le_trans _ he3
    apply pow_le_pow_left₀ (by positivity)
    have hm := mul_le_mul_of_nonneg_left hi1 hK
    rw [div_eq_mul_inv]
    linarith
  have htail : K / t * (1 + K / t) ^ 3 ≤ Real.exp (4 * K) * x := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hix hK) hf'
      (by positivity : 0 ≤ (1 + K / t) ^ 3) (mul_nonneg hK hx0)
    have hKexp : K ≤ Real.exp K := by linarith
    have hm := mul_le_mul_of_nonneg_right hKexp
      (mul_nonneg (Real.exp_pos (3 * K)).le hx0)
    have hid : Real.exp (4 * K) = Real.exp K * Real.exp (3 * K) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hid, div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hmul
    nlinarith
  have h3H : Real.exp (3 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have h4H : Real.exp (4 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  have hε6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε1
  have hεinv : ε ≤ (ε ^ 6)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (pow_pos hε 6)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hε6 hε.le]
  have hbudget : x / ε ^ 6 ≤ (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
    have he6 : ε ^ 6 ≤ ε ^ 2 := by
      have hh : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
        show ε ^ 6 = ε ^ 2 * ε ^ 4 by ring]
    have hx : x ≤ (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right he6 hL.le) (by norm_num)
    have hid : (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) =
        (ε ^ 2)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_natCast_mul hε.le]
      norm_num
    apply (div_le_iff₀ (pow_pos hε 6)).mpr
    rw [hid] at hx
    calc
      _ ≤ _ := hx
      _ = _ := by field_simp
  have hmain : 2 * ((1 + K / t) / ε ^ 2) ^ 3 *
      (3 * ε ^ 7 + 2 * K / t) ≤ 6 * ε + 10 * H * (x / ε ^ 6) := by
    have hfirst := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6 * ε by positivity)
    have hsecond := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hfirstH := mul_le_mul_of_nonneg_right h3H hx0
    have hsecondH := mul_le_mul_of_nonneg_right h4H hx0
    have hfirstH' := mul_le_mul_of_nonneg_left hfirstH (show 0 ≤ 6 * ε by positivity)
    have hsecondH' := mul_le_mul_of_nonneg_left hsecondH
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hpay := mul_le_mul_of_nonneg_right hεinv (mul_nonneg hH0 hx0)
    have hid : 2 * ((1 + K / t) / ε ^ 2) ^ 3 * (3 * ε ^ 7 + 2 * K / t) =
        6 * ε * (1 + K / t) ^ 3 +
          (4 / ε ^ 6) * (K / t * (1 + K / t) ^ 3) := by
      field_simp
      ring
    rw [hid]
    simp only [div_eq_mul_inv] at *
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 10 * H by positivity)
  dsimp [t, H] at hmain hp
  nlinarith

theorem roughPlusProduct_le_dimensionOne (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
  have hpar := CollisionAnalytic.rough_parameters hD hε hεsmall hlarge
  have hsub : P \ geometricSmallPrimes P D ε ⊆
      P.filter (fun p : ℕ => p.Prime ∧ D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
    intro p hp
    refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
      CollisionAnalytic.rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D]
  have hinv : (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)⁻¹) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
    have hdim' := hdim (D ^ (ε ^ 2)) D hpar.1 hpar.2.1
    rw [hpar.2.2.2] at hdim'
    have hprod : (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)⁻¹) ≤
        ∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧
          D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D), (1 - g p)⁻¹ := by
      apply prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hsub hp)).1).2.le)
      · intro p hp _
        apply (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
        linarith [(hg p (mem_filter.mp hp).1).1]
    have hid : Real.log D / (ε ^ 2 * Real.log D) *
        (1 + K / (ε ^ 2 * Real.log D)) =
          (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      field_simp [ne_of_gt hpar.2.2.1]
    rw [hid] at hdim'
    exact hprod.trans hdim'
  apply le_trans _ hinv
  apply prod_le_prod₀
  · intro p hp
    linarith [(hg p (mem_sdiff.mp hp).1).1]
  · intro p hp
    have hgp := hg p (mem_sdiff.mp hp).1
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
    nlinarith [sq_nonneg (g p)]

theorem roughPlusProduct_square_le_normalized (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ^ 2 ≤
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 3 := by
  have h1 := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
  have h2 := roughPlusProduct_le_dimensionOne P hP hD hε hεsmall hlarge hcut hg hdim
  have hm := mul_le_mul h1 h2
    (prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1]))
    (mul_nonneg
      (prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le))
      (sq_nonneg _))
  nlinarith

theorem roughBoundaryMass_le_target (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      10 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  have hmass := roughBoundaryMass_le_dimensionOne upper P hP hD hε hεsmall hlarge hK hg hdim
  have hnorm := roughPlusProduct_square_le_normalized P hP hD hε hεsmall hlarge
    hcut hg hdim
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hscalar := boundary_scalar hε (by linarith) hlog hK hlarge
  have hV : 0 ≤ ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 2 by norm_num))
    (show 0 ≤ 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) by positivity)
  have hs := mul_le_mul_of_nonneg_left hscalar hV
  dsimp only at hmass
  nlinarith

end BoundaryAnalytic

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

variable {ι : Type*}

noncomputable def sequenceDivisibility (I : Finset ι) (a : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, if d ∣ a i then 1 else 0

noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0

noncomputable def sequenceRemainder (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) (d : ℕ) : ℝ :=
  sequenceDivisibility I a d - X * g d

noncomputable def signedFamilyRemainder (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
    signedFamilyTerm upper P D ε t d * sequenceRemainder I a X g d

theorem sum_gcd_divisors_eq_filtered {M : ℕ} (hM : M ≠ 0) (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (n.gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, if d ∣ n then f d else 0 := by
  have hg : n.gcd M ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_right n M
    rw [hz, zero_dvd_iff] at hd
    exact hM hd
  have hs : (n.gcd M).divisors = M.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hs, Finset.sum_filter]

theorem sequence_divisor_sum (I : Finset ι) (a : ι → ℕ) {M : ℕ}
    (hM : M ≠ 0) (f : ℕ → ℝ) :
    (∑ i ∈ I, ∑ d ∈ ((a i).gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, f d * sequenceDivisibility I a d := by
  simp only [sum_gcd_divisors_eq_filtered hM, sequenceDivisibility, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem signedFamily_main_remainder_identity (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) :
    X * signedFamilyDensity upper P D ε label g +
        signedFamilyRemainder upper P D ε label I a X g =
      ∑ d ∈ (P.prod id).divisors,
        signedFamilyAggregate upper P D ε label d * sequenceDivisibility I a d := by
  have hr :
      signedFamilyRemainder upper P D ε label I a X g =
        ∑ d ∈ (P.prod id).divisors,
          signedFamilyAggregate upper P D ε label d * sequenceRemainder I a X g d := by
    rw [signedFamilyRemainder, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [signedFamilyAggregate_apply, Finset.sum_mul]
  rw [hr, signedFamilyDensity, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold sequenceRemainder
  ring

theorem signedFamily_sequence_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) :
    let label := geometricSieveLabel D ε
    X * signedFamilyDensity false P D ε label g +
        signedFamilyRemainder false P D ε label I a X g ≤ sequenceSifted I a P ∧
      sequenceSifted I a P ≤ X * signedFamilyDensity true P D ε label g +
        signedFamilyRemainder true P D ε label I a X g := by
  dsimp only
  rw [signedFamily_main_remainder_identity, signedFamily_main_remainder_identity]
  have hM : P.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [← sequence_divisor_sum I a hM, ← sequence_divisor_sum I a hM]
  exact ⟨Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).1),
    Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).2)⟩

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFRoughDensityTarget

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset SmallRosser

open scoped Classical

theorem roughCollisionPairContribution_le_target (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g ≤
      10 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  let A := (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2
  let d := ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)
  let V := ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hV : 0 ≤ V :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
  have hpair := CollisionAnalytic.roughCollisionPairMass_le_dimensionOne
    P hP hD hε hεsmall hlarge hK hcut hg hdim
  have hE := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
  have hprod0 : 0 ≤ ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p) :=
    prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1])
  have hp := mul_le_mul hpair hE hprod0 (mul_nonneg hd hA)
  have heps : ε ^ 9 ≤ ε ^ 7 :=
    pow_le_pow_of_le_one hε.le (by linarith) (by omega)
  have hdle : d ≤ 2 * (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
    dsimp [d]
    have hk0 : 0 ≤ 2 * K / (ε ^ 2 * Real.log D) := by positivity
    nlinarith [pow_nonneg hε.le 7]
  have hm := mul_le_mul_of_nonneg_left hdle (mul_nonneg hV (pow_nonneg hA 3))
  have hs := mul_le_mul_of_nonneg_left
    (BoundaryAnalytic.boundary_scalar hε (by linarith) hlog hK hlarge) hV
  dsimp only at hpair
  change _ ≤ 10 * V * _
  change _ ≤ V * _ at hs
  change _ ≤ V * A ^ 2 at hE
  change _ ≤ (d * A) * (V * A ^ 2) at hp
  change V * A ^ 3 * d ≤ _ at hm
  dsimp [A] at hm
  dsimp [A, d, V] at hp ⊢
  dsimp [V] at hs hm
  nlinarith

theorem roughSignedDensity_abs_sub_le_target (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    |roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g| ≤
      20 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  have hp := roughCollisionPairContribution_le_target P hP hD hε hεsmall
    hlarge hK hcut hg hdim
  have hb := BoundaryAnalytic.roughBoundaryMass_le_target upper P hP hD hε hεsmall
    hlarge hK hcut hg hdim
  obtain ⟨h0, h1⟩ := roughSignedDensity_canonical_pair_bound upper P hP (D := D)
    (by linarith) hε g (fun p hp => (hg p (mem_sdiff.mp hp).1).1)
  dsimp only at hp hb h0 h1 ⊢
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    one_mul, neg_one_mul] at *
  · rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [abs_of_nonneg h0]
    nlinarith

end MathlibNt.SieveTheory.LiLiuPrereqWF

end
