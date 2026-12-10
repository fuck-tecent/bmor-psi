import Conjectures.QuadraticPrimes.DyadicPrimeDivisor
import Conjectures.QuadraticPrimes.LpfNext.EarlySaving
import Conjectures.QuadraticPrimes.LpfNext.DyadicExponent
import Conjectures.QuadraticPrimes.LpfNext.TailMass

/-! Combines the recovered composite mass, the verified middle estimate, and the wider upper band.
The smoothing and logarithmic factorization arguments follow DyadicPrimeDivisor. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity LpfBaselineMatrices
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology ContDiff
open private log_factorization_split from Conjectures.QuadraticPrimes.DyadicPrimeDivisor

noncomputable section

private theorem smooth_mass_upper :
    ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1) →
      (∀ t ∉ Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
      ∀ᶠ x : ℕ in atTop,
        primeMass x (fun n => (w ((n : ℝ) / x)).re)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) ≤
          (1 - 1 / 40000 : ℝ) *
            ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  intro w hw hSupp hInt
  have hSupport : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2 := by
    intro t ht
    exact Ioo_subset_Ioc_self (by
      by_contra h
      exact ht (hSupp t h))
  let r : ℝ := 5 / 4
  let ν : ℝ := 1 / 10 ^ 20
  let η : ℝ := 1 / 1000000
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hν₀ : ν ≤ 1 / 100 := by norm_num [ν]
  have hd : 0 < ν / 16 := by positivity
  have hη : 0 < η := by norm_num [η]
  obtain ⟨hTypeI, hTypeII⟩ := mps_uniform_analytic_power hr hr₂ hν hν₀ w
    (fun t => (hw t).1) (hSupport.trans Ioc_subset_Icc_self)
  have hTypeI' : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x)
        ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - ν / 16) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTypeI] with x hx hT
    intro α hα
    apply hT (x ^ α)
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hα.1
    · exact Real.rpow_le_rpow_of_exponent_le hx (hα.2.trans (by norm_num))
  have hEarly := early_prime_band_with_composites w hw hSupport hr hr₂ hν
    (by norm_num [ν] : ν ≤ 1 / (5 * 10 ^ 12)) hd hη hInt hTypeI' hTypeII
  have hTail := tail_prime_mass w (fun t => ⟨(hw t).1, (hw t).2.1⟩) hSupport hInt
    (r := 5 / 4) (ν := 1 / 10 ^ 20) (η := 1 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hEarly, DyadicRefinement.refined_middle_band_upper w hw hSupp hInt,
    hTail, eventually_gt_atTop (1 : ℕ)] with x hA hB hC hx
  let W (n : ℕ) := (w ((n : ℝ) / x)).re
  let M := (∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)
  let a := (x : ℝ) ^ (7 / 6 : ℝ)
  let b := (x : ℝ) ^ (5 / 4 : ℝ)
  let c := (x : ℝ) ^ (1324001 / 1000000 : ℝ)
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx.le
  have ha : a ≤ b := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hb : b ≤ c := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hInt.le (Nat.cast_nonneg _))
    (Real.log_nonneg hx₁)
  have hSplit₁ := primeMass_partition_boundary x W
    (fun p => (p : ℝ) ≤ c) (fun p => (p : ℝ) ≤ b)
  have hSplit₂ := primeMass_partition_boundary x W
    (fun p => (p : ℝ) ≤ b) (fun p => (p : ℝ) ≤ a)
  have hLeft {p : ℕ} : ((p : ℝ) ≤ c ∧ (p : ℝ) ≤ b) ↔ (p : ℝ) ≤ b :=
    ⟨fun h => h.2, fun h => ⟨h.trans hb, h⟩⟩
  have hMid {p : ℕ} : ((p : ℝ) ≤ b ∧ (p : ℝ) ≤ a) ↔ (p : ℝ) ≤ a :=
    ⟨fun h => h.2, fun h => ⟨h.trans ha, h⟩⟩
  have h12 (z : ℝ) : (fun p : ℕ => (p : ℝ) ≤ z ∧ ¬(p : ℝ) ≤ a) =
      (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
    funext p
    exact propext (by rw [not_le]; exact and_comm)
  have h13 : (fun p : ℕ => (p : ℝ) ≤ c ∧ ¬(p : ℝ) ≤ b) =
      (fun p : ℕ => b < (p : ℝ) ∧ (p : ℝ) ≤ c) := by
    funext p
    exact propext (by rw [not_le]; exact and_comm)
  simp only [hLeft, h13] at hSplit₁
  simp only [hMid, h12] at hSplit₂
  change primeMass x W (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 40000 : ℝ) * M
  rw [hSplit₁, hSplit₂]
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  have hCoeff :
      (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 - 1 / 200 + 46 * ν + η : ℝ) +
      (29 / 72 - 5979 / 100000 - 4 / 125 + 1 / 300000) +
      (2 * ((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * (1 / 10 ^ 20) + 1 / 1000000)
      ≤ 1 - 1 / 40000 := by norm_num [ν, η]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right hCoeff hM

private theorem fixed_mass_of_smooth
    (hupper : ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Set.Icc 0 1) →
      (∀ t ∉ Set.Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
      ∀ᶠ x : ℕ in atTop,
        primeMass x (fun n => (w ((n : ℝ) / x)).re)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) ≤
          ((1 : ℝ) - 1 / 40000) * ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ))) :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ)^(1324001 / 1000000 : ℝ)) ≤
        (1-1/50000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
  let δ : ℝ := 1/100000000
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1/4 := by norm_num [δ]
  have hCD : ContDiff ℝ ∞ (smoothWindow δ) := by unfold smoothWindow; fun_prop
  let w := (smooth_window_hasCompactSupport hδ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hCD)
  have hwReal (t : ℝ) : (w t).re = smoothWindow δ t := by
    change (Complex.ofReal (smoothWindow δ t)).re = _
    simp
  have hI : (∫ t : ℝ, (w t).re) = ∫ t : ℝ, smoothWindow δ t :=
    integral_congr_ae (Eventually.of_forall hwReal)
  obtain ⟨hLow, hUp⟩ := smooth_window_integral_bounds hδ hδ'
  have hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1 := by
    intro t
    refine ⟨rfl, ?_⟩
    rw [hwReal]
    exact smooth_window_mem_unit δ t
  have hSupp : ∀ t ∉ Ioo (1 : ℝ) 2, w t = 0 := by
    intro t ht
    change Complex.ofReal (smoothWindow δ t) = 0
    rw [smooth_window_eq_zero hδ ht, Complex.ofReal_zero]
  have hInt : 0 < ∫ t : ℝ, (w t).re := by rw [hI]; norm_num [δ] at hLow; linarith
  filter_upwards [hupper w hw hSupp hInt,
    eventually_ge_atTop (4000000 : ℕ)] with x hu hx
  have hx3 : 3 ≤ x := by omega
  have hx0 : 0 < x := by omega
  have hxR : (4000000 : ℝ) ≤ x := by exact_mod_cast hx
  have hxL : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hmiss := smooth_window_sample_loss hδ (by norm_num [δ]) hx0
  have hcount := MiddlePrimeSavingAux.primeMass_cut_weight_loss hx3 (fun n => (w ((n : ℝ)/x)).re)
    (fun p => (p : ℝ) ≤ (x : ℝ)^(1324001 / 1000000 : ℝ))
    (fun n _ => (hw _).2.2)
  simp_rw [← hwReal] at hmiss
  have hcost : (2*δ*(x : ℝ)+2)*(4*Real.log (x : ℝ)) ≤
      (1/200000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
    have hc : (2*δ*(x : ℝ)+2)*4 ≤ (1/200000 : ℝ)*(x : ℝ) := by
      dsimp only [δ]
      nlinarith only [hxR]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hxL
  have hcost' := (mul_le_mul_of_nonneg_right hmiss (by positivity : 0 ≤ 4*Real.log (x : ℝ))).trans hcost
  have hm : (∫ t : ℝ, (w t).re)*(x : ℝ)*Real.log (x : ℝ) ≤
      (x : ℝ)*Real.log (x : ℝ) := by
    rw [hI]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hUp (by positivity : (0 : ℝ) ≤ x)) hxL
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0 : ℝ) ≤ 1-1/40000))
  linarith only [hu', hcount, hcost']

private theorem fixed_cutoff_of_pow_le {x p : ℕ}
    (h : p ^ 1000000 ≤ x ^ 1324001) :
    (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ) := by
  have hreal : (p : ℝ) ^ 1000000 ≤ (x : ℝ) ^ 1324001 := by
    exact_mod_cast h
  have hpow : ((x : ℝ) ^ (1324001 / 1000000 : ℝ)) ^ (1000000 : ℕ) =
      (x : ℝ) ^ (1324001 : ℕ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
    norm_num [Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ (by norm_num : (1000000 : ℕ) ≠ 0)
    (Real.rpow_nonneg (Nat.cast_nonneg x) _) (hreal.trans_eq hpow.symm)

private theorem dyadic_of_fixed_mass
    (hfixed : ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) ≤
        (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ)) :
    ∀ X : ℕ, ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧
        x ^ 1324001 < p ^ 1000000 := by
  classical
  intro X
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hfixed
  obtain ⟨S, hS⟩ := SmallPrimeMass (1 / 400000 : ℝ) (by norm_num)
  let x : ℕ := max (max F S) (max 1600000 (X + 1))
  have hFx : F ≤ x := (le_max_left F S).trans (le_max_left _ _)
  have hSx : S ≤ x := (le_max_right F S).trans (le_max_left _ _)
  have hxlarge : 1600000 ≤ x :=
    (le_max_left 1600000 (X + 1)).trans (le_max_right _ _)
  have hXx : X < x := by
    have h : X + 1 ≤ x :=
      (le_max_right 1600000 (X + 1)).trans (le_max_right _ _)
    omega
  have hx3 : 3 ≤ x := by omega
  have hx1 : 1 ≤ x := by omega
  have hsharp := hF x hFx
  have hsmall := hS x hSx
  suffices ∃ n p : ℕ, x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧
      p ∣ n ^ 2 + 1 ∧ x ^ 1324001 < p ^ 1000000 by
    obtain ⟨n, p, hxn, hnx, hp, hdvd, hpow⟩ := this
    exact ⟨x, n, p, hXx, hxn, hnx, hp, hdvd, hpow⟩
  by_contra hnone
  have hpow (n p : ℕ) (hn : n ∈ Finset.Ioc x (2 * x))
      (hp : p ∈ (n ^ 2 + 1).primeFactors) : p ^ 1000000 ≤ x ^ 1324001 := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hnone ⟨n, p, (Finset.mem_Ioc.mp hn).1.le,
      (Finset.mem_Ioc.mp hn).2, hpp, hdvd, hgt⟩
  let weighted (n p : ℕ) : ℝ :=
    ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)
  let small (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => p ≤ x)).sum (weighted n)
  let large (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => x < p)).sum (weighted n)
  change (∑ n ∈ Finset.Ioc x (2 * x), small n) ≤
    (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) at hsmall
  have hcut_sets (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
      (n ^ 2 + 1).primeFactors.filter (fun p => x < p) =
        (n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 1000000 ≤ x ^ 1324001) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpx⟩
      exact ⟨hp, hpx, hpow n p hn hp⟩
    · rintro ⟨hp, hpx, _⟩
      exact ⟨hp, hpx⟩
  have hweighted := MiddlePrimeSavingAux.weighted_cut_le_fixed_add_repeat hx1
    (fun (_ : ℕ) (p : ℕ) => p ^ 1000000 ≤ x ^ 1324001)
    (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ))
    (fun _ _ _ hp => fixed_cutoff_of_pow_le hp)
  have hlarge : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      LpfBaselineAux.primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) +
        Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc x (2 * x), large n) =
          ∑ n ∈ Finset.Ioc x (2 * x),
            ((n ^ 2 + 1).primeFactors.filter
              (fun p => x < p ∧ p ^ 1000000 ≤ x ^ 1324001)).sum (weighted n) := by
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [large]
        rw [hcut_sets n hn]
      _ ≤ _ := hweighted
  have htotal_split :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) =
        (∑ n ∈ Finset.Ioc x (2 * x), small n) +
          ∑ n ∈ Finset.Ioc x (2 * x), large n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact log_factorization_split x n
  have hrepeat := MiddlePrimeSavingAux.repeat_log_bound hx3
  have hxreal : (1600000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlarge
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hcost : 4 * Real.log (x : ℝ) ≤
      (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) := by
    have hc : (4 : ℝ) ≤ (1 / 400000 : ℝ) * (x : ℝ) := by
      nlinarith only [hxreal]
    exact mul_le_mul_of_nonneg_right hc hlog
  have hmass : 0 ≤ (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg x) hlog
  have hlarge_final : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) := by
    calc
      _ ≤ LpfBaselineAux.primeMass x (fun _ => 1)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) +
            Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := hlarge
      _ ≤ (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsharp (hrepeat.trans hcost)
      _ = _ := by ring
  have htotal_upper :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) ≤
        2 * (x : ℝ) * Real.log (x : ℝ) := by
    rw [htotal_split]
    calc
      _ ≤ (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsmall hlarge_final
      _ ≤ _ := by
        have hcoeff : (1 + 1 / 400000 : ℝ) +
            ((1 - 1 / 50000 : ℝ) + 1 / 400000) ≤ 2 := by norm_num
        simpa only [add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hcoeff hmass
  exact (not_lt_of_ge htotal_upper) (TotalMassLower x (by omega : 2 ≤ x))


/-- The excess in the dyadic exponent absorbs the difference between the scales x and n. -/
theorem unbounded_witnesses :
    ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 331 < p ^ 250 :=
  transfer_dyadic_exponent (A := 1324001) (D := 1000000) (by decide)
    (dyadic_of_fixed_mass (fixed_mass_of_smooth smooth_mass_upper))

end

end Conjectures.QuadraticPrimes.LpfNext
