import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnModelLimit
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnFloorEstimates

-- Adapted from Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.
-- Apache-2.0. Local module and namespace names keep the Dickman proof separate
-- from the declarations used in the short-interval variance estimate.

open Finset Filter OAI.SlimDickman
open OAI.SlimErdos970.NumberTheoryLean
open scoped Topology Classical

private noncomputable def excluded (c : ℝ) (N : ℕ) := largePrimeSet N ((N:ℝ)^c)

private theorem average_counts (c : ℝ) (N : ℕ) :
    primeGeneratingAverage (excluded c N) (fun _ => 0) N =
      ((((Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n →
        (p:ℝ) ≤ (N:ℝ)^c)).card : ℝ)/(N:ℝ)) := by
  classical
  have hi : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hi, primeGeneratingAverage]
  congr 1
  calc
    _ = ∑ n ∈ Ioc 0 N, (if ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ (N:ℝ)^c
        then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro n hn
      by_cases h : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ (N:ℝ)^c
      · rw [ite_eq_left h]
        apply prod_eq_one
        intro q hq
        obtain ⟨hmem, hlarge⟩ := mem_filter.mp hq
        have hpr := (Nat.mem_primesLE.mp hmem).2
        exact ite_eq_right (fun hd => hlarge.not_ge (h q hpr hd))
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨q,hq,hd,hl⟩ := h
        have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2
        have hmem : q ∈ excluded c N := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨by simpa only [Nat.floor_natCast] using hle,hq⟩,hl⟩
        exact prod_eq_zero hmem (ite_eq_left hd)
    _ = _ := by simp

private theorem subset_at_cutoff {u : ℝ} (hu : 1 ≤ u) (N : ℕ) (hN : 1 ≤ N) :
    excluded (1/u) N ⊆ allLargeBinPrimes ⌈u⌉₊ N := by
  rw [allLargeBinPrimes_eq_largePrimeSet _ (Nat.cast_nonneg N)]
  intro q hq
  obtain ⟨hpr,hl⟩ := mem_filter.mp hq
  apply mem_filter.mpr
  refine ⟨hpr, lt_of_le_of_lt ?_ hl⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  exact one_div_le_one_div_of_le (by linarith) (Nat.le_ceil u)

private theorem bounded_mono {P Q : Finset ℕ} (h : P ⊆ Q) (N : ℕ) :
    boundedPrimeSubsets P N ⊆ boundedPrimeSubsets Q N := by
  intro D hD
  obtain ⟨hs, hp⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans h), hp⟩

private theorem smooth_density {u : ℝ} (hu : 1 < u) :
    Tendsto (fun N : ℕ => primeGeneratingAverage (excluded (1/u) N) (fun _ => 0) N)
      atTop (𝓝 (Dickman.rho u)) := by
  classical
  let c := 1/u
  let J := ⌈u⌉₊
  have hc : 0 < c := one_div_pos.mpr (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith : 0 < u)).mpr hu
  have hJ : 0 < J := Nat.ceil_pos.mpr (by linarith)
  have invc : 1 / c = u := by simp [c]
  have hsub (N : ℕ) (hn : 1 ≤ N) :=
    bounded_mono (subset_at_cutoff hu.le N hn) N
  have hsize : ∀ᶠ N : ℕ in atTop, ∀ D ∈ boundedPrimeSubsets (excluded c N) N, D.card ≤ J := by
    have hab := tendsto_natCast_atTop_atTop.eventually (bounded_largePrimeSubsets_eventually J hJ 1)
    filter_upwards [hab,eventually_ge_atTop (1:ℕ)] with N hb hn
    simp only [one_mul,Nat.floor_natCast] at hb
    exact fun D hd => hb D (hsub N hn hd)
  have degree (h : ℕ) : Tendsto
      (fun N : ℕ => primeGeneratingDegree (excluded c N) (fun _ => 0) N h)
      atTop (𝓝 ((-1:ℝ)^h * logarithmicSimplex h c)) := by
    cases h with
    | zero =>
      simp only [pow_zero,logarithmicSimplex_zero,one_mul]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
      exact (primeGeneratingDegree_zero _ _ hn).symm
    | succ n =>
      simpa only [Function.comp_def,excluded,Nat.floor_natCast] using
        (primeAvoidanceDegree_tendsto hc hc1 n).comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N : ℕ => primeGeneratingModel (excluded c N) (fun _ => 0) N)
      atTop (𝓝 (Dickman.rho u)) := by
    have hd := tendsto_finsetSum (range (J+1)) (fun h _ => degree h)
    change Tendsto _ _ (𝓝 (logarithmicAvoidance J c)) at hd
    have hJu : 1/c ≤ (J:ℝ)+1 := by
      rw [invc]; have hh : u ≤ (J:ℝ) := Nat.le_ceil u; linarith
    rw [logarithmicAvoidance_eq_dickman J hc hJu, invc] at hd
    apply hd.congr'
    filter_upwards [hsize] with N hn
    exact (primeGeneratingModel_sum_degree _ _ _ _ hn).symm
  have hfloor : Tendsto (fun N : ℕ =>
      ((boundedPrimeSubsets (allLargeBinPrimes J N) N).card : ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,Nat.floor_natCast] using
      (boundedPrimeSubsets_density_tendsto_zero hJ (A := 1) zero_lt_one).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun N : ℕ => primeGeneratingAverage (excluded c N) (fun _ => 0) N -
      primeGeneratingModel (excluded c N) (fun _ => 0) N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hfloor
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    rw [Real.norm_eq_abs]
    have hbound := primeGeneratingModel_error (excluded c N)
      (fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2) (fun _ => 0) hn
      (by norm_num : (0:ℝ) ≤ 1) (fun D _ => by simp [abs_pow])
    rw [one_mul] at hbound
    apply hbound.trans
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hsub N hn))) (Nat.cast_nonneg N)
  simpa only [c,sub_add_cancel,zero_add] using he.add hm

theorem Slim.de_bruijn : (letI := Classical.propDecidable;
∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → ρ t > 0) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ t = 1) ∧
  (∀ t : ℝ, t > 1 → HasDerivAt ρ (-ρ (t - 1) / t) t) ∧
  ∀ u : ℝ, u ≥ 1 → ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 2 ∧ ∀ N : ℕ, N ≥ N₀ →
    |((((Finset.Icc 1 N).filter (fun n : ℕ =>
        ∀ p : ℕ, Nat.Prime p → p ∣ n → (p : ℝ) ≤ (N : ℝ) ^ (1 / u))).card : ℝ) / (N : ℝ))
      - ρ u| ≤ ε) := by
  refine ⟨Dickman.rho, fun t _ => Dickman.rho_pos t, fun t _ ht => Dickman.rho_initial ht,
    fun _ ht => Dickman.rho_hasDerivAt ht, ?_⟩
  intro u hu ε hε
  rcases eq_or_lt_of_le hu with he | hlt
  · subst u
    refine ⟨2, le_rfl, ?_⟩
    intro N hn
    have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hf : ((Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n →
        (p:ℝ) ≤ (N:ℝ) ^ (1 / (1:ℝ)))) = Icc 1 N := by
      apply filter_eq_self.mpr
      intro n hn p _ hd
      simp only [div_one,Real.rpow_one]
      exact_mod_cast (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2
    rw [hf,Dickman.rho_initial le_rfl]
    simpa [Nat.card_Icc,hN] using hε.le
  · have he := (Metric.tendsto_nhds.mp (smooth_density hlt)) ε hε
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp he
    refine ⟨max 2 N₀, le_max_left _ _, ?_⟩
    intro N hn
    have hh := (hN₀ N ((le_max_right _ _).trans hn)).le
    rwa [Real.dist_eq,average_counts] at hh
