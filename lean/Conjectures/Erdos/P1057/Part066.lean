import Conjectures.Erdos.P1057.Part065

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_exponential_conductor_range_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (B : ℝ) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ N R : ℕ, (N : ℝ) ≤ Real.exp L → (R : ℝ) ≤ Real.exp ((c/512)*L) →
        candidateSmallPrimitiveTypeIMass c L q r jStar N R ≤
          candidateCoefficientWindowMass c L q r jStar * L^(-B) := by
  obtain ⟨J, hnorm⟩ := exists_candidate_character_relative_exponential_bound
    hZ hc hr hq0 hq1 hcenter
  have hdecay := eventually_linear_exponential_profile_le_rpow
    (by positivity : 0 < c/1536) (by positivity : 0 < c/1536)
    0 (4*primeEulerProductUpperConstant) B
  simp only [zero_mul, zero_add] at hdecay
  refine ⟨J, ?_⟩
  filter_upwards [hnorm, hdecay, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.log 2)] with L hnormL hdecayL hL1 hlog2
  intro jStar hj N R hN hR
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let XA := candidateCoefficientWindowMass c L q r jStar
  have hXA : 0 ≤ XA := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hweight : 0 ≤ XA * Real.exp (-(c/384)*L) := by positivity
  have hD : 1 ≤ Real.exp L := by
    exact (Real.one_le_exp_iff).mpr hL.le
  have hbound := candidate_small_primitive_mass_le c L q r jStar N R
    (fun _ => XA * Real.exp (-(c/384)*L)) (fun _ _ => hweight) hD hN (by
      intro d hd f hf ψ _ hψ
      have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdN : d ≤ N := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hffilt := mem_filter.mp hf
      have hfpos : 0 < f := lt_trans Nat.zero_lt_one hffilt.2.1
      have hfdvd : f ∣ d := Nat.dvd_of_mem_divisors hffilt.1
      have hfle : f ≤ d := Nat.le_of_dvd hdpos hfdvd
      have hfL : (f : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr (hfle.trans hdN)).trans hN
      have hdf : d/f ≠ 0 := (Nat.div_pos hfle hfpos).ne'
      have hdfL : ((d/f : ℕ) : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr ((Nat.div_le_self d f).trans hdN)).trans hN
      exact hnormL jStar hj f hfpos hfL ψ hψ (d/f) hdf hdfL)
  have hlog : Real.log (2*Real.exp L) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    linarith
  have hlog0 : 0 ≤ Real.log (2*Real.exp L) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    positivity
  have hcardN : (Icc 2 R).card ≤ R := by rw [Nat.card_Icc]; omega
  have hcard : ((Icc 2 R).card : ℝ) ≤ Real.exp ((c/512)*L) := (Nat.cast_le.mpr hcardN).trans hR
  have hsum : (∑ _f ∈ Icc 2 R, XA * Real.exp (-(c/384)*L)) ≤
      Real.exp ((c/512)*L) * (XA * Real.exp (-(c/384)*L)) := by
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hweight
  calc
    _ ≤ ((2*primeEulerProductUpperConstant) * Real.log (2*Real.exp L)) *
        ∑ _f ∈ Icc 2 R, XA * Real.exp (-(c/384)*L) := hbound
    _ ≤ ((2*primeEulerProductUpperConstant) * (2*L)) *
        (Real.exp ((c/512)*L) * (XA * Real.exp (-(c/384)*L))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (by positivity [primeEulerProductUpperConstant_pos])
      · exact hsum
      · exact sum_nonneg (fun _ _ => hweight)
      · positivity [primeEulerProductUpperConstant_pos]
    _ = XA * ((4*primeEulerProductUpperConstant) * L * Real.exp (-(c/1536)*L)) := by
      have hexp : Real.exp ((c/512)*L) * Real.exp (-(c/384)*L) =
          Real.exp (-(c/1536)*L) := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = XA * ((4*primeEulerProductUpperConstant) * L *
            (Real.exp ((c/512)*L) * Real.exp (-(c/384)*L))) := by ring
        _ = _ := by rw [hexp]
    _ ≤ XA * L^(-B) := mul_le_mul_of_nonneg_left hdecayL hXA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_relative_typeI_remainder_bound_of_large
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q θ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hθ : θ ≤ 1)
    (hlarge : ∀ B : ℝ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar →
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        candidateLargePrimitiveTypeIMass c L q r jStar N ⌊Real.exp ((c/512)*L)⌋₊ ≤
          Real.exp L * L^(-B)) (D : ℝ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        (∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d|) ≤
          candidateCoefficientWindowMass c L q r jStar *
            (L^(-D) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  obtain ⟨C, _, Jmass, hmass⟩ :=
    exists_candidate_coefficient_mass_polynomial_lower hc hr hq0 hq1 hcenter
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_candidate_exponential_conductor_range_power_bound hZ hc hr hq0 hq1 hcenter (D + 1)
  refine ⟨max Jmass Jsmall, ?_⟩
  intro jStar hj
  have hjmass : Jmass < jStar := lt_of_le_of_lt (le_max_left _ _) hj
  have hjsmall : Jsmall < jStar := lt_of_le_of_lt (le_max_right _ _) hj
  have hjpos : 0 < jStar := lt_of_le_of_lt (Nat.zero_le _) hj
  filter_upwards [hmass jStar hjmass, hsmall, hlarge (C + D + 1),
    eventually_candidate_typeI_remainder_le_primitive hc,
    eventually_ge_atTop (2 : ℝ)] with L hm hs hl hrem hL
  intro N hN
  have hL0 : 0 ≤ L := by linarith
  have hN' : (N : ℝ) ≤ Real.exp L := hN.trans
    (Real.exp_le_exp.mpr (by nlinarith only [hθ, hL0]))
  have hR : (⌊Real.exp ((c/512)*L)⌋₊ : ℝ) ≤ Real.exp ((c/512)*L) :=
    Nat.floor_le (Real.exp_pos _).le
  have hprim := candidate_primitive_typeI_relative_bound_of_split c L q C D
    r jStar N ⌊Real.exp ((c/512)*L)⌋₊ hL hm
    (hs jStar hjsmall N _ hN' hR) (hl jStar hjpos N hN)
  calc
    _ ≤ candidatePrimitiveTypeIMass c L q r jStar N +
        candidateCoefficientWindowMass c L q r jStar *
          ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := hrem q hq0 r jStar N hN'
    _ ≤ candidateCoefficientWindowMass c L q r jStar * L^(-D) +
        candidateCoefficientWindowMass c L q r jStar *
          ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := add_le_add hprim le_rfl
    _ = _ := (mul_add _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_relative_typeI_remainder_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q θ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hθ : θ < 1/2) (D : ℝ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        (∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d|) ≤
          candidateCoefficientWindowMass c L q r jStar *
            (L^(-D) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  apply exists_candidate_relative_typeI_remainder_bound_of_large hZ hc hr hq0 hq1 hcenter
    (by linarith : θ ≤ 1) ?_ D
  intro B
  exact eventually_candidate_large_primitive_power_saving hc hr hcenter hq0 hq1 hθ B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_shifted_rough_mass_estimate (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q b : ℝ) (r h : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ) * (r : ℝ) * c = 1 →
      0 < b → 1 ≤ h → Even h → b * (4 * (h : ℝ) + 2) < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        |candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
            candidateCoefficientWindowMass c L q r jStar *
              shiftedPrimeAvoidanceProduct (Real.exp (b * L))| ≤
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (b * L)) *
            (K * Real.exp (-(h : ℝ)) + L^(-16 : ℝ)) := by
  obtain ⟨K, hK, hsieve⟩ := exists_shifted_totient_rough_sieve
  refine ⟨K, hK, ?_⟩
  intro c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  let theta : ℝ := (b * (4 * (h : ℝ) + 2) + 1/2) / 2
  have htheta : theta < 1/2 := by dsimp [theta]; linarith only [hlevel]
  obtain ⟨J, hdist⟩ := exists_candidate_relative_typeI_remainder_power_bound
    hZ hc hr hq0 hq1 hcenter htheta (18 : ℝ)
  refine ⟨J, ?_⟩
  intro jStar hj
  filter_upwards [hdist jStar hj, eventually_candidate_midpoint_sieve_scale hb h hlevel,
    eventually_shifted_avoidance_absorbs_power hb (1 + 16 * primeEulerProductUpperConstant)
      (by positivity [primeEulerProductUpperConstant_pos])]
    with L hd hscale habs
  let N : ℕ := ⌊Real.exp (theta * L)⌋₊
  have hN : (N : ℝ) ≤ Real.exp (theta * L) := Nat.floor_le (Real.exp_pos _).le
  have hXA : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hsub : blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
      ((Real.exp (b * L))^(4 * (h : ℝ) + 2)) ⊆ oddSquarefreeModuli N := by
    apply odd_sieve_moduli_subset
    · intro p hp
      exact small_prime_pool_prime (mem_of_mem_erase hp)
    · intro p hp
      exact (mem_erase.mp hp).1
    · exact hscale.2.1
  have herror : (∑ d ∈ blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
        ((Real.exp (b * L))^(4 * (h : ℝ) + 2)),
        |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) d|) ≤
      candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ) := by
    calc
      _ ≤ ∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ candidateCoefficientWindowMass c L q r jStar *
          (L^(-18 : ℝ) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := hd N hN
      _ = candidateCoefficientWindowMass c L q r jStar *
          ((1 + 16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by ring
      _ ≤ candidateCoefficientWindowMass c L q r jStar *
          (shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ)) :=
        mul_le_mul_of_nonneg_left habs hXA
      _ = _ := by ring
  have hs := hsieve (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L q r jStar) hscale.1 hh heven
    (fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u)
  change |candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
      candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L))| ≤
    candidateCoefficientWindowMass c L q r jStar *
      shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) + _ at hs
  calc
    _ ≤ candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) +
        ∑ d ∈ blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
          ((Real.exp (b * L))^(4 * (h : ℝ) + 2)),
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d| := hs
    _ ≤ candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) +
        candidateCoefficientWindowMass c L q r jStar *
          shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ) :=
      (add_le_add) le_rfl herror
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_shifted_rough_mass_density_lower (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q b : ℝ) (r h : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ)*(r : ℝ)*c = 1 →
      0 < b → 1 ≤ h → Even h → b*(4*(h : ℝ)+2) < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        ((shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
            (1-K*Real.exp (-(h : ℝ)))-ε) *
          candidateCoefficientWindowMass c L q r jStar / L ≤
        candidateShiftedRoughMass c L q r jStar (Real.exp (b*L)) := by
  obtain ⟨K, hK, hmass⟩ := exists_candidate_shifted_rough_mass_estimate hZ
  refine ⟨K, hK, ?_⟩
  intro c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  obtain ⟨J, hJ⟩ := hmass c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  refine ⟨J, ?_⟩
  intro jStar hj ε hε
  have hpow : Tendsto (fun L : ℝ => L^(-16 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 16)
  have hlim := (exponential_shifted_prime_avoidance_product_tendsto hb).mul
    (hpow.const_sub (1-K*Real.exp (-(h : ℝ))))
  simp only [sub_zero] at hlim
  have hev := hlim.eventually_const_lt (show
    (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
        (1-K*Real.exp (-(h : ℝ)))-ε <
      (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
        (1-K*Real.exp (-(h : ℝ))) by linarith)
  filter_upwards [hJ jStar hj, hev, eventually_gt_atTop (0 : ℝ)] with L hm hd hL
  have hXA : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hlower : candidateCoefficientWindowMass c L q r jStar *
      shiftedPrimeAvoidanceProduct (Real.exp (b*L)) *
        (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ)) ≤
      candidateShiftedRoughMass c L q r jStar (Real.exp (b*L)) := by
    have h := (neg_le_neg hm).trans (neg_abs_le _)
    nlinarith
  calc
    _ ≤ ((L*shiftedPrimeAvoidanceProduct (Real.exp (b*L)))*
          (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ))) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd.le hXA) hL.le
    _ = candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b*L)) *
        (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ)) := by field_simp
    _ ≤ _ := hlower
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prime_band_sqrt_rough_mass_estimate (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q a v : ℝ) (r : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ)*(r : ℝ)*c = 1 →
      0 < a → a ≤ v → v < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        |candidatePrimeBandRoughMass c L q r jStar
            (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) -
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L)) *
              (∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)),
                1 / ((p : ℝ)-1))| ≤
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L)) *
              (∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)),
                1 / ((p : ℝ)-1)) * K * Real.exp (-(roughCellSieveOrder L : ℝ)) +
          candidateCoefficientWindowMass c L q r jStar *
            ((1+16*primeEulerProductUpperConstant)*L^(-18 : ℝ)) := by
  classical
  obtain ⟨K, hK, hsieve⟩ := exists_summed_aimeBeyond_odd_prime_shifted_sieve
  refine ⟨K, hK, ?_⟩
  intro c q a v r hc hr hq0 hq1 hcenter ha hav hvhalf
  let theta : ℝ := (v+1/2)/2
  have htheta : theta < 1/2 := by dsimp [theta]; linarith only [hvhalf]
  have hv : 0 < v := ha.trans_le hav
  have hgap : 0 < theta-v := by dsimp [theta]; linarith only [hvhalf]
  have hmid : v+(theta-v)/2 < theta := by linarith
  have hbase : 0 ≤ v+(theta-v)/2 := by positivity
  obtain ⟨J, hdist⟩ := exists_candidate_relative_typeI_remainder_power_bound
    hZ hc hr hq0 hq1 hcenter htheta (18 : ℝ)
  refine ⟨J, ?_⟩
  intro jStar hj
  filter_upwards [hdist jStar hj, eventually_exp_le_floor_exp hbase hmid,
    eventually_rough_cell_sieve_parameters hgap, eventually_rough_test_proxy_cutoff ha,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Real.log 2/a)]
    with L hd hscale hpar hcut hL hLa
  let N : ℕ := ⌊Real.exp (theta*L)⌋₊
  let P : Finset ℕ := (primeBand 0 (Real.exp (Real.sqrt L))).erase 2
  let Q : Finset ℕ := primeBand (Real.exp (a*L)) (Real.exp (v*L))
  have hz : 1 < Real.exp (Real.sqrt L) := hpar.2.2.1
  have hP : ∀ p ∈ P, p.Prime := fun p hp => small_prime_pool_prime (mem_of_mem_erase hp)
  have hQ : ∀ p ∈ Q, p.Prime := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).1
  have hQlower : ∀ p ∈ Q, Real.exp (a*L) < (p : ℝ) := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).2.1
  have hQupper : ∀ p ∈ Q, (p : ℝ) ≤ Real.exp (v*L) := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).2.2
  have hQodd : ∀ p ∈ Q, p ≠ 2 := by
    have hexp : 2 ≤ Real.exp (a*L) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ)<2)]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ ha).mp hLa
      nlinarith only [this]
    intro p hp heq
    have hp' := hQlower p hp
    norm_num [heq] at hp'
    linarith
  have hout : ∀ p ∈ Q, p ∉ P := by
    intro p hp hpP
    have hpmax := small_prime_pool_le (Real.exp_pos (Real.sqrt L)).le (mem_of_mem_erase hpP)
    have hcutexp : Real.exp (Real.sqrt L) ≤ Real.exp (a*L) :=
      Real.exp_le_exp.mpr hcut
    exact (not_lt_of_ge (hpmax.trans hcutexp)) (hQlower p hp)
  have hprodlevel : ∀ p ∈ Q, ∀ d ∈ blockSieveModuli P
      ((Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)), p*d ≤ N := by
    intro p hp d hd
    have hdmax := (block_sieve_modulus_properties P hP _ hd).2.1
    have hprod : (p : ℝ)*(d : ℝ) ≤ Real.exp ((v+(theta-v)/2)*L) := by
      calc
        _ ≤ Real.exp (v*L)*((Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)) :=
          mul_le_mul (hQupper p hp) hdmax (Nat.cast_nonneg d) (Real.exp_pos _).le
        _ ≤ Real.exp (v*L)*Real.exp (((theta-v)/2)*L) :=
          mul_le_mul_of_nonneg_left hpar.2.2.2.1 (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
    exact_mod_cast hprod.trans hscale
  have hs := hsieve P Q (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L q r jStar) N hz hpar.1 hpar.2.1 hP
    (fun p hp => (mem_erase.mp hp).1)
    (fun p hp => small_prime_pool_le (Real.exp_pos _).le (mem_of_mem_erase hp))
    hQ hQodd hout (fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u) hprodlevel
  have hmass : (∑ p ∈ Q, ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter
      (fun u => p ∣ 2*u+1 ∧ ∀ q ∈ P, ¬q ∣ 2*u+1),
      candidateCoefficient c L q r jStar u) =
      candidatePrimeBandRoughMass c L q r jStar
        (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) := by
    unfold candidatePrimeBandRoughMass
    apply sum_congr rfl
    intro p hp
    rw [shifted_rough_prime_filter_eq _ (Real.exp_pos _).le]
  rw [hmass] at hs
  have hN : (N : ℝ) ≤ Real.exp (theta*L) := Nat.floor_le (Real.exp_pos _).le
  have herr := hd N hN
  have herr' : (∑ m ∈ oddSquarefreeModuli N,
      |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r jStar) m|) ≤
      candidateCoefficientWindowMass c L q r jStar *
        ((1+16*primeEulerProductUpperConstant)*L^(-18 : ℝ)) := by
    convert herr using 1; ring
  exact hs.trans (add_le_add le_rfl herr')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prime_band_sqrt_rough_mass_density_upper
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q a v : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1)
    (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1/2) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      candidatePrimeBandRoughMass c L q r jStar
          (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) ≤
        (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a)+ε)*
          candidateCoefficientWindowMass c L q r jStar / Real.sqrt L := by
  obtain ⟨K, hK, hmass⟩ := exists_candidate_prime_band_sqrt_rough_mass_estimate hZ
  obtain ⟨J, hJ⟩ := hmass c q a v r hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj ε hε
  have hinv : Tendsto (fun L : ℝ => L^(-1 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have hpow : Tendsto (fun L : ℝ => L^(-17 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 17)
  have hlim := ((sqrt_shifted_prime_avoidance_product_tendsto.mul
    (exponential_prime_predecessor_reciprocal_tendsto ha hav)).mul (hinv.const_add 1)).add
      (hpow.const_mul (1+16*primeEulerProductUpperConstant))
  simp only [add_zero, mul_one, mul_zero] at hlim
  have hev := hlim.eventually_lt_const (show
    shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a) <
      shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a)+ε by linarith)
  filter_upwards [hJ jStar hj, hev,
    eventually_rough_cell_order_error_le ha hK.le (-1) 1,
    eventually_ge_atTop (1 : ℝ)] with L hm hd heL hL
  let X := candidateCoefficientWindowMass c L q r jStar
  let V := shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L))
  let H := ∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)), 1/((p : ℝ)-1)
  let C := 1+16*primeEulerProductUpperConstant
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hX : 0 ≤ X := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hV : 0 ≤ V := (shifted_prime_avoidance_product_pos _).le
  have hH : 0 ≤ H := by
    apply sum_nonneg
    intro p hp
    have hpprime := ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    exact div_nonneg (by norm_num) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity [primeEulerProductUpperConstant_pos]
  have he : K*Real.exp (-(roughCellSieveOrder L : ℝ)) ≤ L^(-1 : ℝ) := by
    have hp : 0 ≤ L^((-1 : ℝ)+1)*Real.exp (-(a/2)*L) := by positivity
    nlinarith only [heL, hp, hK]
  have hpow_id : L*L^(-18 : ℝ)=L^(-17 : ℝ) := by
    calc
      _ = L^(1 : ℝ)*L^(-18 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have hpow_bound : Real.sqrt L*L^(-18 : ℝ) ≤ L^(-17 : ℝ) := by
    rw [← hpow_id]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hL)) (by positivity)
  have hmain : 0 ≤ X*V*H := mul_nonneg (mul_nonneg hX hV) hH
  have hupper : candidatePrimeBandRoughMass c L q r jStar
      (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) ≤
      X*V*H*(1+L^(-1 : ℝ))+X*C*L^(-18 : ℝ) := by
    have hb := (le_abs_self _).trans hm
    change _ ≤ X*V*H*K*Real.exp (-(roughCellSieveOrder L : ℝ))+
      X*(C*L^(-18 : ℝ)) at hb
    have he' := mul_le_mul_of_nonneg_left he hmain
    nlinarith only [hb, he']
  apply (le_div_iff₀ hsqrt).mpr
  calc
    _ ≤ (X*V*H*(1+L^(-1 : ℝ))+X*C*L^(-18 : ℝ))*Real.sqrt L :=
      mul_le_mul_of_nonneg_right hupper hsqrt.le
    _ = X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*(Real.sqrt L*L^(-18 : ℝ))) := by ring
    _ ≤ X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*L^(-17 : ℝ)) := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hd.le hX
      change X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*L^(-17 : ℝ)) ≤ _ at hh
      simpa only [mul_comm] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_proxy_upper
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q a v : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1 / 2) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (F : Finset (ℕ × ℕ)) (f : ℕ → ℝ) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∀ w ∈ F, 0 ≤ f w.2 ∧ f w.2 ≤ M / (Mertens.primeProductLimitConstant * Real.sqrt L)) →
        (∀ w ∈ F, f w.2 ≠ 0 → ∀ p ∈ w.2.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * f w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_prime_band_sqrt_rough_mass_density_upper
    hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj M hM ε hε
  let K := Mertens.primeProductLimitConstant
  have hK : 0 < K := Mertens.prime_product_limit_constant_pos
  let δ := ε * K / (M + 1)
  have hδ : 0 < δ ∧ M * δ / K ≤ ε := proxy_mass_error_budget hK hM hε
  filter_upwards [hJ jStar hj δ hδ.1, eventually_rough_test_proxy_cutoff ha,
    eventually_gt_atTop (0 : ℝ)] with L hmass hcut hL
  intro F f u hdata hf hrough
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hC : 0 ≤ M / (K * Real.sqrt L) := div_nonneg hM (mul_pos hK hs).le
  have hbridge := candidate_prime_factor_proxy_bound (c := c) r jStar hq0 (Real.exp_nonneg _)
    (Real.exp_nonneg _) (Real.exp_le_exp.mpr hcut) hC F f u hdata hf hrough
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  calc
    _ ≤ (M / (K * Real.sqrt L)) * candidatePrimeBandRoughMass c L q r jStar
        (Real.exp (a * L)) (Real.exp (v * L)) (Real.exp (Real.sqrt L)) := hbridge
    _ ≤ (M / (K * Real.sqrt L)) *
        ((shiftedSieveRatioConstant * K * Real.log (v / a) + δ) *
          candidateCoefficientWindowMass c L q r jStar / Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hmass hC
    _ = (shiftedSieveRatioConstant * M * Real.log (v / a) + M * δ / K) *
          candidateCoefficientWindowMass c L q r jStar / L :=
      sqrt_proxy_mass_product hK hL _ _ _ _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ.2) hX) hL.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_logarithmic_proxy_upper
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q a v : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1 / 2) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (γ S : ℝ) (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∀ w ∈ F, roughTestCellProxyCoefficient γ L S
          (logarithmicCellBase (L ^ (-S)) (logarithmicCellIndex (L ^ (-S)) w.2)) ≤
            M / (Mertens.primeProductLimitConstant * Real.sqrt L)) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * roughTestLogarithmicProxy γ L S w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_unbalanced_proxy_upper hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj M hM ε hε
  filter_upwards [hJ jStar hj M hM ε hε, eventually_gt_atTop (0 : ℝ)] with L hbound hL
  intro γ S F u hdata hcoef
  apply hbound F (roughTestLogarithmicProxy γ L S) u hdata
  · intro w hw
    refine ⟨rough_test_logarithmic_proxy_nonneg γ L S w.2, ?_⟩
    exact rough_test_logarithmic_proxy_le_coefficient
      (div_nonneg hM (mul_pos Mertens.prime_product_limit_constant_pos (Real.sqrt_pos.mpr hL)).le)
      (hcoef w hw)
  · intro w hw hne
    exact rough_test_logarithmic_proxy_support hne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_bin_upper_uniform_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q γ a v M : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (hγ : 0 < γ) (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1 / 2)
    (hvγ : v < 1 - γ) (hM : 0 ≤ M)
    (hdensity : ∀ α ∈ Set.Icc a v, buchstabDensity γ (1 - α) ≤ M) :
    ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * roughTestLogarithmicProxy γ L S w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_unbalanced_rough_logarithmic_proxy_upper
    hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro S hS jStar hj ε hε
  let R := shiftedSieveRatioConstant * Real.log (v / a)
  let η := ε / (2 * (|R| + 1))
  have hη : 0 < η ∧ R * η ≤ ε / 2 := half_error_density_slack hε
  filter_upwards [hJ jStar hj (M + η) (by positivity) (ε / 2) (by positivity),
    eventually_cofactor_rough_test_coefficient_upper hγ ha hav hvγ
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 33) hS hdensity hη.1,
    eventually_gt_atTop (0 : ℝ)] with L hbound hcoef hL
  intro F u hdata
  have hb := hbound γ S F u hdata (by
    intro w hw
    obtain ⟨huw, hpw, hprod⟩ := hdata w hw
    obtain ⟨hm, hlo, hhi⟩ := arithmetic_window_cofactor_product_bounds hL.le huw hprod
    exact hcoef w.1 w.2 hpw hm hlo hhi)
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  apply hb.trans
  apply div_le_div_of_nonneg_right _ hL.le
  apply mul_le_mul_of_nonneg_right _ hX
  dsimp [R] at hη
  nlinarith [hη.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_finite_bins_upper_uniform_precision
    {ι : Type*} [Fintype ι]
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q : ℝ} {r : ℕ}
    {γ a v M : ι → ℝ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (hγ : ∀ i, 0 < γ i) (ha : ∀ i, 0 < a i) (hav : ∀ i, a i ≤ v i)
    (hvhalf : ∀ i, v i < 1 / 2) (hvγ : ∀ i, v i < 1 - γ i)
    (hM : ∀ i, 0 ≤ M i)
    (hdensity : ∀ i, ∀ α ∈ Set.Icc (a i) (v i), buchstabDensity (γ i) (1 - α) ≤ M i) :
    ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop,
        ∀ (F : ι → Finset (ℕ × ℕ)) (u : ι → ℕ × ℕ → ℕ),
        (∀ i, ∀ w ∈ F i, u i w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a i * L)) (Real.exp (v i * L)) ∧
          w.1 * w.2 = 2 * u i w + 1) →
        (∑ i, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
          roughTestLogarithmicProxy (γ i) L S w.2) ≤
          (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  classical
  have hbins := fun i => exists_candidate_unbalanced_rough_bin_upper_uniform_precision
    hZ hc hr hq0 hq1 hcenter (hγ i) (ha i) (hav i) (hvhalf i) (hvγ i)
    (hM i) (hdensity i)
  choose Js hJs using hbins
  refine ⟨Finset.univ.sup Js, ?_⟩
  intro S hS jStar hj ε hε
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : ((Fintype.card ι : ℝ) + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hδerror : (Fintype.card ι : ℝ) * δ ≤ ε := by nlinarith
  have hbinEvent := fun i => hJs i S hS jStar
    (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hj) δ hδ
  have hEvent := Filter.eventually_all.mpr hbinEvent
  filter_upwards [hEvent, eventually_gt_atTop (0 : ℝ)] with L hbound hL
  intro F u hdata
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  have hsum :
      (∑ i, (shiftedSieveRatioConstant * M i * Real.log (v i / a i) + δ)) =
        shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) +
          (Fintype.card ι : ℝ) * δ := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
        roughTestLogarithmicProxy (γ i) L S w.2) ≤
        ∑ i, (shiftedSieveRatioConstant * M i * Real.log (v i / a i) + δ) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      apply sum_le_sum
      intro i hi
      exact hbound i (F i) (u i) (hdata i)
    _ = (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) +
          (Fintype.card ι : ℝ) * δ) * candidateCoefficientWindowMass c L q r jStar / L := by
      rw [← sum_div, ← sum_mul, hsum]
    _ ≤ (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) + ε) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_right (by linarith [hδerror]) hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_positive_proxy_gap_uniform_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ κ qCut b : ℝ, ∃ h N : ℕ, ∃ M : Fin N → ℝ,
      0 < κ ∧ κ ≤ 1 / 50 ∧ qCut = 1 / 2 - κ ∧ 0 < qCut ∧ qCut < 1 / 2 ∧
      0 < b ∧ b < qCut ∧ 1 ≤ h ∧ Even h ∧ b * (4 * (h : ℝ) + 2) < 1 / 2 ∧
      0 < N ∧
      (∀ i : Fin N,
        reciprocalGrid b qCut N (i : ℕ) < reciprocalGrid b qCut N ((i : ℕ) + 1) ∧
        0 < M i ∧ ∀ α ∈ Set.Icc (reciprocalGrid b qCut N (i : ℕ))
          (reciprocalGrid b qCut N ((i : ℕ) + 1)),
          buchstabDensity (reciprocalGrid b qCut N (i : ℕ)) (1 - α) ≤ M i) ∧
      (∑ i : Fin N, M i * Real.log
        (reciprocalGrid b qCut N ((i : ℕ) + 1) / reciprocalGrid b qCut N (i : ℕ))) ≤
          buchstabDensity b 1 - 1 + 1 / 16 ∧
      ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        ∀ (F : Fin N → Finset (ℕ × ℕ)) (u : Fin N → ℕ × ℕ → ℕ)
          (B : Finset (ℕ × ℕ)) (uB : ℕ × ℕ → ℕ),
        (∀ i, ∀ w ∈ F i, u i w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (reciprocalGrid b qCut N (i : ℕ) * L))
            (Real.exp (reciprocalGrid b qCut N ((i : ℕ) + 1) * L)) ∧
          w.1 * w.2 = 2 * u i w + 1) →
        (∀ w ∈ B, balancedPairWindow κ L w ∧
          uB w ∈ arithmeticProductWindow 1 (Real.exp L) ∧ w.1 * w.2 = 2 * uB w + 1) →
        (shiftedSieveRatioConstant / 3) * candidateCoefficientWindowMass c L q r jStar / L ≤
          candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
            (∑ i : Fin N, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
              roughTestLogarithmicProxy (reciprocalGrid b qCut N (i : ℕ)) L S w.2) -
            ∑ w ∈ B, candidateCoefficient c L q r jStar (uB w) *
              primeLogarithmicProxy L S w.1 * primeLogarithmicProxy L S w.2 := by
  obtain ⟨Kpre, hKpre, hpre⟩ := exists_candidate_shifted_rough_mass_density_lower hZ
  obtain ⟨Cbal, hCbal, Jbal, hbal⟩ :=
    exists_candidate_balanced_logarithmic_prime_proxy_bound hc hr hq0 hq1 hcenter
  obtain ⟨κ, qCut, b, h, N, M, hκ, hκup, hqCut, hqCut0, hqCuthalf, hb, hbq,
    hh, heven, hlevel, hκloss, hN, hbins, hmesh, hmargin⟩ :=
      exists_positive_buchstab_mesh_parameters Kpre Cbal hCbal.le
  have hstart (i : Fin N) : 0 < reciprocalGrid b qCut N (i : ℕ) :=
    hb.trans_le (reciprocal_grid_mem hbq.le hN (Nat.le_of_lt i.isLt)).1
  have hend (i : Fin N) : reciprocalGrid b qCut N ((i : ℕ) + 1) < 1 / 2 :=
    (reciprocal_grid_mem hbq.le hN (Nat.succ_le_of_lt i.isLt)).2.trans_lt hqCuthalf
  have hgap (i : Fin N) : reciprocalGrid b qCut N ((i : ℕ) + 1) <
      1 - reciprocalGrid b qCut N (i : ℕ) := by
    have hs := (reciprocal_grid_mem hbq.le hN (Nat.le_of_lt i.isLt)).2
    have he := hend i
    linarith
  refine ⟨κ, qCut, b, h, N, M, hκ, hκup, hqCut,
    hqCut0, hqCuthalf, hb, hbq, hh, heven, hlevel, hN, hbins, hmesh, ?_⟩
  obtain ⟨Junbal, hunbal⟩ := exists_candidate_unbalanced_rough_finite_bins_upper_uniform_precision
    hZ hc hr hq0 hq1 hcenter hstart hstart (fun i => (hbins i).1.le) hend hgap
      (fun i => (hbins i).2.1.le) (fun i => (hbins i).2.2)
  obtain ⟨Jpre, hprebound⟩ := hpre c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  refine ⟨max Jpre (max Junbal Jbal), ?_⟩
  intro S hS jStar hj
  have hjpre : Jpre < jStar := lt_of_le_of_lt (le_max_left _ _) hj
  have hjunbal : Junbal < jStar := lt_of_le_of_lt
    ((le_max_left Junbal Jbal).trans (le_max_right Jpre _)) hj
  have hjbal : Jbal < jStar := lt_of_le_of_lt
    ((le_max_right Junbal Jbal).trans (le_max_right Jpre _)) hj
  have hd : 0 < shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  have hε : 0 < shiftedSieveRatioConstant / 24 := by positivity
  filter_upwards [hprebound jStar hjpre _ hε, hunbal S hS jStar hjunbal _ hε,
    hbal S hS, eventually_proxy_gap_reciprocal_bound (C := Cbal) hd] with L hpreL hunbalL hbalL htail
  intro F u B uB hF hB
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  have hu := hunbalL F u hF
  have hbL := hbalL κ hκ.le hκup jStar hjbal B uB
    (fun w hw => (hB w hw).1) (fun w hw => (hB w hw).2.2)
  have hm : shiftedSieveRatioConstant / 2 <
      (shiftedSieveRatioConstant * Mertens.primeProductLimitConstant / b) *
        (1 - Kpre * Real.exp (-(h : ℝ))) -
      shiftedSieveRatioConstant *
        (∑ i : Fin N, M i * Real.log
          (reciprocalGrid b qCut N ((i : ℕ) + 1) / reciprocalGrid b qCut N (i : ℕ))) -
      Cbal * κ := by
    convert hmargin using 1
    ring
  exact candidate_proxy_gap_arithmetic hd htail.1 hX htail.2 hm hpreL hu hbL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_fraction_of_fixed_slot_error_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {c q : ℝ} {r : ℕ} (hc : 0<c) (hr : 0<r) (hq0 : 0≤q) (hq1 : q<1)
    (hcenter : (11/5:ℝ)*(r:ℝ)*c=1)
    (hR : ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∃ S : ℝ, 0≤S ∧ ∀ᶠ L : ℝ in atTop,
        |ambientBuchstabMeshError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) b (1/2-κ) κ L S N| ≤
            ((N:ℝ)+1)*candidateCoefficientWindowMass c L q r jStar*L^(-2:ℝ)) :
    ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ᶠ L : ℝ in atTop,
      (shiftedSieveRatioConstant/4)*candidateCoefficientWindowMass c L q r jStar/L ≤
        ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2*u+1).Prime),
          candidateCoefficient c L q r jStar u := by
  classical
  obtain ⟨κ,qCut,b,h,N,M,hκ,hκmax,hqCut,hqCut0,hqCuthalf,hb,hbq,hh,heven,hlevel,hN,hbins,hmesh,hgap⟩ :=
    exists_candidate_positive_proxy_gap_uniform_precision hZ hc hr hq0 hq1 hcenter
  subst qCut
  obtain ⟨Jerr,herr⟩ := hR κ b N hκ hκmax hb hbq hN
  obtain ⟨Jgap,hgapAll⟩ := hgap
  refine ⟨max Jerr Jgap,?_⟩
  intro jStar hj
  have hjerr := lt_of_le_of_lt (le_max_left Jerr Jgap) hj
  have hjgap := lt_of_le_of_lt (le_max_right Jerr Jgap) hj
  obtain ⟨S,hS,herrS⟩ := herr jStar hjerr
  have hratio : 0<shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  filter_upwards [herrS,hgapAll S hS jStar hjgap,
    eventually_shifted_ambient_mesh_prime_lower hκ hκmax hbq.le hN,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (12*((N:ℝ)+1)/shiftedSieveRatioConstant)]
    with L herror hpositive hlower hL hLbig
  let T := arithmeticProductWindow 1 (Real.exp L)
  let μ := candidateCoefficient c L q r jStar
  let X := candidateCoefficientWindowMass c L q r jStar
  let F : Fin N → Finset (ℕ×ℕ) := fun i => shiftedPrimeBandPairs T
    (Real.exp (reciprocalGrid b (1/2-κ) N (i:ℕ)*L))
    (Real.exp (reciprocalGrid b (1/2-κ) N ((i:ℕ)+1)*L))
  let B := shiftedBalancedPairs T κ L
  have hμ : ∀u∈T,0≤μ u := fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u
  have hX : 0≤X := sum_nonneg hμ
  have hpos := hpositive F (fun _ => shiftedPairIndex) B shiftedPairIndex
    (fun i v hv => shifted_prime_band_pair_data T _ _ hv)
    (fun v hv => by
      have hd := shifted_balanced_pair_data T κ L hv
      exact ⟨hd.2.1,hd.1,hd.2.2⟩)
  have hlo := hlower μ S hμ
  let E := ambientBuchstabMeshError T μ b (1/2-κ) κ L S N
  let U := ambientBuchstabUnbalancedProxy T μ b (1/2-κ) L S N
  let BP := ambientBuchstabBalancedProxy T μ κ L S
  let R := candidateShiftedRoughMass c L q r jStar (Real.exp (b*L))
  change (shiftedSieveRatioConstant/3)*X/L ≤ R-U-BP at hpos
  change R-U-BP-E ≤ ∑ u∈(shiftedRoughSet T (Real.exp (b*L))).filter
    (fun u=>(2*u+1).Prime),μ u at hlo
  have hscalar : ((N:ℝ)+1)*L^(-2:ℝ) ≤ (shiftedSieveRatioConstant/12)/L := by
    rw [Real.rpow_neg hL.le,Real.rpow_two,← div_eq_mul_inv]
    have hbig := (div_le_iff₀ hratio).mp hLbig
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    have heq : ((shiftedSieveRatioConstant/12)/L)*L^2=shiftedSieveRatioConstant*L/12 := by
      field_simp
    rw [heq]
    linarith
  have hE : E ≤ (shiftedSieveRatioConstant/12)*X/L := by
    have he := (le_abs_self E).trans herror
    have hh := mul_le_mul_of_nonneg_left hscalar hX
    calc
      E ≤ ((N:ℝ)+1)*X*L^(-2:ℝ) := he
      _ = X*(((N:ℝ)+1)*L^(-2:ℝ)) := by ring
      _ ≤ X*((shiftedSieveRatioConstant/12)/L) := hh
      _ = _ := by ring
  have hprime : (shiftedSieveRatioConstant/4)*X/L ≤
      ∑ u∈(shiftedRoughSet T (Real.exp (b*L))).filter (fun u=>(2*u+1).Prime),μ u := by
    have heq : (shiftedSieveRatioConstant/4)*X/L=
      (shiftedSieveRatioConstant/3)*X/L-(shiftedSieveRatioConstant/12)*X/L := by ring
    rw [heq]
    linarith
  apply hprime.trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact mem_filter.mpr ⟨(mem_shifted_rough_set_iff T _ u).mp (mem_filter.mp hu).1 |>.1,
      (mem_filter.mp hu).2⟩
  · intro u hu hnot
    exact hμ u (mem_filter.mp hu).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_mass_supply_of_half_fixed_slot_replacement
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (hR : CandidateHalfFixedSlotReplacement) :
    CandidateShiftedPrimeMassSupply := by
  apply candidate_shifted_prime_mass_supply_of_half_positive_fraction
  intro c r hc hr hcenter
  obtain ⟨J, hJ⟩ := candidate_shifted_prime_fraction_of_fixed_slot_error_bound
    hZ hc (by omega : 0 < r) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1) hcenter (hR c r hc hr hcenter)
  refine ⟨J, ?_⟩
  intro jStar hj
  refine ⟨shiftedSieveRatioConstant/4, ?_, hJ jStar hj⟩
  have hratio : 0 < shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_fixed_slot_replacement
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (hR : CandidateHalfFixedSlotReplacement) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_prime_mass_and_zero_free
    (candidate_shifted_prime_mass_supply_of_half_fixed_slot_replacement hZ hR) hZ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_fixed_slot_components
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (hR : CandidateHalfFixedSlotComponentBounds) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_half_fixed_slot_replacement hZ
    (candidate_half_fixed_slot_replacement_of_component_bounds hR)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_active_blocks
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (hB : CandidateHalfActiveBlockBounds) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_half_fixed_slot_components hZ
    (candidate_half_components_of_active_blocks hB)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_actual_zero_free_and_candidate_half_active_blocks
    (hB : CandidateHalfActiveBlockBounds) : (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_half_active_blocks actual_zero_free hB
end Bounty.WeakZeroFree
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_cell_bound_of_zero_free (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ U W : ℝ, 0 ≤ U → 0 ≤ W →
        ‖∑ x : (∀ j, P j), (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
          then χ ((∏ j, (x j).val : ℕ) : ZMod q) else 0)‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ I _ _ P V i hV hp hmass a b hPi ha hb U W hU hW
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hB : 0 ≤ C * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by positivity
  have h := prime_tuple_cell_norm_le P V i hV hp hmass χ U W hB (fun c hc => by
    rw [hPi]
    simpa only [Nat.cast_mul] using
      hbound q hq χ hχ a b (c : ℝ) U W ha hb (by exact_mod_cast hc) hU hW)
  calc
    _ ≤ (C * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a)) / V i := h
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_cell_correlation_bound (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ), 0 < q → 0 < r →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨q, χ⟩ : (n : ℕ) × DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ U W : ℝ, 0 ≤ U → 0 ≤ W →
        ‖∑ x : (∀ j, P j), (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
          then χ ((∏ j, (x j).val : ℕ) : ZMod q) *
            star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0)‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 96) * (1 + Real.log (q * r : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := prime_tuple_cell_bound_of_zero_free hZ
  refine ⟨C, hC, ?_⟩
  intro q r hq hr χ ψ hχ hψ hne I _ _ P V i hV hp hmass a b hPi ha hb U W hU hW
  have hn := primitive_product_level_mul_star_ne_one χ ψ hq hr hχ hψ hne
  have h := hbound (q * r) (Nat.mul_pos hq hr)
    (χ.changeLevel (Nat.dvd_mul_right q r) * star (ψ.changeLevel (Nat.dvd_mul_left r q)))
    hn P V i hV hp hmass a b hPi ha hb U W hU hW
  simpa only [product_level_mul_star_nat_apply] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_log_cell_correlation_bound (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ), 0 < q → 0 < r →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨q, χ⟩ : (n : ℕ) × DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h : ℝ, 0 < h → ∀ d : ℤ,
        ‖∑ x : (∀ j, P j),
          if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
            (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
              χ ((∏ j, (x j).val : ℕ) : ZMod q) *
              star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 96) * (1 + Real.log (q * r : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := prime_tuple_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q r hq hr χ ψ hχ hψ hne I _ _ P V i hV hp hmass a b hPi ha hb h hh d
  let U := Real.exp (((d : ℝ) - 1) * h)
  let W := Real.exp ((d : ℝ) * h)
  have hbnd := hbound q r hq hr χ ψ hχ hψ hne P V i hV hp hmass a b hPi ha hb U W
    (Real.exp_pos _).le (Real.exp_pos _).le
  have heq (x : ∀ j, P j) :
      (if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
        (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          χ ((∏ j, (x j).val : ℕ) : ZMod q) *
          star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0) =
      (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
        (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
        then χ ((∏ j, (x j).val : ℕ) : ZMod q) *
          star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0) := by
    have hn : 0 < ∏ j, (x j).val := Finset.prod_pos (fun j _ => hp j _ (x j).property)
    simp only [upper_log_cell_nat_eq_iff hh hn]
    change (if U < _ ∧ _ ≤ W then _ else _) = _
    split_ifs <;> simp only [mul_assoc, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => heq x)]
  exact hbnd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_log_cell_kernel_energy (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : Type*} [Fintype T] (q : T → ℕ) (χ : (t : T) → DirichletCharacter ℂ (q t)),
      (∀ t, 0 < q t) → (∀ t, (χ t).IsPrimitive) →
      Function.Injective (fun t => (⟨q t, χ t⟩ : (n : ℕ) × DirichletCharacter ℂ n)) →
      ∀ Q : ℕ, 0 < Q → (∀ t, q t ≤ Q) →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      (∀ t j p, p ∈ P j → p.Coprime (q t)) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      (Fintype.card T - 1 : ℕ) *
        (((C / V i) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
      ∀ f : (∀ j, P j) → ℂ,
        (∑ x, finiteProductWeight (physicalLabelLaw (P := P) V) x *
          ‖∑ y, (finiteProductWeight (physicalLabelLaw (P := P) V) y : ℂ) *
            finiteCellFrameKernel (finiteProductWeight (physicalLabelLaw (P := P) V))
              (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept
              (fun t z => star (χ t ((∏ j, (z j).val : ℕ) : ZMod (q t)))) x y * f y‖ ^ 2) ≤
        4 * ∑ x, finiteProductWeight (physicalLabelLaw (P := P) V) x * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro T _ q χ hq hχ hinj Q hQ hqQ I _ _ P V i hV hp hmass hcop a b hPi ha hb h ξ hh hξ kept hkept hsmall f
  have hVi := hV i
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ (C / V i) * a ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a) := by
    have := Real.log_nonneg hQ1
    positivity
  refine finite_cell_kernel_energy_of_raw_gram
    (finiteProductWeight (physicalLabelLaw (P := P) V)) ?_
    (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept hδ hξ hkept
    (fun t z => star (χ t ((∏ j, (z j).val : ℕ) : ZMod (q t)))) ?_ hsmall ?_ f
  · intro x
    exact Finset.prod_nonneg (fun j _ => physical_label_law_nonneg V (fun k => (hV k).le) j (x j))
  · intro t x _
    rw [norm_star]
    exact prime_tuple_character_norm_one P (χ t) (hcop t) x
  · intro d hd t s hts
    have hraw := hbnd (q t) (q s) (hq t) (hq s) (χ t) (χ s) (hχ t) (hχ s)
      (fun he => hts (hinj he)) P V i hV hp hmass a b hPi ha hb h hh d
    have hqprod : (0 : ℝ) < (q t * q s : ℕ) := by exact_mod_cast Nat.mul_pos (hq t) (hq s)
    have hprod : (q t * q s : ℕ) ≤ Q * Q := Nat.mul_le_mul (hqQ t) (hqQ s)
    have hlogs : Real.log (q t * q s : ℕ) ≤ Real.log (Q * Q : ℕ) :=
      Real.log_le_log hqprod (by exact_mod_cast hprod)
    have hmono : (C / V i) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (q t * q s : ℕ) / Real.log a) ≤
        (C / V i) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hlogs hlog.le)) (by positivity)
    simpa only [starRingEnd_apply, star_star] using hraw.trans hmono
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_smallness (Q : ℕ) {V C a ξ : ℝ}
    (hV : 0 < V) (hC : 0 < C) (ha : 2 ≤ a) (hQ : 0 < Q) (hξ : 0 < ξ)
    (hsmall : (Q * Q - 1 : ℕ) *
      (((C / V) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1) :
    (Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) *
      (((C / V) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ ((C / V) * a ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ := by
    have := Real.log_nonneg hQ1
    positivity
  have hcard : (Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) ≤ Q * Q - 1 :=
    Nat.sub_le_sub_right (bounded_primitive_character_card_le Q) 1
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ).trans hsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_kernel_energy (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      (Q * Q - 1 : ℕ) *
        (((C / V i) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
      ∀ f : (∀ j, P j) → ℂ,
        (∑ x, finiteProductWeight (physicalLabelLaw V) x *
          ‖∑ y, (finiteProductWeight (physicalLabelLaw V) y : ℂ) *
            primeProductIdealKernel P V Q h kept x y * f y‖ ^ 2) ≤
        4 * ∑ x, finiteProductWeight (physicalLabelLaw V) x * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_kernel_energy hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept hsmall f
  have hs := bounded_primitive_smallness Q (hV i) hC ha hQ hξ hsmall
  change _ ≤ _
  unfold primeProductIdealKernel
  have test := hbnd (T := BoundedPrimitiveCharacter Q) boundedPrimitiveModulus boundedPrimitiveValue
    bounded_primitive_modulus_pos bounded_primitive_value_primitive
    (bounded_primitive_character_injective Q) Q hQ bounded_primitive_modulus_le
    P V i hV (fun j p h => (hp j p h).1.pos) hmass
    (fun t j p h => prime_above_modulus_coprime (hp j p h).1
      (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_le t) (hp j p h).2)
    a b hPi ha hb h ξ hh hξ kept hkept hs f
  exact test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_family_log_cell_gram (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h : ℝ, 0 < h → ∀ d : ℤ,
      ∀ t s : BoundedPrimitiveCharacter Q, t ≠ s →
        ‖∑ x : (∀ j, P j),
          if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
            (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
              boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t)) *
              star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s))) else 0‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 96) * (1 + Real.log (Q * Q : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h hh d t s hts
  have hVi := hV i
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hraw := hbnd (boundedPrimitiveModulus t) (boundedPrimitiveModulus s)
    (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_pos s)
    (boundedPrimitiveValue t) (boundedPrimitiveValue s)
    (bounded_primitive_value_primitive t) (bounded_primitive_value_primitive s)
    (fun he => hts (bounded_primitive_character_injective Q he))
    P V i hV hp hmass a b hPi ha hb h hh d
  have hprod : boundedPrimitiveModulus t * boundedPrimitiveModulus s ≤ Q * Q :=
    Nat.mul_le_mul (bounded_primitive_modulus_le t) (bounded_primitive_modulus_le s)
  have hpos : (0 : ℝ) < (boundedPrimitiveModulus t * boundedPrimitiveModulus s : ℕ) := by
    exact_mod_cast Nat.mul_pos (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_pos s)
  have hl := Real.log_le_log hpos (show ((boundedPrimitiveModulus t * boundedPrimitiveModulus s : ℕ) : ℝ) ≤ (Q * Q : ℕ) by exact_mod_cast hprod)
  apply hraw.trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hl hlog.le)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_character_reproduction (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      ∀ (t : BoundedPrimitiveCharacter Q) (y : ∀ j, P j),
      upperLogCell h (Real.log (∏ j, (y j).val : ℕ)) ∈ kept →
        ‖(∑ x, (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
            primeProductIdealKernel P V Q h kept x y *
            boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t))) -
          boundedPrimitiveValue t ((∏ j, (y j).val : ℕ) : ZMod (boundedPrimitiveModulus t))‖ ≤
        (Q * Q : ℕ) * (((C / V i) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) := by
  obtain ⟨C, hC, hbnd⟩ := prime_family_log_cell_gram hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept t y hy
  let ψ : BoundedPrimitiveCharacter Q → (∀ j, P j) → ℂ := fun s x =>
    star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s)))
  let δ := (C / V i) * a ^ (-(1 : ℝ) / 96) * (1 + Real.log (Q * Q : ℕ) / Real.log a)
  have hVi := hV i
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ δ := by
    have := Real.log_nonneg hQ1
    dsimp only [δ]
    positivity
  have hunit : ∀ s x, finiteProductWeight (physicalLabelLaw (P := P) V) x ≠ 0 → ‖ψ s x‖ = 1 := by
    intro s x _
    rw [show ψ s x = star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s))) from rfl, norm_star]
    exact prime_tuple_character_norm_one P (boundedPrimitiveValue s)
      (fun j p hj => prime_above_modulus_coprime (hp j p hj).1
        (bounded_primitive_modulus_pos s) (bounded_primitive_modulus_le s) (hp j p hj).2) x
  have hraw : ∀ d ∈ kept, ∀ s u, s ≠ u →
      ‖∑ x : (∀ j, P j), if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
        (finiteProductWeight (physicalLabelLaw V) x : ℂ) * (starRingEnd ℂ) (ψ s x) * ψ u x else 0‖ ≤ δ := by
    intro d _ s u hsu
    simpa only [ψ, starRingEnd_apply, star_star] using
      hbnd Q hQ P V i hV (fun j p hj => (hp j p hj).1.pos) hmass a b hPi ha hb h hh d s u hsu
  have hrec := finite_cell_character_reproduction
    (finiteProductWeight (physicalLabelLaw (P := P) V))
    (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) kept ψ hunit hδ hξ hkept hraw t y hy
    (fun s => by
      dsimp only [ψ]
      rw [norm_star]
      exact (boundedPrimitiveValue s).norm_le_one _)
  have hc : ((Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast (Nat.sub_le (Fintype.card (BoundedPrimitiveCharacter Q)) 1).trans
      (bounded_primitive_character_card_le Q)
  have hout := hrec.trans (mul_le_mul_of_nonneg_right hc (div_nonneg hδ hξ.le))
  simpa only [primeProductIdealKernel, ψ, starRingEnd_apply, star_star, δ] using hout
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_reproduction_error_majorant (c C q v x L : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hL : 1 < L) (Q : ℕ) (V ξ a : ℝ)
    (hQ : 0 < Q) (hQbound : (Q : ℝ) ≤ L ^ q)
    (hV : L ^ (-v) ≤ V) (hξ : L ^ (-x) ≤ ξ) (ha : Real.exp (L ^ c) ≤ a) :
    ((Q * Q : ℕ) : ℝ) *
        (((C / V) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a)) / ξ) ≤
      (2 * C) * Real.exp (-(1 / 96 : ℝ) * L ^ c) * L ^ (4 * q + v + x) := by
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := (Real.rpow_pos_of_pos hL0 (-v)).trans_le hV
  have hξ0 : 0 < ξ := (Real.rpow_pos_of_pos hL0 (-x)).trans_le hξ
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have halog : 1 ≤ Real.log a := by
    have hh := Real.log_le_log (Real.exp_pos (L ^ c)) ha
    rw [Real.log_exp] at hh
    exact (Real.one_le_rpow hL.le hc.le).trans hh
  have hVinv : 1 / V ≤ L ^ v := by
    calc
      _ ≤ 1 / L ^ (-v) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 (-v)) hV
      _ = _ := by rw [Real.rpow_neg hL0.le]; simp
  have hξinv : 1 / ξ ≤ L ^ x := by
    calc
      _ ≤ 1 / L ^ (-x) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 (-x)) hξ
      _ = _ := by rw [Real.rpow_neg hL0.le]; simp
  have hadecay : a ^ (-(1 : ℝ) / 96) ≤ Real.exp (-(1 / 96 : ℝ) * L ^ c) := by
    calc
      _ ≤ (Real.exp (L ^ c)) ^ (-(1 : ℝ) / 96) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) ha (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have hQsq : (Q : ℝ) ^ 2 ≤ (L ^ q) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) hQbound 2
  have hlogbound : 1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a ≤ 2 * (L ^ q) ^ 2 :=
    (prime_kernel_log_factor_le Q a hQ halog).trans (by linarith)
  have hlog0 : 0 ≤ 1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a := by
    have hQQ : (1 : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Q * Q by nlinarith)
    have hh := Real.log_nonneg hQQ
    positivity
  calc
    _ = (Q : ℝ) ^ 2 * C * (1 / V) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a) * (1 / ξ) := by
      push_cast
      ring
    _ ≤ (L ^ q) ^ 2 * C * L ^ v * Real.exp (-(1 / 96 : ℝ) * L ^ c) *
        (2 * (L ^ q) ^ 2) * L ^ x := by
      gcongr
    _ = _ := by
      rw [show 4 * q + v + x = q + q + v + q + q + x by ring]
      simp only [Real.rpow_add hL0]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_kernel_reproduction_error_small (c C q v x D : ℝ)
    (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℕ) (V ξ a : ℝ), 0 < Q →
      (Q : ℝ) ≤ L ^ q → L ^ (-v) ≤ V → L ^ (-x) ≤ ξ → Real.exp (L ^ c) ≤ a →
      ((Q * Q : ℕ) : ℝ) *
        (((C / V) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a)) / ξ) ≤ L ^ (-D) := by
  filter_upwards [eventually_exp_neg_rpow_mul_rpow_le hc (by norm_num : (0 : ℝ) < 1 / 96)
      (4 * q + v + x + 1) D,
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (2 * C)] with L hdecay hL hCL
  intro Q V ξ a hQ hQbound hV hξ ha
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ (2 * C) * Real.exp (-(1 / 96 : ℝ) * L ^ c) * L ^ (4 * q + v + x) :=
      prime_kernel_reproduction_error_majorant c C q v x L hc hC hL Q V ξ a
        hQ hQbound hV hξ ha
    _ ≤ L * Real.exp (-(1 / 96 : ℝ) * L ^ c) * L ^ (4 * q + v + x) := by
      gcongr
    _ = Real.exp (-(1 / 96 : ℝ) * L ^ c) * L ^ (4 * q + v + x + 1) := by
      rw [Real.rpow_add hL0 (4 * q + v + x) 1, Real.rpow_one]
      ring
    _ ≤ L ^ (-D) := hdecay
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_dirichlet_reproduction (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      ∀ q : ℕ, 0 < q → q ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (y : ∀ j, P j),
      upperLogCell h (Real.log (∏ j, (y j).val : ℕ)) ∈ kept →
        ‖(∑ x, (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
            primeProductIdealKernel P V Q h kept x y *
            χ ((∏ j, (x j).val : ℕ) : ZMod q)) -
          χ ((∏ j, (y j).val : ℕ) : ZMod q)‖ ≤
        (Q * Q : ℕ) * (((C / V i) * a ^ (-(1 : ℝ) / 96) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) := by
  obtain ⟨C, hC, hbnd⟩ := prime_product_ideal_character_reproduction hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept q hq hqQ χ y hy
  obtain ⟨t, _, ht⟩ := bounded_primitive_inducing hq hqQ χ
  have heval (x : ∀ j, P j) :
      boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t)) =
        χ ((∏ j, (x j).val : ℕ) : ZMod q) := by
    apply ht
    exact Nat.coprime_prod_left_iff.mpr (fun j _ =>
      prime_above_modulus_coprime (hp j (x j).val (x j).property).1 hq hqQ
        (hp j (x j).val (x j).property).2)
  simpa only [heval] using hbnd Q hQ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept t y hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeKernelError (C : ℝ) (Q : ℕ) (V a ξ : ℝ) : ℝ :=
  (Q * Q : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 96) *
    (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_error_nonneg {C V a ξ : ℝ} {Q : ℕ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (ha : 2 ≤ a) (hξ : 0 ≤ ξ) (hQ : 0 < Q) :
    0 ≤ primeKernelError C Q V a ξ := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hq : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.mul_pos hQ hQ
  have hlogq := Real.log_nonneg hq
  unfold primeKernelError
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_major_arc_comparison (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ keptP keptR : Finset ℤ,
    (∀ d ∈ keptP, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))) d) →
    (∀ d ∈ keptR, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := R) W))
      (fun y => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))) d) →
    ∀ (x : ∀ k, P k) (y : ∀ k, R k),
    upperLogCell h (Real.log (∏ k, (x k).val : ℕ)) ∈ keptP →
    upperLogCell h (Real.log (∏ k, (y k).val : ℕ)) ∈ keptR →
    ∀ r : ℕ, 0 < r → r ≤ Q → ∀ u : ℤ, ∀ ζ β B : ℝ, 0 ≤ B →
    ((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ) ≤ B →
    (∀ d e, primeProductIdealKernel P V Q h keptP d x *
      primeProductIdealKernel R W Q h keptR e y ≠ 0 →
      ((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ) ≤ B) →
    ‖finiteTwoKernelAverage (finiteProductWeight (physicalLabelLaw V))
        (finiteProductWeight (physicalLabelLaw W))
        (primeProductIdealKernel P V Q h keptP) (primeProductIdealKernel R W Q h keptR) x y
        (fun d e => Complex.exp (Complex.I *
          (ζ * Real.log (((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ)) +
            2 * Real.pi * (((u : ℝ) / r + β) *
              (((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ))) : ℝ))) -
      Complex.exp (Complex.I *
        (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
          2 * Real.pi * (((u : ℝ) / r + β) *
            (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))‖ ≤
      (2 * h * (|ζ| + 2 * Real.pi * |β| * B)) * (Q * Q : ℕ) * (Q * Q : ℕ) +
        Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ +
          primeKernelError C Q (W j) a' ξ +
          primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ) := by
  obtain ⟨C, hC, hrep⟩ := prime_product_ideal_dirichlet_reproduction hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hξ keptP keptR hkeptP hkeptR
    x y hx hy r hr hrQ u ζ β B hB hxy hsupport
  let π : (∀ k, P k) → ℕ := fun d => ∏ k, (d k).val
  let τ : (∀ k, R k) → ℕ := fun e => ∏ k, (e k).val
  have hπpos (d : ∀ k, P k) : (0 : ℝ) < π d := by
    exact_mod_cast Finset.prod_pos (fun k _ => (hP k (d k).val (d k).property).1.pos)
  have hτpos (e : ∀ k, R k) : (0 : ℝ) < τ e := by
    exact_mod_cast Finset.prod_pos (fun k _ => (hR k (e k).val (e k).property).1.pos)
  have hπ (d : ∀ k, P k) : (π d).Coprime r :=
    Nat.coprime_prod_left_iff.mpr (fun k _ => prime_above_modulus_coprime
      (hP k (d k).val (d k).property).1 hr hrQ (hP k (d k).val (d k).property).2)
  have hτ (e : ∀ k, R k) : (τ e).Coprime r :=
    Nat.coprime_prod_left_iff.mpr (fun k _ => prime_above_modulus_coprime
      (hR k (e k).val (e k).property).1 hr hrQ (hR k (e k).val (e k).property).2)
  have hμ (d : ∀ k, P k) : 0 ≤ finiteProductWeight (physicalLabelLaw V) d :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (d k))
  have hν (e : ∀ k, R k) : 0 ≤ finiteProductWeight (physicalLabelLaw W) e :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (e k))
  let M := fun d e => majorArcMultiplier ζ β (Real.log ((π d : ℝ) * τ e))
  have hm (d : ∀ k, P k) (e : ∀ k, R k)
      (hne : primeProductIdealKernel P V Q h keptP d x * primeProductIdealKernel R W Q h keptR e y ≠ 0) :
      ‖M d e - M x y‖ ≤ 2 * h * (|ζ| + 2 * Real.pi * |β| * B) := by
    exact major_arc_multiplier_log_products ζ β _ _ _ _ B h (hπpos d) (hτpos e)
      (hπpos x) (hτpos y)
      (prime_ideal_kernel_log_localized P V Q hh keptP d x (mul_ne_zero_iff.mp hne).1).le
      (prime_ideal_kernel_log_localized R W Q hh keptR e y (mul_ne_zero_iff.mp hne).2).le
      (hsupport d e hne) hxy
  have hmain := rational_kernel_multiplier_comparison π τ
    (finiteProductWeight (physicalLabelLaw V)) (finiteProductWeight (physicalLabelLaw W))
    (primeProductIdealKernel P V Q h keptP) (primeProductIdealKernel R W Q h keptR) x y
    hr hrQ u hπ hτ
    (prime_kernel_error_nonneg hC.le (hV i).le ha hξ.le hQ)
    (prime_kernel_error_nonneg hC.le (hW j).le ha' hξ.le hQ)
    (fun χ => hrep Q hQ P V i hV hP hVP a b hPi ha hb h ξ hh hξ keptP hkeptP r hr hrQ χ x hx)
    (fun χ => hrep Q hQ R W j hW hR hWR a' b' hRj ha' hb' h ξ hh hξ keptR hkeptR r hr hrQ χ y hy)
    hμ hν (by positivity)
    (prime_ideal_kernel_abs_column_le P V (fun k => (hV k).le) Q h keptP
      (fun d hd => hξ.trans_le (hkeptP d hd)) x)
    (prime_ideal_kernel_abs_column_le R W (fun k => (hW k).le) Q h keptR
      (fun d hd => hξ.trans_le (hkeptR d hd)) y)
    M (by exact (major_arc_multiplier_norm ζ β _).le) hm
  have hphase (d : ∀ k, P k) (e : ∀ k, R k) :
      M d e * Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ)) =
        Complex.exp (Complex.I * (ζ * Real.log ((π d : ℝ) * τ e) +
          2 * Real.pi * (((u : ℝ) / r + β) * ((π d : ℝ) * τ e)) : ℝ)) := by
    simpa only [Nat.cast_mul] using
      major_arc_rational_phase_factor ζ β u (mul_pos (hπpos d) (hτpos e))
  simpa only [hphase, π, τ] using hmain
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_gram_error_le {C V a ξ : ℝ} {Q : ℕ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (ha : 2 ≤ a) (hξ : 0 ≤ ξ) (hQ : 0 < Q) :
    (Q * Q - 1 : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ primeKernelError C Q V a ξ := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hq : (1 : ℝ) ≤ (Q * Q : ℕ) := by exact_mod_cast Nat.mul_pos hQ hQ
  have hlogq := Real.log_nonneg hq
  unfold primeKernelError
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.sub_le (Q * Q) 1
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_kernel_error_and_energy_small (c C q v x D : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℕ) (V ξ a : ℝ), 0 < Q →
      (Q : ℝ) ≤ L ^ q → L ^ (-v) ≤ V → L ^ (-x) ≤ ξ → Real.exp (L ^ c) ≤ a →
      primeKernelError C Q V a ξ ≤ L ^ (-D) ∧
      (Q * Q - 1 : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 := by
  filter_upwards [eventually_prime_kernel_reproduction_error_small c C q v x D hc hC,
    eventually_ge_atTop (1 : ℝ)] with L herror hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  intro Q V ξ a hQ hQb hV hξ ha
  have herr : primeKernelError C Q V a ξ ≤ L ^ (-D) := herror Q V ξ a hQ hQb hV hξ ha
  have ha2 : 2 ≤ a := by
    calc
      2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL hc.le)
      _ ≤ a := ha
  refine ⟨herr, (prime_kernel_gram_error_le hC.le ?_ ha2 ?_ hQ).trans (herr.trans ?_)⟩
  · exact (Real.rpow_pos_of_pos hL0 (-v)).le.trans hV
  · exact (Real.rpow_pos_of_pos hL0 (-x)).le.trans hξ
  · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (show -D ≤ 0 by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_major_arc_dyadic_pairing (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ →
    ∀ U T : ℝ, 0 ≤ U → 0 ≤ T →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ x, f x ≠ 0 → U ≤ ((∏ k, (x k).val : ℕ) : ℝ) ∧
      ((∏ k, (x k).val : ℕ) : ℝ) ≤ 2 * U) →
    (∀ y, g y ≠ 0 → T ≤ ((∏ k, (y k).val : ℕ) : ℝ) ∧
      ((∏ k, (y k).val : ℕ) : ℝ) ≤ 2 * T) →
    ∀ r : ℕ, 0 < r → r ≤ Q → ∀ u : ℤ, ∀ ζ β : ℝ,
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let cellP := fun x : (∀ k, P k) => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))
    let cellR := fun y : (∀ k, R k) => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
        2 * Real.pi * (((u : ℝ) / r + β) *
          (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)‖ ≤
      (Real.sqrt (((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ) +
        (2 * h * (|ζ| + 2 * Real.pi * |β| * (16 * U * T))) * (Q * Q : ℕ) * (Q * Q : ℕ) +
        Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ + primeKernelError C Q (W j) a' ξ +
          primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ)) *
      Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  obtain ⟨C, hC, hpoint⟩ := prime_major_arc_comparison.{u} hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ U T hU hT f g hf hg r hr hrQ u ζ β
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let cellP := fun x : (∀ k, P k) => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))
  let cellR := fun y : (∀ k, R k) => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))
  let keptP := primeProductRetainedCells P V h ξ
  let keptR := primeProductRetainedCells R W h ξ
  let KA := primeProductIdealKernel P V Q h keptP
  let KB := primeProductIdealKernel R W Q h keptR
  let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
    (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
      2 * Real.pi * (((u : ℝ) / r + β) *
        (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
  let comparison := fun x y => finiteTwoKernelAverage μ ν KA KB x y phase
  let E := fun x y => cellP x ∉ keptP ∨ cellR y ∉ keptR
  let ε := (2 * h * (|ζ| + 2 * Real.pi * |β| * (16 * U * T))) * (Q * Q : ℕ) * (Q * Q : ℕ) +
    Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ + primeKernelError C Q (W j) a' ξ +
      primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ)
  have hμ (x : ∀ k, P k) : 0 ≤ μ x :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (x k))
  have hν (y : ∀ k, R k) : 0 ≤ ν y :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (y k))
  have hμmass : ∑ x, μ x = 1 :=
    finite_product_weight_sum_one _ (fun k => physical_label_law_sum V k (hV k) (hVP k))
  have hνmass : ∑ y, ν y = 1 :=
    finite_product_weight_sum_one _ (fun k => physical_label_law_sum W k (hW k) (hWR k))
  have hraw (x : ∀ k, P k) (y : ∀ k, R k) : ‖phase x y‖ ≤ 1 := by
    have hn (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    exact (hn _).le
  have hzero (x : ∀ k, P k) (y : ∀ k, R k) (he : E x y) : comparison x y = 0 := by
    rcases he with hx | hy
    · apply finite_two_kernel_average_zero_left
      intro d
      exact prime_ideal_kernel_zero_of_right_discarded P V Q h keptP d x hx
    · apply finite_two_kernel_average_zero_right
      intro e
      exact prime_ideal_kernel_zero_of_right_discarded R W Q h keptR e y hy
  have hε : 0 ≤ ε := by
    have hεA := prime_kernel_error_nonneg hC.le (hV i).le ha hξ.le hQ
    have hεB := prime_kernel_error_nonneg hC.le (hW j).le ha' hξ.le hQ
    dsimp only [ε]
    positivity
  have hclose (x : ∀ k, P k) (y : ∀ k, R k)
      (hfx : f x ≠ 0) (hgy : g y ≠ 0) (he : ¬ E x y) :
      ‖phase x y - comparison x y‖ ≤ ε := by
    have hx : cellP x ∈ keptP := not_not.mp (not_or.mp he).1
    have hy : cellR y ∈ keptR := not_not.mp (not_or.mp he).2
    have hc := prime_kernel_pair_dyadic_cap P V R W Q
      (fun k p hp => (hP k p hp).1.pos) (fun k p hp => (hR k p hp).1.pos)
      hh hh2 keptP keptR hU hT x y (hf x hfx).2 (hg y hgy).2
    have hp := hpoint Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hξ keptP keptR
      (fun d hd => prime_product_retained_cell_mass P V h ξ hd)
      (fun e he => prime_product_retained_cell_mass R W h ξ he)
      x y hx hy r hr hrQ u ζ β (16 * U * T) (by positivity) hc.1 hc.2
    rw [norm_sub_rev]
    exact hp
  have hpair := finite_retained_comparison_pairing_supported μ ν hμ hν hμmass hνmass
    E phase comparison hraw hzero f g hε hclose
  have hmass : finitePairEventMass μ ν E ≤
      ((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ :=
    finite_pair_discarded_mass_le μ ν hμ hν hμmass hνmass cellP cellR hξ.le
  have heps : Real.sqrt (finitePairEventMass μ ν E) + ε ≤
      Real.sqrt (((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ) + ε :=
    (add_le_add) (Real.sqrt_le_sqrt hmass) le_rfl
  have hbound := hpair.trans (mul_le_mul_of_nonneg_right heps (Real.sqrt_nonneg _))
  simpa only [ε, add_assoc] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_minor_arc_dyadic_pairing (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ →
    (Q * Q - 1 : ℕ) * (((C₀ / V i) * a ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
    (Q * Q - 1 : ℕ) * (((C₀ / W j) * a' ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a')) / ξ) ≤ 1 →
    ∀ U T : ℕ, 0 < U → 0 < T →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ x, f x ≠ 0 → U ≤ (∏ k, (x k).val : ℕ) ∧ (∏ k, (x k).val : ℕ) < 2 * U) →
    (∀ y, g y ≠ 0 → T ≤ (∏ k, (y k).val : ℕ) ∧ (∏ k, (y k).val : ℕ) < 2 * T) →
    ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
    (∀ m : ℕ, (∑ x ∈ Finset.univ.filter (fun x : (∀ k, P k) => (∏ k, (x k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) x) ≤ C / (m : ℝ)) →
    (∀ m : ℕ, (∑ y ∈ Finset.univ.filter (fun y : (∀ k, R k) => (∏ k, (y k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) y) ≤ D / (m : ℝ)) →
    ∀ r : ℕ, 0 < r → ∀ u : ℤ, (r : ℤ).gcd u = 1 →
    ∀ β : ℝ, |β| ≤ 1 / (r : ℝ) ^ 2 → ∀ ζ : ℝ,
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
        2 * Real.pi * (((u : ℝ) / r + β) *
          (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)‖ ≤
      33 * Real.sqrt (6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (T : ℝ) + (r : ℝ) / ((U : ℝ) * T))) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, henergy⟩ := prime_product_ideal_kernel_energy.{u} hZ
  refine ⟨C₀, hC₀, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ hsmallP hsmallR
    U T hU hT f g hf hg C D hC hD hμatom hνatom r hr u hcop β hβ ζ
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
  let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
  have hμ (x : ∀ k, P k) : 0 ≤ μ x :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (x k))
  have hν (y : ∀ k, R k) : 0 ≤ ν y :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (y k))
  have hπ (x : ∀ k, P k) : 0 < (∏ k, (x k).val : ℕ) :=
    Finset.prod_pos (fun k _ => (hP k (x k).val (x k).property).1.pos)
  have hτ (y : ∀ k, R k) : 0 < (∏ k, (y k).val : ℕ) :=
    Finset.prod_pos (fun k _ => (hR k (y k).val (y k).property).1.pos)
  have hEA := henergy Q hQ P V i hV hP hVP a b hPi ha hb h ξ hh hξ
    (primeProductRetainedCells P V h ξ)
    (fun d hd => prime_product_retained_cell_mass P V h ξ hd) hsmallP f
  have hEB := henergy Q hQ R W j hW hR hWR a' b' hRj ha' hb' h ξ hh hξ
    (primeProductRetainedCells R W h ξ)
    (fun d hd => prime_product_retained_cell_mass R W h ξ hd) hsmallR g
  have hTf := prime_kernel_transform_dyadic_support P V Q
    (fun k p hp => (hP k p hp).1.pos) hh hh2 (primeProductRetainedCells P V h ξ) f hf
  have hTg := prime_kernel_transform_dyadic_support R W Q
    (fun k p hp => (hR k p hp).1.pos) hh hh2 (primeProductRetainedCells R W h ξ) g hg
  exact kernel_full_phase_dyadic_comparison
    (fun x : ∀ k, P k => ∏ k, (x k).val) (fun y : ∀ k, R k => ∏ k, (y k).val)
    hπ hτ U T hU hT μ ν hμ hν KA KB f g hf hg hTf hTg hEA hEB
    hC hD hμatom hνatom hr hcop hβ ζ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_all_frequency_dyadic_pairing (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ CM CE : ℝ, 0 < CM ∧ 0 < CE ∧
    ∀ L q κ t n x w z d B : ℝ,
    512 ≤ L → 0 ≤ q → 0 ≤ t → 0 ≤ d →
    2 * κ + t + 2 * B + 3 ≤ q →
    n + 2 * B + 2 ≤ x → 4 * q + max z q + B + 2 ≤ w → q + B + 2 ≤ d →
    ∀ Q : ℕ, Q = ⌊L ^ q⌋₊ → 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ → h ≤ L ^ (-w) → ξ ≤ L ^ (-x) →
    (Q * Q - 1 : ℕ) * (((CE / V i) * a ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
    (Q * Q - 1 : ℕ) * (((CE / W j) * a' ^ (-(1 : ℝ) / 96) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a')) / ξ) ≤ 1 →
    primeKernelError CM Q (V i) a ξ ≤ L ^ (-d) →
    primeKernelError CM Q (W j) a' ξ ≤ L ^ (-d) →
    (((finiteOccupiedCells (fun v : (∀ k, P k) =>
        upperLogCell h (Real.log (∏ k, (v k).val : ℕ)))).card +
      (finiteOccupiedCells (fun v : (∀ k, R k) =>
        upperLogCell h (Real.log (∏ k, (v k).val : ℕ)))).card : ℕ) : ℝ) ≤ L ^ n →
    ∀ U T : ℕ, L ^ q ≤ (U : ℝ) → L ^ q ≤ (T : ℝ) →
    Real.log ((U : ℝ) * T) ≤ L ^ t →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ v, f v ≠ 0 → U ≤ (∏ k, (v k).val : ℕ) ∧ (∏ k, (v k).val : ℕ) < 2 * U) →
    (∀ v, g v ≠ 0 → T ≤ (∏ k, (v k).val : ℕ) ∧ (∏ k, (v k).val : ℕ) < 2 * T) →
    ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → C ≤ L ^ κ → D ≤ L ^ κ →
    (∀ m : ℕ, (∑ v ∈ Finset.univ.filter (fun v : (∀ k, P k) => (∏ k, (v k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) v) ≤ C / (m : ℝ)) →
    (∀ m : ℕ, (∑ v ∈ Finset.univ.filter (fun v : (∀ k, R k) => (∏ k, (v k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) v) ≤ D / (m : ℝ)) →
    ∀ α ζ : ℝ, |ζ| ≤ L ^ z →
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (v : ∀ k, P k) (s : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (v k).val : ℕ) : ℝ) * (∏ k, (s k).val : ℕ)) +
        2 * Real.pi * (α * (((∏ k, (v k).val : ℕ) : ℝ) * (∏ k, (s k).val : ℕ))) : ℝ))
    ‖∑ v, ∑ s, ((μ v * ν s : ℝ) : ℂ) *
      ((phase v s - finiteTwoKernelAverage μ ν KA KB v s phase) * f v * g s)‖ ≤
      L ^ (-B) * Real.sqrt ((∑ v, μ v * ‖f v‖ ^ 2) * ∑ s, ν s * ‖g s‖ ^ 2) := by
  obtain ⟨CM, hCM, hmajor⟩ := prime_major_arc_dyadic_pairing.{u} hZ
  obtain ⟨CE, hCE, hminor⟩ := prime_minor_arc_dyadic_pairing.{u} hZ
  refine ⟨CM, CE, hCM, hCE, ?_⟩
  intro L q κ t n x w z d B hL hq ht hd hparam hxp hwp hdp Q hQfloor hQ
    I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR a b a' b' hPi hRj ha hb ha' hb'
    h ξ hh hh2 hξ hhb hξb hsmallP hsmallR hεP hεR hcells U T hUb hTb hlog
    f g hf hg C D hC hD hCb hDb hμatom hνatom α ζ hζ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hU0 : (0 : ℝ) < U := (Real.rpow_pos_of_pos hL0 q).trans_le hUb
  have hT0 : (0 : ℝ) < T := (Real.rpow_pos_of_pos hL0 q).trans_le hTb
  have hU : 0 < U := by exact_mod_cast hU0
  have hT : 0 < T := by exact_mod_cast hT0
  obtain ⟨u, r, β, hr, hcop, hα, hβ, hscale, hratio, hcase⟩ :=
    polynomial_dirichlet_dichotomy α L q U T hL1 hq hUb hTb
  rw [hα]
  rcases hcase with hmajorr | hminorr
  · have hrQ : r ≤ Q := by simpa only [hQfloor] using hmajorr
    have hpair := hmajor Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ U T hU0.le hT0.le f g
      (fun v hv => ⟨by exact_mod_cast (hf v hv).1, by exact_mod_cast (hf v hv).2.le⟩)
      (fun v hv => ⟨by exact_mod_cast (hg v hv).1, by exact_mod_cast (hg v hv).2.le⟩)
      r hr hrQ u ζ β
    apply hpair.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hQb : (Q : ℝ) ≤ L ^ q := by
      rw [hQfloor]
      exact Nat.floor_le (Real.rpow_pos_of_pos hL0 q).le
    have hnum := major_arc_coefficient_small hL (Nat.cast_nonneg Q) (by positivity)
      hξ.le hh.le (abs_nonneg ζ) (mul_nonneg (abs_nonneg β) (mul_pos hU0 hT0).le)
      (prime_kernel_error_nonneg hCM.le (hV i).le ha hξ.le hQ)
      (prime_kernel_error_nonneg hCM.le (hW j).le ha' hξ.le hQ) hq hd
      hQb hcells hξb hhb hζ hscale hεP hεR hxp hwp hdp
    convert hnum using 1 <;> first | rfl | (push_cast; ring)
  · have hpair := hminor Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ hsmallP hsmallR
      U T hU hT f g hf hg C D hC hD hμatom hνatom r hr u hcop β hβ ζ
    apply hpair.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact minor_arc_uniform_factor_le hL hC hD ht hq hparam hCb hDb
      hUb hTb hminorr.le hratio hlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_arbitrary_test_comparison
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c κ s z v B : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hz : 0 ≤ z) (hB : 0 ≤ B) :
    let A := B + 2 * (s + 1)
    let q := 2 * κ + (s + 1) + 2 * A + 3
    let w := 4 * q + max z q + A + 2
    let x := (s + w + 2) + 2 * A + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    L ^ (-v) ≤ V i → L ^ (-v) ≤ W j →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    Real.exp (L ^ c) ≤ a → 0 ≤ b → Real.exp (L ^ c) ≤ a' → 0 ≤ b' →
    (∀ t : (∀ k, P k), Real.log (∏ k, (t k).val : ℕ) ≤ L ^ s) →
    (∀ t : (∀ k, R k), Real.log (∏ k, (t k).val : ℕ) ≤ L ^ s) →
    (∀ m : ℕ, (∑ t ∈ Finset.univ.filter (fun t : (∀ k, P k) => (∏ k, (t k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) t) ≤ L ^ κ / (m : ℝ)) →
    (∀ m : ℕ, (∑ t ∈ Finset.univ.filter (fun t : (∀ k, R k) => (∏ k, (t k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) t) ≤ L ^ κ / (m : ℝ)) →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    ∀ α ζ : ℝ, |ζ| ≤ L ^ z →
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (t : ∀ k, P k) (r : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (t k).val : ℕ) : ℝ) * (∏ k, (r k).val : ℕ)) +
        2 * Real.pi * (α * (((∏ k, (t k).val : ℕ) : ℝ) * (∏ k, (r k).val : ℕ))) : ℝ))
    ‖∑ t, ∑ r, ((μ t * ν r : ℝ) : ℂ) *
      ((phase t r - finiteTwoKernelAverage μ ν KA KB t r phase) * f t * g r)‖ ≤
      L ^ (-B) * Real.sqrt ((∑ t, μ t * ‖f t‖ ^ 2) * ∑ r, ν r * ‖g r‖ ^ 2) := by
  intro A q w x
  let n := s + w + 2
  let d := q + A + 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hw : 1 ≤ w := by
    have hmax : 0 ≤ max z q := hz.trans (le_max_left _ _)
    dsimp only [w]
    linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨CM, CE, hCM, hCE, hbound⟩ := prime_all_frequency_dyadic_pairing.{u} hZ
  filter_upwards [eventually_ge_atTop (512 : ℝ),
    eventually_prime_kernel_error_and_energy_small c CM q v x d hc hCM hd,
    eventually_prime_kernel_error_and_energy_small c CE q v x d hc hCE hd,
    eventually_prime_band_product_scale.{u} hc q] with L hL hM hE hprod
  intro Q h ξ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR hVi hWj
    a b a' b' hPi hRj ha hb ha' hb' hmaxP hmaxR hμatom hνatom f g α ζ hζ
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let π := fun t : ∀ k, P k => (∏ k, (t k).val : ℕ)
  let τ := fun t : ∀ k, R k => (∏ k, (t k).val : ℕ)
  let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
  let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
  let phase := fun (t : ∀ k, P k) (r : ∀ k, R k) => Complex.exp (Complex.I *
    (ζ * Real.log ((π t : ℝ) * τ r) + 2 * Real.pi * (α * ((π t : ℝ) * τ r)) : ℝ))
  let K := fun t r => phase t r - finiteTwoKernelAverage μ ν KA KB t r phase
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hQ : 0 < Q := Nat.floor_pos.mpr (Real.one_le_rpow hL1 hq)
  have hQb : (Q : ℝ) ≤ L ^ q := Nat.floor_le (Real.rpow_pos_of_pos hL0 q).le
  have hh : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hL0 _
  have hh2 : h ≤ Real.log 2 := polynomial_width_le_log_two (by linarith) hw
  have ha2 : 2 ≤ a := by
    have he : 2 ≤ Real.exp (L ^ c) := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL1 hc.le)
    exact he.trans ha
  have ha2' : 2 ≤ a' := by
    have he : 2 ≤ Real.exp (L ^ c) := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL1 hc.le)
    exact he.trans ha'
  have hμ (t : ∀ k, P k) : 0 ≤ μ t :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (t k))
  have hν (t : ∀ k, R k) : 0 ≤ ν t :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (t k))
  have hπ (t : ∀ k, P k) : 0 < π t :=
    Finset.prod_pos (fun k _ => (hP k (t k).val (t k).property).1.pos)
  have hτ (t : ∀ k, R k) : 0 < τ t :=
    Finset.prod_pos (fun k _ => (hR k (t k).val (t k).property).1.pos)
  have hlogP (t : ∀ k, P k) : 0 ≤ Real.log (π t) ∧ Real.log (π t) ≤ L ^ s :=
    ⟨Real.log_nonneg (by exact_mod_cast hπ t), hmaxP t⟩
  have hlogR (t : ∀ k, R k) : 0 ≤ Real.log (τ t) ∧ Real.log (τ t) ≤ L ^ s :=
    ⟨Real.log_nonneg (by exact_mod_cast hτ t), hmaxR t⟩
  have hcells := two_upper_log_cell_cards_polynomial
    (fun t => Real.log (π t)) (fun t => Real.log (τ t)) (by linarith : 4 ≤ L) hs
    (show 0 ≤ w by linarith) hlogP hlogR
  have hminP := hprod P i (fun k p hp => (hP k p hp).1.pos) a b hPi ha hb
  have hminR := hprod R j (fun k p hp => (hR k p hp).1.pos) a' b' hRj ha' hb'
  have hMP := (hM Q (V i) ξ a hQ hQb hVi le_rfl ha).1
  have hMR := (hM Q (W j) ξ a' hQ hQb hWj le_rfl ha').1
  have hEP := (hE Q (V i) ξ a hQ hQb hVi le_rfl ha).2
  have hER := (hE Q (W j) ξ a' hQ hQb hWj le_rfl ha').2
  change ‖∑ t, ∑ r, ((μ t * ν r : ℝ) : ℂ) * (K t r * f t * g r)‖ ≤ _
  rw [finite_weighted_pairing_reorder]
  apply finite_dyadic_pairing_polynomial_bound π τ μ ν hμ hν f g K hL0
    (finite_dyadic_card_polynomial π hπ (by linarith) hs hmaxP)
    (finite_dyadic_card_polynomial τ hτ (by linarith) hs hmaxR)
  intro k _ l _
  by_cases hfk : ∃ t, finiteDyadicTest π k f t ≠ 0
  · by_cases hgl : ∃ r, finiteDyadicTest τ l g r ≠ 0
    · have hU := finite_dyadic_endpoint_scales π f hπ (fun t _ => hminP t) hmaxP hfk
      have hT := finite_dyadic_endpoint_scales τ g hτ (fun t _ => hminR t) hmaxR hgl
      have hlog := dyadic_log_product_polynomial
        (show (0 : ℝ) < (2 ^ k : ℕ) by positivity)
        (show (0 : ℝ) < (2 ^ l : ℕ) by positivity) (by linarith : 2 ≤ L) hU.2 hT.2
      have hp := hbound L q κ (s + 1) n x w z d A hL hq (by positivity) hd
        (by dsimp only [q]; linarith) (by dsimp only [x, n]; linarith)
        (by dsimp only [w]; linarith) (by dsimp only [d]; linarith) Q rfl hQ
        P V i R W j hV hW hP hR hVP hWR a b a' b' hPi hRj ha2 hb ha2' hb'
        h ξ hh hh2 hξ le_rfl le_rfl hEP hER hMP hMR hcells (2 ^ k) (2 ^ l) hU.1 hT.1 hlog
        (finiteDyadicTest π k f) (finiteDyadicTest τ l g)
        (finite_dyadic_test_range π f (fun t _ => hπ t) k)
        (finite_dyadic_test_range τ g (fun r _ => hτ r) l)
        (L ^ κ) (L ^ κ) (by positivity) (by positivity) le_rfl le_rfl hμatom hνatom α ζ hζ
      have he : -B - (s + 1) - (s + 1) = -A := by dsimp only [A]; ring
      rw [he, ← finite_weighted_pairing_reorder]
      exact hp
    · have hg0 : ∀ r, finiteDyadicTest τ l g r = 0 := by
        intro r
        by_contra hn
        exact hgl ⟨r, hn⟩
      simp [hg0]
  · have hf0 : ∀ t, finiteDyadicTest π k f t = 0 := by
      intro t
      by_contra hn
      exact hfk ⟨t, hn⟩
    simp [hf0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_interval_mellin_power_bound (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ (Ioc m n).filter Nat.Prime, harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤
          L^(-Bsave) := by
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_prime_band_coprime_relative_power_bound hZ ha2 (Bsave+T+1),
    eventually_rpow_le_exp_sqrt T, eventually_ge_atTop (10 : ℝ)] with L hraw hmod hL10
  intro Y hY r hr hrT χ hχ v hv m n hmn hYm hn
  have hL : 0 < L := by linarith
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hrL : (r : ℝ) ≤ Real.exp L := hrT.trans (hmod.trans
    (Real.exp_le_exp.mpr (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))))
  have hexp : Real.exp ((a/2)*L) < Y := by
    apply lt_of_lt_of_le _ hY
    exact Real.exp_lt_exp.mpr (by nlinarith)
  by_cases heq : m = n
  · subst n
    simp only [Ioc_self, filter_empty, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn heq
  let g := fun i : ℕ => if i.Prime then χ (i : ZMod r) else 0
  have hprefix : ∀ i ∈ Icc m n,
      ‖∑ j ∈ Ioc m i, g j‖ ≤ 2*Y*L^(-(Bsave+T+1)) := by
    intro i hi
    have hb := hraw r hr hrL χ hχ (i : ℝ) 1 (m : ℝ) (i : ℝ)
      (Nat.cast_nonneg _) zero_lt_one (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      1 (by omega) (by simpa only [Nat.cast_one] using Real.one_le_exp hL.le)
    have hset : ((primeBand (Real.exp ((a/2)*L)) (i : ℝ)).filter
        (fun p : ℕ => (m : ℝ) < 1*(p : ℝ) ∧ 1*(p : ℝ) ≤ i)).filter
        (fun p => p.Coprime 1) = (Ioc m i).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_primeBand_iff (Real.exp_pos _).le (Nat.cast_nonneg i),
        one_mul, Nat.coprime_one_right_iff, and_true, mem_Ioc, Nat.cast_lt, Nat.cast_le]
      constructor
      · intro hp
        exact ⟨hp.2, hp.1.1⟩
      · intro hp
        have hpY : Y ≤ (p : ℝ) := hYm.trans (Nat.cast_le.mpr hp.1.1)
        exact ⟨⟨hp.2, hexp.trans_le hpY, hp.1.2⟩, hp.1⟩
    rw [hset, div_one] at hb
    have hiY : (i : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn
    have hb' := hb.trans (mul_le_mul_of_nonneg_right hiY (by positivity))
    simpa only [g, sum_filter] using hb'
  have hh := norm_harmonic_mellin_interval_sum_le g hY0 hmn' hYm hn
    (v := v) (B := 2*Y*L^(-(Bsave+T+1))) (by positivity) hprefix
  have hpow : 1 ≤ L^T := Real.one_le_rpow (by linarith) hT
  have hgain : 2*(3+2*|v|) ≤ L^(T+1) := by
    calc
      _ ≤ 10*L^T := by nlinarith
      _ ≤ L*L^T := mul_le_mul_of_nonneg_right hL10 (by positivity)
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]; ring
  calc
    _ = ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ := by
      simp only [sum_filter, g, mul_ite, mul_zero]
    _ ≤ ((3+2*|v|)/Y)*(2*Y*L^(-(Bsave+T+1))) := hh
    _ = (2*(3+2*|v|))*L^(-(Bsave+T+1)) := by field_simp
    _ ≤ L^(T+1)*L^(-(Bsave+T+1)) := mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_mellin_band_power_bound (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a C T : ℝ} (ha : 0 < a) (hC : 0 < C) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : ℝ, Real.exp (a*L) ≤ A → 0 ≤ B → B ≤ Real.exp (C*L) →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ v : ℝ, |v| ≤ L^T →
        ‖∑ p ∈ primeBand A B, harmonicMellinWeight v p*χ (p : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_prime_interval_mellin_power_bound hZ ha2 hT (Bsave+2),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*Real.log 2/a),
    eventually_ge_atTop (C/Real.log 2+1)] with L hprime hL1 hLa hLc
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro A B hA hB hBmax r hr hrT χ hχ v hv
  have hA0 : 0 ≤ A := (Real.exp_pos _).le.trans hA
  let F := primeBand A B
  let w := fun p : ℕ => harmonicMellinWeight v p*χ (p : ZMod r)
  have hFpos : ∀ p ∈ F, 0 < p := fun p hp => ((mem_primeBand_iff hA0 hB p).mp hp).1.pos
  have hFlow : ∀ p ∈ F, Real.exp (a*L) < (p : ℝ) := fun p hp =>
    hA.trans_lt ((mem_primeBand_iff hA0 hB p).mp hp).2.1
  have hFupper : ∀ p ∈ F, p ≤ ⌊Real.exp (C*L)⌋₊ := fun p hp =>
    Nat.le_floor (((mem_primeBand_iff hA0 hB p).mp hp).2.2.trans hBmax)
  have hcount : ((dyadicNatIndices F).card : ℝ) ≤ L^2 := by
    have hraw := dyadicNatIndices_card_le_log F ⌊Real.exp (C*L)⌋₊ hFupper
    have hNpos : 0 < ⌊Real.exp (C*L)⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
    have hlog : Real.log (⌊Real.exp (C*L)⌋₊ : ℝ) ≤ C*L := by
      simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr hNpos)
        (Nat.floor_le (Real.exp_pos _).le)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ Real.log (⌊Real.exp (C*L)⌋₊ : ℝ)/Real.log 2+1 := hraw
      _ ≤ (C*L)/Real.log 2+1 := add_le_add (div_le_div_of_nonneg_right hlog hlog2.le) le_rfl
      _ ≤ (C*L)/Real.log 2+L := add_le_add le_rfl hL1
      _ = (C/Real.log 2+1)*L := by ring
      _ ≤ L*L := mul_le_mul_of_nonneg_right hLc hL.le
      _ = L^2 := (pow_two L).symm
  have htwo : 2 ≤ Real.exp ((a/2)*L) := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp
    have hh := (div_le_iff₀ ha).mp hLa
    nlinarith
  have hexp : 2*Real.exp ((a/2)*L) ≤ Real.exp (a*L) := by
    have hm := mul_le_mul_of_nonneg_right htwo (Real.exp_pos ((a/2)*L)).le
    have he : Real.exp ((a/2)*L)*Real.exp ((a/2)*L) = Real.exp (a*L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [he] at hm
  have hbucket : ∀ k ∈ dyadicNatIndices F, ‖∑ p ∈ dyadicNatBucket F k, w p‖ ≤ L^(-(Bsave+2)) := by
    intro k hk
    obtain ⟨p, hp⟩ := (dyadicNatBucket_nonempty_iff F k).mpr hk
    have hpb := dyadicNatBucket_bounds F hFpos hp
    have hpF := (mem_dyadicNatBucket F k p).mp hp |>.1
    let Y : ℝ := (2 : ℝ)^k
    have hY0 : 0 < Y := by positivity
    have hYlow : Real.exp ((a/2)*L) ≤ Y := by
      have hpY : (p : ℝ) < 2*Y := by
        have hh : (p : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hpb.2
        simpa only [pow_succ, Y, mul_comm] using hh
      have hpL := hFlow p hpF
      nlinarith
    let lo := max ⌊A⌋₊ (2^k-1)
    let hi := min ⌊B⌋₊ (2^(k+1)-1)
    have hrepr : dyadicNatBucket F k = (Ioc lo hi).filter Nat.Prime := dyadic_prime_band_bucket A B k
    have hpI : p ∈ Ioc lo hi := (mem_filter.mp (hrepr ▸ hp)).1
    have hlohi : lo ≤ hi := (mem_Ioc.mp hpI).1.le.trans (mem_Ioc.mp hpI).2
    have hYm : Y ≤ (lo+1 : ℕ) := by
      have hkpos : 0 < 2^k := by positivity
      have hh : 2^k ≤ lo+1 := by dsimp [lo]; omega
      dsimp [Y]
      exact_mod_cast hh
    have hhiY : (hi : ℝ) ≤ 2*Y := by
      have hh : hi ≤ 2^(k+1) := (min_le_right _ _).trans (Nat.sub_le _ _)
      have hhR : (hi : ℝ) ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hh
      simpa only [pow_succ, Y, mul_comm] using hhR
    rw [hrepr]
    exact hprime Y hYlow r hr hrT χ hχ v hv lo hi hlohi hYm hhiY
  change ‖∑ p ∈ F, w p‖ ≤ _
  rw [← sum_dyadicNatBuckets F w]
  calc
    _ ≤ ∑ k ∈ dyadicNatIndices F, ‖∑ p ∈ dyadicNatBucket F k, w p‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ dyadicNatIndices F, L^(-(Bsave+2)) := sum_le_sum hbucket
    _ = ((dyadicNatIndices F).card : ℝ)*L^(-(Bsave+2)) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ L^2*L^(-(Bsave+2)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      congr 1
      norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exponential_rough_test_mellin_bound (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {γ C T : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ, 1 ≤ U → 0 ≤ V → V ≤ Real.exp (C*L) →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ v : ℝ, |v| ≤ L^T →
        ‖∑ n ∈ roughBand U V (Real.exp (γ*L)),
          harmonicMellinWeight v n*χ (n : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  filter_upwards [eventually_prime_mellin_band_power_bound hZ hγ hC hT (Bsave+2),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C+2)] with L hprime hL1 hLc
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro U V hU hV hVmax r hr hrT χ hχ v hv
  by_cases hV1 : 1 ≤ V
  swap
  · have hVU : V ≤ U := by linarith
    simp only [roughBand, Ioc_eq_empty_of_le (Nat.floor_le_floor hVU), filter_empty, sum_empty, norm_zero]
    positivity
  let z := Real.exp (γ*L)
  let w := fun n : ℕ => harmonicMellinWeight v n*χ (n : ZMod r)
  have hwprod : ∀ p m : ℕ, 0 < p → 0 < m → w (p*m) = w p*w m := by
    intro p m hp hm
    dsimp [w]
    rw [Nat.cast_mul, harmonic_mellin_weight_mul v (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hm),
      Nat.cast_mul, map_mul]
    ring
  have hwnorm : ∀ m : ℕ, 0 < m → ‖w m‖ ≤ 1/(m : ℝ) := by
    intro m hm
    dsimp [w]
    rw [norm_mul, norm_harmonic_mellin_weight v (Nat.cast_pos.mpr hm)]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  have hfirst : ‖∑ p ∈ primeBand (max U z) V, w p‖ ≤ L^(-(Bsave+2)) :=
    hprime _ V (le_max_right _ _) hV hVmax r hr hrT χ hχ v hv
  have hinner : ∀ m ∈ roughBand 1 V z,
      ‖∑ p ∈ (primeBand z (m.minFac : ℝ)).filter
        (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V), w (p*m)‖ ≤
          (1/(m : ℝ))*L^(-(Bsave+2)) := by
    intro m hm
    have hm0 := roughBand_pos hm
    have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    let P := (primeBand z (m.minFac : ℝ)).filter
      (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V)
    have hsum : (∑ p ∈ P, w (p*m)) = (∑ p ∈ P, w p)*w m := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      exact hwprod p m ((mem_filter.mp (mem_filter.mp hp).1).2.pos) hm0
    have hPbound : ‖∑ p ∈ P, w p‖ ≤ L^(-(Bsave+2)) := by
      dsimp [P]
      rw [primeBand_product_interval (Real.exp_pos _).le (Nat.cast_nonneg _) hmR (by linarith) hV]
      apply hprime _ _ (le_max_left _ _) (le_min (Nat.cast_nonneg _) (div_nonneg hV hmR.le))
        _ r hr hrT χ hχ v hv
      exact (min_le_right _ _).trans ((div_le_self hV hm1).trans hVmax)
    change ‖∑ p ∈ P, w (p*m)‖ ≤ _
    rw [hsum, norm_mul]
    have hmul := mul_le_mul hPbound (hwnorm m hm0) (norm_nonneg _) (by positivity)
    exact hmul.trans_eq (mul_comm _ _)
  have hlogV : Real.log V ≤ C*L := by
    simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le hV1) hVmax
  have hmass : (∑ m ∈ roughBand 1 V z, 1/(m : ℝ)) ≤ 1+C*L :=
    (roughBandHarmonic_le_log hV1).trans (add_le_add le_rfl hlogV)
  have hscale : 2+C*L ≤ L^2 := by
    have hh := mul_le_mul_of_nonneg_right hLc hL.le
    nlinarith
  change ‖∑ n ∈ roughBand U V z, w n‖ ≤ _
  rw [weighted_rough_band_cofactor_identity hU hV (Real.exp_pos _).le w]
  calc
    _ ≤ ‖∑ p ∈ primeBand (max U z) V, w p‖+
        ‖∑ m ∈ roughBand 1 V z,
          ∑ p ∈ (primeBand z (m.minFac : ℝ)).filter
            (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V), w (p*m)‖ := norm_add_le _ _
    _ ≤ L^(-(Bsave+2))+∑ m ∈ roughBand 1 V z, (1/(m : ℝ))*L^(-(Bsave+2)) := by
      apply add_le_add hfirst
      exact (norm_sum_le _ _).trans (sum_le_sum hinner)
    _ = (1+∑ m ∈ roughBand 1 V z, 1/(m : ℝ))*L^(-(Bsave+2)) := by rw [← sum_mul]; ring
    _ ≤ (2+C*L)*L^(-(Bsave+2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ L^2*L^(-(Bsave+2)) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      congr 1
      norm_num
end Bounty.WeakZeroFree
end
