import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveSmall
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.ReflectedLowerTailDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles

open Finset Filter BigOperators
open scoped Topology
open Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace IwaniecLaborde

noncomputable section

/-! ### 1. The `g(p) = 1/p` `BoundingSieve` and its local product bound -/

def natDivDensity : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (1 : ℝ) / (n : ℝ), by simp⟩

lemma natDivDensity_apply {n : ℕ} (hn : n ≠ 0) :
    natDivDensity n = 1 / (n : ℝ) := by
  simp [natDivDensity, hn]

lemma natDivDensity_mult : natDivDensity.IsMultiplicative := by
  constructor
  · simp [natDivDensity]
  · intro m n _
    by_cases hm : m = 0
    · simp [hm, natDivDensity]
    · by_cases hn : n = 0
      · simp [hn, natDivDensity]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [natDivDensity_apply hm, natDivDensity_apply hn, natDivDensity_apply hmn,
          Nat.cast_mul, one_div, mul_inv]

def natDivSieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) : BoundingSieve where
  support := Finset.Icc 1 (∏ p ∈ P, p)
  prodPrimes := ∏ p ∈ P, p
  prodPrimes_squarefree := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)] at h
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := ((∏ p ∈ P, p : ℕ) : ℝ)
  nu := natDivDensity
  nu_mult := natDivDensity_mult
  nu_pos_of_prime p h _ := by
    rw [natDivDensity_apply h.ne_zero]
    exact one_div_pos.mpr (by exact_mod_cast h.pos)
  nu_lt_one_of_prime p h _ := by
    rw [natDivDensity_apply h.ne_zero]
    exact (div_lt_one (by exact_mod_cast h.pos)).mpr (by exact_mod_cast h.one_lt)

theorem natDivSieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p),
      HasDimensionOneLocalProductBound (natDivSieve P hp) K := by
  obtain ⟨J, _, hmain⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left .., ?_⟩
  intro P hp a b ha hab
  have hf : (natDivSieve P hp).prodPrimes.primeFactors = P :=
    Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf]
  let B := P.filter fun (p : ℕ) => a ≤ (p : ℝ) ∧ (p : ℝ) < b
  have hb (p : ℕ) (h : p ∈ B) := hp p (Finset.mem_filter.mp h).1
  have h := hmain B hb a b ha hab (fun p h => (Finset.mem_filter.mp h).2)
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hle : ∏ p ∈ B, (1 - (natDivSieve P hp).nu p)⁻¹ ≤
      ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp'
      have hpr := (hb p hp').1
      have hpos : (0 : ℝ) < 1 - (natDivSieve P hp).nu p := by
        change (0 : ℝ) < 1 - natDivDensity p
        rw [natDivDensity_apply hpr.ne_zero]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
        exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
      exact inv_nonneg.mpr hpos.le
    · intro p hp'
      have hpr := (hb p hp').1
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hb p hp').2
      change (1 - natDivDensity p)⁻¹ ≤ (1 - 1 / ((p : ℝ) - 1))⁻¹
      rw [natDivDensity_apply hpr.ne_zero]
      have hpos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) :=
        sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
      have hdiv : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact inv_anti₀ hpos (by linarith)
  exact hle.trans (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 J) hla.le))
    (div_nonneg hlb hla.le)))

lemma natDivSieve_mainSum_eq_natDivMass (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    (natDivSieve P hp).mainSum (rosserArithmeticWeight P D t) =
      natDivMass D (rosserArithmeticWeight P D t) := by
  classical
  let W := ∏ p ∈ P, p
  let f := rosserArithmeticWeight P D t
  have hprime (p : ℕ) (hp' : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(hp p hp').1, Nat.odd_iff.mpr ((hp p hp').1.eq_two_or_odd.resolve_left
      (by have := (hp p hp').2; omega))⟩
  have hcover (d : ℕ) (hd : f d ≠ 0) : d ∈ W.divisors ∧ d ∈ Finset.Ioc 0 D := by
    have hs := rosserArithmeticWeight_support P D t hprime hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs.1).1
      (Finset.prod_pos (fun p h => (hp p h).1.pos))
    exact ⟨hs.1, Finset.mem_Ioc.mpr ⟨hd1, hs.2.2.1.le⟩⟩
  unfold BoundingSieve.mainSum natDivMass
  have hrew : ∀ d ∈ W.divisors, f d * (natDivSieve P hp).nu d = f d / (d : ℝ) := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
      (Finset.prod_pos (fun p h => (hp p h).1.pos))).ne'
    change f d * natDivDensity d = f d / (d : ℝ)
    rw [natDivDensity_apply hd0, mul_one_div]
  change (∑ d ∈ W.divisors, f d * (natDivSieve P hp).nu d) = ∑ d ∈ Finset.Ioc 0 D, f d / (d : ℝ)
  rw [Finset.sum_congr rfl hrew]
  have hl : (∑ d ∈ W.divisors ∩ Finset.Ioc 0 D, f d / (d : ℝ)) =
      ∑ d ∈ W.divisors, f d / (d : ℝ) := by
    refine Finset.sum_subset Finset.inter_subset_left fun d hd hnot => ?_
    have h : f d = 0 := by
      by_contra hf
      exact hnot (Finset.mem_inter.mpr ⟨hd, (hcover d hf).2⟩)
    simp [h]
  have hr : (∑ d ∈ W.divisors ∩ Finset.Ioc 0 D, f d / (d : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 D, f d / (d : ℝ) := by
    refine Finset.sum_subset Finset.inter_subset_right fun d hd hnot => ?_
    have h : f d = 0 := by
      by_contra hf
      exact hnot (Finset.mem_inter.mpr ⟨(hcover d hf).1, hd⟩)
    simp [h]
  exact hl.symm.trans hr

/-! ### 2. Uniform Rosser lower and upper density bounds for `g(p) = 1/p` -/

theorem natDiv_rosser_lower_density {s η : ℝ} (hs : 2 ≤ s) (hη : 0 < η) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      natDivDensityProduct P * (suzukiContinuousLowerFactor s - η) ≤
        natDivMass D (rosserArithmeticWeight P D false) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := natDivSieve_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hlo⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLA := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) η hη)
  filter_upwards [hLA, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hLA hD hD₂
  intro P hp hcut
  let S := natDivSieve P hp
  let V := natDivDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [Finset.filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    refine Finset.prod_congr rfl fun p h => ?_
    change 1 - natDivDensity p = _
    rw [natDivDensity_apply (hp p h).1.ne_zero]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hlower := hlo S K hK (hlocal P hp) D hD₂ s hs (hσ _ hD) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤
    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hlower
  rw [he, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hc] at hlower
  have hmass := natDivSieve_mainSum_eq_natDivMass P D false hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at hlower
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hLA _).2.le _) hV).trans hlower

private lemma errorEnvelope_odd_le_32_on_Ioc_one_five
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {N : ℕ} (hN : Odd N) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : (5 : ℝ) ^ d ≤ Real.log D)
    (hslo : 1 < s) (hshi : s ≤ 5) :
    errorEnvelope H N D d s ≤ 32 := by
  have hs0 : 0 ≤ s := by linarith
  have hsd : s ^ d ≤ (5 : ℝ) ^ d := Real.rpow_le_rpow hs0 hshi hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 := (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 32 := by
    calc
      (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
      _ = 32 := by norm_num
  have hweighted : weightedHat H .plus s ≤ 1 := by
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s (by linarith) (by norm_num; linarith)]
      norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti : AntitoneOn (weightedHat H .plus) (Set.Icc (3 : ℝ) s) :=
        weightedHat_antitoneOn_Icc_closed hH .plus (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
  have hT : 0 ≤ H.Tplus s := (hH.positive .plus s (by linarith)).le
  have hsT : s * H.Tplus s ≤ 1 := by
    have hw : s ^ 2 * H.Tplus s ≤ 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    nlinarith
  rw [errorEnvelope_odd hN]
  calc
    (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s =
        (1 + s ^ d / Real.log D) ^ s * (s * H.Tplus s) := by ring
    _ ≤ 32 * 1 := mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)
    _ = 32 := by norm_num

theorem natDiv_rosser_upper_density_uniform {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ s : ℝ, 1 < s → s ≤ 5 →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
        natDivMass D (rosserArithmeticWeight P D true) ≤
          natDivDensityProduct P * (suzukiContinuousUpperFactor s + η) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := natDivSieve_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, hdepth⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 5 (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hdecay : Tendsto (fun x : ℝ => (Real.log x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  let M : ℝ := C * Real.exp (Real.sqrt K) * 32
  have hMnn : 0 ≤ M := by dsimp [M]; positivity
  have hsmallR : ∀ᶠ x : ℝ in atTop, M * (Real.log x) ^ (-(1 / 2 : ℝ)) < η := by
    have hmul : Tendsto (fun x : ℝ => M * (Real.log x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => M) atTop (𝓝 M)).mul hdecay)
    exact (tendsto_order.1 hmul).2 η hη
  have hlargeLogR : ∀ᶠ x : ℝ in atTop, (5 : ℝ) ^ (16 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((5 : ℝ) ^ (16 : ℝ)))
  filter_upwards [ht.eventually hsmallR, ht.eventually hlargeLogR, ht.eventually_ge_atTop Dσ,
    eventually_ge_atTop (2 : ℕ)] with D hsmallD hlogD hDσ hD₂
  intro s hs1 hs5 P hp hcut
  let S := natDivSieve P hp
  let V := natDivDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m := S.prodPrimes.primeFactors.card
  let N := 2 * m + 1
  have hNodd : Odd N := ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hz2 : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := (div_le_one (by linarith)).mpr (by linarith)
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hc : ∀ p ∈ S.prodPrimes.primeFactors, p < z := fun p h => hcut p (hf ▸ h)
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := fun p h => lt_of_lt_of_le (hc p h) hzD
  have hSuzuki := hdepth S K hK (hlocal P hp) N hN1 D (by omega) hD₂ s hsdom
    (hs5.trans (hσ _ hDσ)) hz2
  have hfinite :=
    Taske724d7d203de1af512de02c5_chen_triple_switch_aux.finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
      jr1965Section13HatLayers jr1965Section13HatSourceContract m hs1
  have hexact :=
    Taske724d7d203de1af512de02c5_chen_triple_switch_aux.upperRosserSuzukiExactBridge
      S D z (by omega) hlevel hc
  have hVeq : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [Finset.filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    refine Finset.prod_congr rfl fun p h => ?_
    change 1 - natDivDensity p = _
    rw [natDivDensity_apply (hp p h).1.ne_zero]
  have hVsp : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S = V := by
    rw [← suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z : ℝ))
      (fun p h => by exact_mod_cast hc p h), hVeq]
  have hVnn : 0 ≤ V := hVeq ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hDR : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hEnv := errorEnvelope_odd_le_32_on_Ioc_one_five jr1965Section13HatLayers
    jr1965Section13HatSourceContract.toSection13HatContract hNodd (by norm_num) hDR hlogD hs1 hs5
  have hErrLe : C * Real.exp (Real.sqrt K) * errorEnvelope jr1965Section13HatLayers N (D : ℝ) 16 s *
      (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ η := by
    have hlog0 : 0 ≤ Real.log (D : ℝ) := (Real.log_pos hDR).le
    have hdecay0 : 0 ≤ (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlog0 _
    have h1 : C * Real.exp (Real.sqrt K) * errorEnvelope jr1965Section13HatLayers N (D : ℝ) 16 s *
        (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ M * (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hdecay0
      dsimp [M]
      exact mul_le_mul_of_nonneg_left hEnv (mul_nonneg (by linarith) (Real.exp_pos _).le)
    exact h1.trans hsmallD.le
  have hmass := natDivSieve_mainSum_eq_natDivMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [← hmass]
  dsimp only [N, m, z] at hSuzuki hexact hErrLe hfinite ⊢
  rw [hVeq] at hSuzuki
  rw [hVsp] at hexact
  have hstep1 : S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      V + V * (finiteSourceLayer 1 2 (2 * S.prodPrimes.primeFactors.card + 1) s +
        C * Real.exp (Real.sqrt K) *
          errorEnvelope jr1965Section13HatLayers (2 * S.prodPrimes.primeFactors.card + 1) (D : ℝ) 16 s *
          (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ))) :=
    hexact.trans (add_le_add le_rfl hSuzuki)
  calc
    S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D)
      ≤ V * (1 + finiteSourceLayer 1 2 (2 * S.prodPrimes.primeFactors.card + 1) s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope jr1965Section13HatLayers (2 * S.prodPrimes.primeFactors.card + 1) (D : ℝ) 16 s *
            (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ))) := by linarith
    _ ≤ V * (suzukiContinuousUpperFactor s + η) := by
          apply mul_le_mul_of_nonneg_left _ hVnn
          linarith

/-! ### 3. Continuity, bounds, and positivity of Suzuki continuous sieve factors -/

lemma suzukiLowerSieveAmplitude_pos : 0 < suzukiLowerSieveAmplitude := by
  rw [Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract]
  positivity

private lemma profilePrimitive_shift_local (t : ℝ) :
    profilePrimitive t = ∫ u in (2 : ℝ)..(t + 2), Real.log (u - 1) / u := by
  have h := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := t) (fun u => Real.log (u - 1) / u) 2
  rw [zero_add] at h
  calc
    _ = ∫ u in (0 : ℝ)..t, Real.log (u + 2 - 1) / (u + 2) := by
      unfold profilePrimitive profileDensity
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [show u + 2 - 1 = 1 + u by ring, add_comm u 2]
    _ = _ := h

lemma suzukiUpperFactor_eq_rosserUpperProfile_five {s : ℝ} (hs : 1 < s) (hs' : s ≤ 5) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude * rosserUpperProfile s := by
  by_cases h : s ≤ 3
  · have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
      jr1965Section13HatSourceContract hs h
    rw [rosserUpperProfile, max_eq_left (by linarith : s - 3 ≤ 0),
      show profilePrimitive 0 = 0 by simp [profilePrimitive], add_zero, suzukiContinuousUpperFactor]
    field_simp [show s ≠ 0 by linarith]
    linarith
  · rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract
      (by linarith : 3 ≤ s) hs', rosserUpperProfile,
      max_eq_right (by linarith : 0 ≤ s - 3), profilePrimitive_shift_local,
      show s - 3 + 2 = s - 1 by ring]
    ring

private lemma continuous_profilePrimitive_max :
    Continuous (fun u : ℝ => profilePrimitive (max 0 u)) := by
  let g : ℝ → ℝ := fun t => profileDensity (max 0 t)
  have hg : Continuous g := by
    unfold g profileDensity
    have hm : Continuous (fun t : ℝ => max (0 : ℝ) t) := continuous_const.max continuous_id
    have hlog : Continuous (fun t : ℝ => Real.log (1 + max (0 : ℝ) t)) :=
      (continuous_const.add hm).log (fun t => by dsimp; linarith [le_max_left (0 : ℝ) t])
    exact hlog.div (continuous_const.add hm) (fun t => by dsimp; linarith [le_max_left (0 : ℝ) t])
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hG : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have heq : (fun u : ℝ => profilePrimitive (max 0 u)) = fun u => G (max 0 u) := by
    ext u
    unfold profilePrimitive G g
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (le_max_left (0 : ℝ) u)] at ht
    rw [max_eq_right ht.1]
  rw [heq]
  exact hG.comp (continuous_const.max continuous_id)

lemma suzukiUpperFactor_continuousOn_five :
    ContinuousOn suzukiContinuousUpperFactor (Set.Icc (1005 / 1000 : ℝ) 5) := by
  have hcont : ContinuousOn (fun s : ℝ => suzukiLowerSieveAmplitude * rosserUpperProfile s)
      (Set.Icc (1005 / 1000 : ℝ) 5) := by
    unfold rosserUpperProfile
    refine ContinuousOn.const_mul ?_ _
    refine ContinuousOn.div ?_ continuousOn_id (fun s hs => by linarith [hs.1])
    exact continuousOn_const.add
      (continuous_profilePrimitive_max.comp (continuous_id.sub continuous_const)).continuousOn
  refine hcont.congr fun s hs => ?_
  exact suzukiUpperFactor_eq_rosserUpperProfile_five (by linarith [hs.1]) hs.2

lemma suzukiUpperFactor_uniformContinuousOn :
    UniformContinuousOn suzukiContinuousUpperFactor (Set.Icc (1005 / 1000 : ℝ) 5) :=
  isCompact_Icc.uniformContinuousOn_of_continuous suzukiUpperFactor_continuousOn_five

lemma suzukiUpperFactor_nonneg {s : ℝ} (hs : 1 < s) (hs' : s ≤ 5) :
    0 ≤ suzukiContinuousUpperFactor s := by
  rw [suzukiUpperFactor_eq_rosserUpperProfile_five hs hs']
  unfold rosserUpperProfile
  have hpp : 0 ≤ profilePrimitive (max 0 (s - 3)) := profilePrimitive_nonneg (le_max_left _ _)
  exact mul_nonneg suzukiLowerSieveAmplitude_pos.le (div_nonneg (by linarith) (by linarith))

lemma suzukiUpperFactor_bddAbove :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc (1005 / 1000 : ℝ) 5, suzukiContinuousUpperFactor s ≤ M := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn suzukiUpperFactor_continuousOn_five).bddAbove
  refine ⟨max 1 K, by positivity, fun s hs => (hK ⟨s, hs, rfl⟩).trans (le_max_right _ _)⟩

lemma suzukiLowerFactor_six_pos : 0 < suzukiContinuousLowerFactor 6 := by
  rw [suzukiLowerFactor_eq_rosserLowerProfile (by norm_num) (by norm_num)]
  refine mul_pos suzukiLowerSieveAmplitude_pos ?_
  unfold rosserLowerProfile
  have hlog : 0 < Real.log ((6 : ℝ) - 1) := Real.log_pos (by norm_num)
  have hi : 0 ≤ ∫ t in (0 : ℝ)..((6 : ℝ) - 4), profilePrimitive t / (3 + t) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    exact div_nonneg (profilePrimitive_nonneg ht.1) (by linarith [ht.1])
  exact div_pos (add_pos_of_pos_of_nonneg hlog hi) (by norm_num)

/-! ### 4. Mertens asymptotic for `allPrimesProdLt z = ∏_{p < z} (1 - 1/p)` -/

theorem allPrimesProdLt_asymptotic (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z₀ : ℕ, 3 ≤ Z₀ ∧ ∀ z : ℕ, Z₀ ≤ z →
      (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) ≤
        allPrimesProdLt z ∧
      allPrimesProdLt z ≤
        (1 + ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) := by
  obtain ⟨φ, hφ, hEq⟩ := GoldbachReflectedMertens.all_prime_mertens.exists_eq_mul
  have hsub1 : Tendsto (fun z : ℕ => ((z - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    refine eventually_atTop.mpr ⟨⌈max 0 B⌉₊ + 1, fun z hz => ?_⟩
    have h1 : (⌈max 0 B⌉₊ : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (show ⌈max 0 B⌉₊ ≤ z - 1 by omega)
    exact (le_max_right 0 B).trans ((Nat.le_ceil _).trans h1)
  have hlogRatio : Tendsto (fun z : ℕ => Real.log ((z - 1 : ℕ) : ℝ) / Real.log (z : ℝ))
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun z : ℕ => 1 - Real.log 2 / Real.log (z : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun z : ℕ => Real.log 2 / Real.log (z : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
      have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
      have hhalf : (z : ℝ) / 2 ≤ ((z - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]; linarith
      have hlogle := Real.log_le_log (by positivity : (0 : ℝ) < (z : ℝ) / 2) hhalf
      rw [Real.log_div (by linarith) (by norm_num)] at hlogle
      rw [le_div_iff₀ hlogz, sub_mul, one_mul, div_mul_cancel₀ _ hlogz.ne']
      exact hlogle
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
      have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
      have hzm1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < z - 1 by omega)
      have hle : ((z - 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast Nat.sub_le z 1
      exact (div_le_one hlogz).mpr (Real.log_le_log hzm1 hle)
  have hlogInv : Tendsto (fun z : ℕ => Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hlogRatio.inv₀ one_ne_zero
  have hprodTend : Tendsto (fun z : ℕ => φ ((z - 1 : ℕ) : ℝ) *
      (Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_one] using (hφ.comp hsub1).mul hlogInv
  have hclose : ∀ᶠ z : ℕ in atTop,
      |φ ((z - 1 : ℕ) : ℝ) * (Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ)) - 1| ≤ ρ := by
    have hm := (Metric.tendsto_atTop.mp hprodTend) ρ hρ
    obtain ⟨N, hN⟩ := hm
    refine eventually_atTop.mpr ⟨N, fun z hz => ?_⟩
    simpa only [Real.dist_eq] using (hN z hz).le
  have hEqNat : ∀ᶠ z : ℕ in atTop,
      allPrimesProdLt z = φ ((z - 1 : ℕ) : ℝ) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log ((z - 1 : ℕ) : ℝ)) := by
    filter_upwards [hsub1.eventually hEq, eventually_ge_atTop (3 : ℕ)] with z heq hz
    have hset : (Finset.range z).filter Nat.Prime =
        (Finset.Ioc 0 ⌊((z - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      rw [Nat.floor_natCast]
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hpz, hpr⟩; exact ⟨⟨hpr.pos, by omega⟩, hpr⟩
      · rintro ⟨⟨_, hpz⟩, hpr⟩; exact ⟨by omega, hpr⟩
    unfold allPrimesProdLt
    rw [hset]
    exact heq
  have hAll : ∀ᶠ z : ℕ in atTop,
      3 ≤ z ∧
      (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) ≤
        allPrimesProdLt z ∧
      allPrimesProdLt z ≤
        (1 + ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hEqNat, hclose] with z hz heq hcl
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogzm1 : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z - 1 by omega))
    have hrewrite : allPrimesProdLt z =
        (φ ((z - 1 : ℕ) : ℝ) * (Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ))) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) := by
      rw [heq]; field_simp [hlogz.ne', hlogzm1.ne']
    have hbase : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) := by positivity
    have habs := abs_le.mp hcl
    rw [hrewrite]
    exact ⟨hz,
      mul_le_mul_of_nonneg_right (by linarith [habs.1]) hbase,
      mul_le_mul_of_nonneg_right (by linarith [habs.2]) hbase⟩
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp hAll
  exact ⟨Z₀, (hZ₀ Z₀ le_rfl).1, fun z hz => (hZ₀ z hz).2⟩

end

end IwaniecLaborde
