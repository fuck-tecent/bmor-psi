import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveDensity
import Conjectures.Legendre.RichertWeightFloor.SieveWindow
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveSmall
import Conjectures.Legendre.RichertWeightFloor.SharpTransfer

section LeafDensityPart

open Finset Filter IwaniecLaborde Dyadic2k.RI
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve

noncomputable section

-- The Iwaniec–Laborde upper-density argument with a fixed arbitrary sieve parameter.

theorem leaf_odd_upper_density {s η : ℝ} (hs1 : 1 < s) (hη : 0 < η) :
    ∀ᶠ D : ℕ in Filter.atTop,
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
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hdecay : Tendsto (fun x : ℝ => (Real.log x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  let H := jr1965Section13HatLayers
  let M : ℝ := C * Real.exp (Real.sqrt K) * ((2 : ℝ) ^ s * |s * H.Tplus s|)
  have hMnn : 0 ≤ M := by dsimp [M]; positivity
  have hsmallR : ∀ᶠ x : ℝ in atTop, M * (Real.log x) ^ (-(1 / 2 : ℝ)) < η := by
    have hmul : Tendsto (fun x : ℝ => M * (Real.log x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => M) atTop (𝓝 M)).mul hdecay)
    exact (tendsto_order.1 hmul).2 η hη
  have hlargeLogR : ∀ᶠ x : ℝ in atTop, s ^ (16 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (s ^ (16 : ℝ)))
  filter_upwards [ht.eventually hsmallR, ht.eventually hlargeLogR, ht.eventually_ge_atTop Dσ,
    eventually_ge_atTop (2 : ℕ)] with D hsmallD hlogD hDσ hD₂
  intro P hp hcut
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
    (hσ _ hDσ) hz2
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
  have hEnv : errorEnvelope H N (D : ℝ) 16 s ≤ (2 : ℝ) ^ s * |s * H.Tplus s| := by
    have hDs := Real.log_pos hDR
    have hratio : s ^ (16 : ℝ) / Real.log (D : ℝ) ≤ 1 := (div_le_one hDs).mpr hlogD
    have hperturb : (1 + s ^ (16 : ℝ) / Real.log (D : ℝ)) ^ s ≤ (2 : ℝ) ^ s := by
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [errorEnvelope_odd hNodd, mul_assoc]
    exact mul_le_mul hperturb (le_abs_self _) (by
      exact mul_nonneg (by linarith) (jr1965Section13HatSourceContract.toSection13HatContract.positive
        .plus s (by linarith)).le) (by positivity)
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

end
end LegendreFloor.Sieve

end LeafDensityPart

section LeafWeightsPart

open Finset IwaniecLaborde Dyadic2k.RI

namespace LegendreFloor.Sieve

noncomputable section

def leafOddPrimes (z : ℕ) : Finset ℕ := largeOddPrimes 1 z

def leafWeight (z D : ℕ) (upper : Bool) : AF :=
  evenFilter * rosserArithmeticWeight (leafOddPrimes z) D upper

private theorem leafOddPrimes_empty : oddPrimesUpTo 1 = ∅ := by decide

private theorem leafOddPrimes_partition {z : ℕ} (hz : 3 ≤ z) :
    ({2} : Finset ℕ) ∪ leafOddPrimes z = (Finset.range z).filter Nat.Prime := by
  simpa only [leafOddPrimes, leafOddPrimes_empty, empty_union] using
    prime_partition_union (z₀ := 1) hz (by omega)

theorem leafOddPrimes_product {z : ℕ} (hz : 3 ≤ z) :
    (1 / 2 : ℝ) * natDivDensityProduct (leafOddPrimes z) = allPrimesProdLt z := by
  rw [← allPrimesProdLt_eq_split (z₀ := 1) hz (by omega), leafOddPrimes_empty,
    show natDivDensityProduct ∅ = 1 by simp [natDivDensityProduct], one_mul]
  rfl

theorem leafOddPrimes_facts {z p : ℕ} (hp : p ∈ leafOddPrimes z) :
    p.Prime ∧ Odd p ∧ 2 < p ∧ p < z :=
  let h := largeOddPrimes_mem hp
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem leafOddWeight_support {z D : ℕ} {upper : Bool} : ∀ d, D < d →
    rosserArithmeticWeight (leafOddPrimes z) D upper d = 0 := by
  intro d hd
  by_contra hne
  have := (rosserArithmeticWeight_support _ _ _
    (fun _ hp => ⟨(leafOddPrimes_facts hp).1, (leafOddPrimes_facts hp).2.1⟩) hne).2.2.1
  omega

theorem leafWeight_support {z D d : ℕ} {upper : Bool} (hd : leafWeight z D upper d ≠ 0) : d ≤ 2 * D :=
  le_of_not_gt fun h => hd (convolution_support_le le_rfl evenFilter_support leafOddWeight_support d h)

theorem leafWeight_divBound (z D : ℕ) (upper : Bool) : DivBound (leafWeight z D upper) 1 := by
  exact convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun d => by simpa using evenFilter_abs_le_one d)
    (fun d => by simpa using rosserArithmeticWeight_abs_le_one (leafOddPrimes z) D upper d)

theorem leafWeight_mass {z D N : ℕ} (hD : 2 * D ≤ N) (upper : Bool) :
    natDivMass N (leafWeight z D upper) =
      (1 / 2 : ℝ) * natDivMass D (rosserArithmeticWeight (leafOddPrimes z) D upper) := by
  unfold leafWeight
  rw [natDivMass_convolution hD evenFilter_support leafOddWeight_support, evenFilter_natDivMass le_rfl]

private theorem leafWeight_indicator_mul (P Q : Finset ℕ) (m : ℕ) :
    sieveSetIndicator P m * sieveSetIndicator Q m = sieveSetIndicator (P ∪ Q) m := by
  classical
  have he : (∀ p ∈ P ∪ Q, ¬ p ∣ m) ↔ (∀ p ∈ P, ¬ p ∣ m) ∧ (∀ p ∈ Q, ¬ p ∣ m) := by
    simp only [Finset.mem_union, or_imp, forall_and]
  unfold sieveSetIndicator
  by_cases hP : ∀ p ∈ P, ¬ p ∣ m <;> by_cases hQ : ∀ p ∈ Q, ¬ p ∣ m
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hP, hQ⟩), one_mul]
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right (fun h => hQ (he.mp h).2), mul_zero]
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right (fun h => hP (he.mp h).1), zero_mul]
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (fun h => hP (he.mp h).1), zero_mul]

/-- Exact removal of two preserves the Rosser upper and lower pointwise inequalities. -/
theorem leafWeight_pointwise {z D m : ℕ} (hz : 3 ≤ z) (hzD : z ≤ D) (hm : m ≠ 0) :
    divisorSum (leafWeight z D false) m ≤
      (if m.Coprime (IwaniecLaborde.primorial z) then 1 else 0 : ℝ) ∧
    (if m.Coprime (IwaniecLaborde.primorial z) then 1 else 0 : ℝ) ≤
      divisorSum (leafWeight z D true) m := by
  let P := leafOddPrimes z
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(leafOddPrimes_facts hp).1, (leafOddPrimes_facts hp).2.1⟩
  have hdisj : Disjoint ({2} : Finset ℕ) P := by
    rw [Finset.disjoint_singleton_left]
    exact fun hp => (by decide : ¬ Odd (2 : ℕ)) (hP 2 hp).2
  have hcop (upper : Bool) : ∀ a b : ℕ, evenFilter a ≠ 0 →
      rosserArithmeticWeight P D upper b ≠ 0 → a.Coprime b := fun _ _ ha hb =>
    coprime_of_disjoint_prime_support hdisj evenFilter_primeSupport
      (fun _ hd => (rosserArithmeticWeight_support P D upper hP hd).2.2.2) ha hb
  have hnn : 0 ≤ sieveSetIndicator ({2} : Finset ℕ) m := by
    unfold sieveSetIndicator
    split_ifs <;> norm_num
  have h := rosser_divisor_sum_sandwich P D hm (fun p hp => (hP p hp).1)
    (fun _ hp => (leafOddPrimes_facts hp).2.2.2.trans_le hzD) (by omega : 2 ≤ D)
  rw [← sieveSetIndicator_range_primes_eq_coprime, ← leafOddPrimes_partition hz,
    ← leafWeight_indicator_mul]
  constructor
  · rw [leafWeight, divisorSum_convolution_of_coprime (hcop false) hm, evenFilter_divisorSum hm]
    exact mul_le_mul_of_nonneg_left h.1 hnn
  · rw [leafWeight, divisorSum_convolution_of_coprime (hcop true) hm, evenFilter_divisorSum hm]
    exact mul_le_mul_of_nonneg_left h.2 hnn

end
end LegendreFloor.Sieve

end LeafWeightsPart

section LeafGrowthPart

open Filter IwaniecLaborde
open scoped Topology

namespace LegendreFloor.Sieve

noncomputable section

def leafCutoff (a : ℝ) (n : ℕ) : ℕ := ⌈X n ^ a⌉₊

theorem leafCutoff_atTop {a : ℝ} (ha : 0 < a) : Tendsto (leafCutoff a) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have h := (tendsto_rpow_atTop ha).comp X_tendsto
  filter_upwards [h.eventually_ge_atTop (N : ℝ)] with n hn
  simpa only [Nat.ceil_natCast, leafCutoff, Function.comp_apply] using Nat.ceil_mono hn

private theorem leafLogRatio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.log (leafCutoff a n : ℝ) / L n) atTop (𝓝 a) := by
  have hLog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp X_tendsto
  have hsmall : Tendsto (fun n : ℕ => Real.log 2 / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hLog
  have hup : Tendsto (fun n : ℕ => a + Real.log 2 / L n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [X_tendsto.eventually_gt_atTop (1 : ℝ)] with n hx
    have hx0 := zero_lt_one.trans hx
    have hL : 0 < L n := Real.log_pos hx
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 a) (Nat.le_ceil (X n ^ a))
    rw [Real.log_rpow hx0] at h
    exact (le_div_iff₀ hL).mpr h
  · filter_upwards [X_tendsto.eventually_gt_atTop (1 : ℝ),
      (leafCutoff_atTop ha).eventually_ge_atTop (2 : ℕ)] with n hx hz
    have hx0 := zero_lt_one.trans hx
    have hL : 0 < L n := Real.log_pos hx
    have hz0 : (0 : ℝ) < (leafCutoff a n : ℝ) := by exact_mod_cast (show 0 < leafCutoff a n by omega)
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le a)
    have hpow := Real.one_le_rpow hx.le ha.le
    have h2 : (leafCutoff a n : ℝ) ≤ 2 * X n ^ a := by unfold leafCutoff; linarith
    have hu := Real.log_le_log hz0 h2
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 a).ne', Real.log_rpow hx0] at hu
    rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
    exact hu.trans_eq (add_comm _ _)

private theorem leafMertens_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.log (leafCutoff a n : ℝ) * allPrimesProdLt (leafCutoff a n)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0 < E := Real.exp_pos _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let ρ := ε / (2 * E)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  obtain ⟨Z, hZ, hM⟩ := allPrimesProdLt_asymptotic ρ hρ
  filter_upwards [(leafCutoff_atTop ha).eventually_ge_atTop Z] with n hn
  let z := leafCutoff a n
  have hz3 : 3 ≤ z := hZ.trans hn
  have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have heq : Real.log (z : ℝ) * (E / Real.log (z : ℝ)) = E := by field_simp
  have hLo := mul_le_mul_of_nonneg_left (hM z hn).1 hzlog.le
  have hHi := mul_le_mul_of_nonneg_left (hM z hn).2 hzlog.le
  change _ * ((1 - ρ) * (E / Real.log (z : ℝ))) ≤ _ at hLo
  change _ ≤ _ * ((1 + ρ) * (E / Real.log (z : ℝ))) at hHi
  rw [mul_left_comm, heq] at hLo
  rw [mul_left_comm (Real.log (z : ℝ)), heq] at hHi
  have hε' : ρ * E = ε / 2 := by
    dsimp [ρ]
    field_simp
  rw [Real.dist_eq, abs_lt]
  change -ε < Real.log (z : ℝ) * allPrimesProdLt z - E ∧ _
  constructor <;> nlinarith only [hLo, hHi, hε', hε]

theorem leafMertens {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => L n * allPrimesProdLt (leafCutoff a n)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / a)) := by
  have h := (leafMertens_log ha).div (leafLogRatio ha) ha.ne'
  apply h.congr'
  filter_upwards [X_tendsto.eventually_gt_atTop (1 : ℝ),
    (leafCutoff_atTop ha).eventually_ge_atTop (2 : ℕ)] with n hx hz
  have hL : 0 < L n := Real.log_pos hx
  have hZ : 0 < Real.log (leafCutoff a n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < leafCutoff a n by omega))
  change (Real.log (leafCutoff a n : ℝ) * allPrimesProdLt (leafCutoff a n)) /
    (Real.log (leafCutoff a n : ℝ) / L n) = L n * allPrimesProdLt (leafCutoff a n)
  field_simp

theorem leafLevel_eventually {a s R : ℝ} (ha : 0 < a) (hs : 1 < s) (hR : a * s < R) (hR1 : R ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let z := leafCutoff a n
      let D := leafCutoff (a * s) n
      1 < X n ∧ 3 ≤ z ∧ z ≤ D ∧ 2 * D ≤ edge n ∧ (2 * D : ℝ) ≤ X n ^ R ∧
      z ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have has : 0 < a * s := mul_pos ha hs0
  have hg := ((tendsto_rpow_atTop (sub_pos.mpr hR)).comp X_tendsto).eventually_ge_atTop (4 : ℝ)
  filter_upwards [X_tendsto.eventually_gt_atTop (1 : ℝ),
    (leafCutoff_atTop ha).eventually_ge_atTop (3 : ℕ), hg] with n hx hz hgap
  let x := X n
  let D := leafCutoff (a * s) n
  let z := leafCutoff a n
  have hx0 := zero_lt_one.trans hx
  have hDlo : x ^ (a * s) ≤ (D : ℝ) := Nat.le_ceil _
  have hDhi : (D : ℝ) ≤ 2 * x ^ (a * s) := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le (a * s))
    have hpow := Real.one_le_rpow hx.le has.le
    change (D : ℝ) < x ^ (a * s) + 1 at hceil
    linarith
  have h2D : 2 * (D : ℝ) ≤ x ^ R := by
    calc
      _ ≤ 4 * x ^ (a * s) := by linarith
      _ ≤ x ^ (R - a * s) * x ^ (a * s) :=
        mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]
  have hXe : x ≤ (edge n : ℝ) := by
    unfold x edge X
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hEr : 2 * D ≤ edge n := by
    exact_mod_cast (h2D.trans ((Real.rpow_le_self_of_one_le hx.le hR1).trans hXe))
  have hzD : z ≤ D := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx.le (by nlinarith))
  have hcut : z ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
    apply Nat.ceil_mono
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hDlo (by positivity : 0 ≤ 1 / s)
    rw [← Real.rpow_mul hx0.le, show a * s * (1 / s) = a by field_simp] at hp
    exact hp
  exact ⟨hx, hz, hzD, hEr, h2D, hcut⟩

theorem leafWeight_size {n D z : ℕ} {R : ℝ} {upper : Bool}
    (hx : 1 < X n) (hD : 2 * (D : ℝ) ≤ X n ^ R) :
    ∀ d, leafWeight z D upper d ≠ 0 → size n d ≤ R := by
  intro d hd
  have hd0 := index_ne_zero hd
  have hc : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast leafWeight_support hd
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have h := Real.log_le_log hdPos (hc.trans hD)
  rw [Real.log_rpow (zero_lt_one.trans hx)] at h
  exact (div_le_iff₀ (Real.log_pos hx)).mpr h

end
end LegendreFloor.Sieve

end LeafGrowthPart

section LeafProfilePart

open MeasureTheory Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve

noncomputable section

def leafUpperProfile (s : ℝ) : ℝ := s * jr1965F s / jr1965DelayConstant

def leafLowerProfile (s : ℝ) : ℝ := s * jr1965f s / jr1965DelayConstant

-- The delay recurrence argument is adapted from LpfBaselineAux.suzuki_factors_scale.

private theorem leaf_scaled_delay_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (c : ℝ) :
    (∫ t in a..b, 1 - c * g (t - 1)) = b - a - c * ∫ t in a..b, g (t - 1) := by
  have hi : IntervalIntegrable (fun t => g (t - 1)) volume a b := by
    apply (hg.comp (continuous_id.sub continuous_const).continuousOn ?_).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact show 0 < t - 1 by linarith [ht.1]
  rw [intervalIntegral.integral_sub continuousOn_const.intervalIntegrable (hi.const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp

private theorem leaf_suzuki_upper_factor_initial {s : ℝ} (hs : 1 < s) (hs3 : s ≤ 3) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude / s := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hs hs3
  unfold suzukiContinuousUpperFactor
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  linear_combination h

set_option maxHeartbeats 800000 in
private theorem leaf_suzuki_factors_scale :
    let c := suzukiLowerSieveAmplitude / jr1965DelayConstant
    (∀ s : ℝ, 1 < s → suzukiContinuousUpperFactor s = c * jr1965F s) ∧
    (∀ s : ℝ, 2 ≤ s → suzukiContinuousLowerFactor s = c * jr1965f s) := by
  let c := suzukiLowerSieveAmplitude / jr1965DelayConstant
  have hJ : jr1965DelayConstant ≠ 0 := by unfold jr1965DelayConstant; positivity
  have hA : c * jr1965DelayConstant = suzukiLowerSieveAmplitude :=
    div_mul_cancel₀ _ hJ
  have hstartF (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
      suzukiContinuousUpperFactor s = c * jr1965F s := by
    rw [leaf_suzuki_upper_factor_initial hs hs3, jr1965F_eq_of_le_three hs3]
    change suzukiLowerSieveAmplitude / s = c * (jr1965DelayConstant / s)
    rw [← mul_div_assoc, hA]
  have hstartf := suzukiProposition118SourceTMinus_at_two_eq_one jr1965Section13HatSourceContract
  have hsteps (n : ℕ) :
      (∀ s : ℝ, 1 < s → s ≤ (n : ℝ) + 2 → suzukiContinuousUpperFactor s = c * jr1965F s) ∧
      (∀ s : ℝ, 2 ≤ s → s ≤ (n : ℝ) + 2 → suzukiContinuousLowerFactor s = c * jr1965f s) := by
    induction n with
    | zero =>
      constructor
      · intro s hs hsn
        exact hstartF s hs (by norm_num at hsn; linarith)
      · intro s hs hsn
        have he : s = 2 := by norm_num at hsn; linarith
        rw [he, suzukiContinuousLowerFactor, suzukiContinuousLowerTail, hstartf,
          jr1965f_initial le_rfl, sub_self, mul_zero]
    | succ n ih =>
      constructor
      · intro s hs hsn
        by_cases hs3 : s ≤ 3
        · exact hstartF s hs hs3
        have h3s : (3 : ℝ) ≤ s := (lt_of_not_ge hs3).le
        have hbound : s - 1 ≤ (n : ℝ) + 2 := by push_cast at hsn; linarith
        have hfun : (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTMinus (t - 1)) =
            ∫ t in (3 : ℝ)..s, 1 - c * jr1965f (t - 1) := by
          apply intervalIntegral.integral_congr_uIoo
          intro t ht
          rw [Set.uIoo_of_le h3s] at ht
          have h := ih.2 (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
          unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail at h
          linarith
        have hu := suzukiProposition118SourceTPlus_weighted_sub jr1965Section13HatSourceContract
          (x := (3 : ℝ)) (by norm_num) h3s
        rw [hfun, leaf_scaled_delay_integral continuousOn_jr1965f (by norm_num) h3s c] at hu
        have hj := jr1965F_integral_recurrence (v := (3 : ℝ)) (by norm_num) h3s
        have hb := hstartF 3 (by norm_num) le_rfl
        unfold suzukiContinuousUpperFactor at hb ⊢
        apply mul_left_cancel₀ (a := s) (show s ≠ 0 by linarith)
        linear_combination hu + 3 * hb - c * hj
      · intro s hs hsn
        have hbound : s - 1 ≤ (n : ℝ) + 2 := by push_cast at hsn; linarith
        have hfun : (∫ t in (2 : ℝ)..s, suzukiProposition118SourceTPlus (t - 1)) =
            ∫ t in (2 : ℝ)..s, -(1 - c * jr1965F (t - 1)) := by
          apply intervalIntegral.integral_congr_uIoo
          intro t ht
          rw [Set.uIoo_of_le hs] at ht
          have h := ih.1 (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
          unfold suzukiContinuousUpperFactor at h
          linarith
        have hd := suzukiProposition118SourceTMinus_weighted_sub jr1965Section13HatSourceContract
          (x := (2 : ℝ)) le_rfl hs
        rw [hfun, intervalIntegral.integral_neg,
          leaf_scaled_delay_integral continuousOn_jr1965F le_rfl hs c] at hd
        have hj := jr1965f_integral_recurrence (v := (2 : ℝ)) le_rfl hs
        rw [jr1965f_initial (u := (2 : ℝ)) le_rfl, mul_zero, zero_add] at hj
        unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
        apply mul_left_cancel₀ (a := s) (show s ≠ 0 by linarith)
        linear_combination -hd - 2 * hstartf - c * hj
  refine ⟨?_, ?_⟩ <;> intro s hs
  · obtain ⟨n, hn⟩ := exists_nat_gt s
    exact (hsteps n).1 s hs (by linarith)
  · obtain ⟨n, hn⟩ := exists_nat_gt s
    exact (hsteps n).2 s hs (by linarith)

theorem leaf_suzuki_canonical :
    (∀ s : ℝ, 1 < s → suzukiContinuousUpperFactor s = jr1965F s) ∧
    (∀ s : ℝ, 2 ≤ s → suzukiContinuousLowerFactor s = jr1965f s) := by
  obtain ⟨hF, hf⟩ := leaf_suzuki_factors_scale
  have hAmp : suzukiLowerSieveAmplitude = jr1965DelayConstant :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract
  have hpos : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  simpa only [hAmp, div_self hpos.ne', one_mul] using And.intro hF hf

theorem leafUpperProfile_initial {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) : leafUpperProfile s = 1 := by
  unfold leafUpperProfile
  rw [jr1965F_eq_of_le_three hs3]
  have hc : jr1965DelayConstant ≠ 0 := by unfold jr1965DelayConstant; positivity
  field_simp [jr1965DelayConstant]
  rfl

theorem leafLowerProfile_at_two : leafLowerProfile 2 = 0 := by
  simp [leafLowerProfile, jr1965f_initial (u := (2 : ℝ)) le_rfl]

end
end LegendreFloor.Sieve

end LeafProfilePart

section ProfileBasePart

open Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve
noncomputable section


/-- Main terms at logarithmic level D and sieving cutoff z. -/
def upperMain (D z : ℝ) : ℝ := 2 / D * leafUpperProfile (D / z)

def lowerMain (D z : ℝ) : ℝ := 2 / D * leafLowerProfile (D / z)

/-- The normalized upper/lower sieve gap. -/
def profileGap (s : ℝ) : ℝ := leafUpperProfile s - leafLowerProfile s

lemma profileConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity

end
end LegendreFloor.Sieve

end ProfileBasePart

section LeafPart

open Filter Finset Dyadic2k.RI IwaniecLaborde
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve

noncomputable section

private def leafNorm (a : ℝ) : ℝ := Real.exp (-Real.eulerMascheroniConstant) / a

private theorem leafNorm_pos {a : ℝ} (ha : 0 < a) : 0 < leafNorm a :=
  div_pos (Real.exp_pos _) ha

private theorem leaf_profile_mass {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (g : ℝ → ℝ) :
    2 / R * (R / a * g (R / a) / jr1965DelayConstant) = leafNorm a * g (R / a) := by
  have hE : 2 / jr1965DelayConstant = Real.exp (-Real.eulerMascheroniConstant) := by
    rw [jr1965DelayConstant, Real.exp_neg]
    field_simp
  have hJ : jr1965DelayConstant ≠ 0 := profileConstant_pos.ne'
  calc
    _ = (2 / jr1965DelayConstant) / a * g (R / a) := by field_simp
    _ = _ := by rw [hE, leafNorm]

private theorem leaf_parameter {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    {a R lo ε : ℝ} (ha : 0 < a) (hlo : 0 ≤ lo) (hRs : lo < R / a) (hε : 0 < ε) :
    ∃ s : ℝ, lo < s ∧ a * s < R ∧ |leafNorm a * g s - leafNorm a * g (R / a)| < ε := by
  have hRs0 : 0 < R / a := hlo.trans_lt hRs
  have hC := (hg.continuousAt (Ioi_mem_nhds hRs0)).const_mul (leafNorm a)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hC ε hε
  let t := min (δ / 2) ((R / a - lo) / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htLo : t ≤ (R / a - lo) / 2 := min_le_right _ _
  let s := R / a - t
  have hls : lo < s := by dsimp [s]; linarith
  have hsr : s < R / a := by dsimp [s]; linarith
  refine ⟨s, hls, ?_, ?_⟩
  · simpa only [mul_comm a s] using (lt_div_iff₀ ha).mp hsr
  · have hdist : dist s (R / a) < δ := by
      rw [Real.dist_eq, show s - R / a = - t by dsimp [s]; ring, abs_neg, abs_of_pos ht0]
      exact htδ
    simpa [Real.dist_eq] using hd hdist

/-- An upper Rosser leaf with fixed logarithmic cutoff and support, at every parameter above one. -/
theorem leaf_upper {a R ε : ℝ} (ha : 0 < a) (hs : 1 < R / a) (hR : R ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 → (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)
        ≤ divisorSum g m) ∧
      L n * natDivMass (edge n) g ≤ upperMain R a + ε := by
  have hR0 : 0 < R := by simpa only [zero_mul] using (lt_div_iff₀ ha).mp (zero_lt_one.trans hs)
  have hmain : upperMain R a = leafNorm a * jr1965F (R / a) := leaf_profile_mass ha hR0 _
  obtain ⟨s, hs1, hsR, hclose⟩ :=
    leaf_parameter continuousOn_jr1965F ha (by norm_num : (0 : ℝ) ≤ 1) hs (show 0 < ε / 2 by positivity)
  let η := ε / (4 * leafNorm a)
  have hc := leafNorm_pos ha
  have hη : 0 < η := by dsimp [η]; positivity
  have heq : leafNorm a * η = ε / 4 := by dsimp [η]; field_simp
  have hmargin : leafNorm a * (jr1965F s + η) < upperMain R a + ε := by
    rw [hmain]
    linarith only [(abs_lt.mp hclose).2, heq, hε]
  have hT := (leafMertens ha).mul_const (jr1965F s + η)
  have hMass := hT.eventually (eventually_lt_nhds hmargin)
  have hsD : 0 < a * s := mul_pos ha (zero_lt_one.trans hs1)
  have hd := (leafCutoff_atTop hsD).eventually (leaf_odd_upper_density hs1 hη)
  filter_upwards [leafLevel_eventually ha hs1 hsR hR, hd, hMass] with n hgeom hd hMass
  let z := leafCutoff a n
  let D := leafCutoff (a * s) n
  let g := leafWeight z D true
  obtain ⟨hx, hz, hzD, hDedge, hDX, hroot⟩ := hgeom
  refine ⟨g, leafWeight_divBound _ _ _, leafWeight_size hx hDX,
    fun m hm => (leafWeight_pointwise hz hzD hm).2, ?_⟩
  have hdensity := hd (leafOddPrimes z)
    (fun _ hp => ⟨(leafOddPrimes_facts hp).1, (leafOddPrimes_facts hp).2.2.1⟩)
    (fun _ hp => (leafOddPrimes_facts hp).2.2.2.trans_le hroot)
  rw [leaf_suzuki_canonical.1 s hs1] at hdensity
  have hL : 0 ≤ L n := Real.log_nonneg hx.le
  calc
    _ = (L n * (1 / 2)) * natDivMass D (rosserArithmeticWeight (leafOddPrimes z) D true) := by
      rw [leafWeight_mass hDedge true, mul_assoc]
    _ ≤ (L n * (1 / 2)) * (natDivDensityProduct (leafOddPrimes z) * (jr1965F s + η)) :=
      mul_le_mul_of_nonneg_left hdensity (by positivity)
    _ = (L n * allPrimesProdLt z) * (jr1965F s + η) := by
      rw [← leafOddPrimes_product hz]
      ring
    _ ≤ _ := hMass.le

/-- A lower Rosser leaf with fixed logarithmic cutoff and support, including parameter two. -/
theorem leaf_lower {a R ε : ℝ} (ha : 0 < a) (hs : 2 ≤ R / a) (hR : R ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 → divisorSum g m ≤
        (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)) ∧
      lowerMain R a - ε ≤ L n * natDivMass (edge n) g := by
  have hR0 : 0 < R := by simpa only [zero_mul] using (lt_div_iff₀ ha).mp (by linarith : 0 < R / a)
  rcases eq_or_lt_of_le hs with heq | hs
  · filter_upwards with n
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · intro d
      simp
    · intro d hd
      simp at hd
    · intro m _
      simp only [divisorSum, zero_apply, sum_const_zero]
      split_ifs <;> norm_num
    · unfold lowerMain natDivMass
      rw [← heq, leafLowerProfile_at_two]
      simp [hε.le]
  have hmain : lowerMain R a = leafNorm a * jr1965f (R / a) := leaf_profile_mass ha hR0 _
  obtain ⟨s, hs2, hsR, hclose⟩ :=
    leaf_parameter continuousOn_jr1965f ha (by norm_num : (0 : ℝ) ≤ 2) hs (show 0 < ε / 2 by positivity)
  have hs1 : 1 < s := by linarith
  let η := ε / (4 * leafNorm a)
  have hc := leafNorm_pos ha
  have hη : 0 < η := by dsimp [η]; positivity
  have heq : leafNorm a * η = ε / 4 := by dsimp [η]; field_simp
  have hmargin : lowerMain R a - ε < leafNorm a * (jr1965f s - η) := by
    rw [hmain]
    linarith only [(abs_lt.mp hclose).1, heq, hε]
  have hT := (leafMertens ha).mul_const (jr1965f s - η)
  have hMass := hT.eventually (eventually_gt_nhds hmargin)
  have hsD : 0 < a * s := mul_pos ha (zero_lt_one.trans hs1)
  have hd := (leafCutoff_atTop hsD).eventually (natDiv_rosser_lower_density hs2.le hη)
  filter_upwards [leafLevel_eventually ha hs1 hsR hR, hd, hMass] with n hgeom hd hMass
  let z := leafCutoff a n
  let D := leafCutoff (a * s) n
  let g := leafWeight z D false
  obtain ⟨hx, hz, hzD, hDedge, hDX, hroot⟩ := hgeom
  refine ⟨g, leafWeight_divBound _ _ _, leafWeight_size hx hDX,
    fun m hm => (leafWeight_pointwise hz hzD hm).1, ?_⟩
  have hdensity := hd (leafOddPrimes z)
    (fun _ hp => ⟨(leafOddPrimes_facts hp).1, (leafOddPrimes_facts hp).2.2.1⟩)
    (fun _ hp => (leafOddPrimes_facts hp).2.2.2.trans_le hroot)
  rw [leaf_suzuki_canonical.2 s hs2.le] at hdensity
  have hL : 0 ≤ L n := Real.log_nonneg hx.le
  calc
    _ ≤ (L n * allPrimesProdLt z) * (jr1965f s - η) := hMass.le
    _ = (L n * (1 / 2)) * (natDivDensityProduct (leafOddPrimes z) * (jr1965f s - η)) := by
      rw [← leafOddPrimes_product hz]
      ring
    _ ≤ (L n * (1 / 2)) * natDivMass D (rosserArithmeticWeight (leafOddPrimes z) D false) :=
      mul_le_mul_of_nonneg_left hdensity (by positivity)
    _ = _ := by rw [leafWeight_mass hDedge false, mul_assoc]

end
end LegendreFloor.Sieve

end LeafPart

section ProfileBuchstabPart

open Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve
noncomputable section


private theorem main_continuousAt {α : Type*} [TopologicalSpace α]
    {D z : α → ℝ} {a : α} (hD : ContinuousAt D a) (hz : ContinuousAt z a)
    (hD0 : 0 < D a) (hz0 : 0 < z a) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ioi 0)) :
    ContinuousAt (fun x => 2 / D x *
      (D x / z x * F (D x / z x) / jr1965DelayConstant)) a := by
  have hc := hD.div hz hz0.ne'
  have hf := hF.continuousAt (isOpen_Ioi.mem_nhds (div_pos hD0 hz0))
  exact (continuousAt_const.div hD hD0.ne').mul
    ((hc.mul (hf.comp (f := fun x => D x / z x) hc)).div_const jr1965DelayConstant)

theorem upperMain_continuousAt {α : Type*} [TopologicalSpace α]
    {D z : α → ℝ} {a : α} (hD : ContinuousAt D a) (hz : ContinuousAt z a)
    (hD0 : 0 < D a) (hz0 : 0 < z a) :
    ContinuousAt (fun x => upperMain (D x) (z x)) a :=
  main_continuousAt hD hz hD0 hz0 continuousOn_jr1965F

theorem upperMain_continuousOn {D : ℝ} (hD : 0 < D) :
    ContinuousOn (upperMain D) (Ioi 0) :=
  fun _ hx => (upperMain_continuousAt continuousAt_const continuousAt_id hD hx).continuousWithinAt

theorem upperMain_eq {D z : ℝ} (hD : 0 < D) (hz : 0 < z) :
    upperMain D z = 2 / z * (jr1965F (D / z) / jr1965DelayConstant) := by
  unfold upperMain leafUpperProfile
  field_simp

theorem lowerMain_continuousAt {α : Type*} [TopologicalSpace α]
    {D z : α → ℝ} {a : α} (hD : ContinuousAt D a) (hz : ContinuousAt z a)
    (hD0 : 0 < D a) (hz0 : 0 < z a) :
    ContinuousAt (fun x => lowerMain (D x) (z x)) a :=
  main_continuousAt hD hz hD0 hz0 continuousOn_jr1965f

theorem lowerMain_continuousOn {D : ℝ} (hD : 0 < D) :
    ContinuousOn (lowerMain D) (Ioi 0) :=
  fun _ hx => (lowerMain_continuousAt continuousAt_const continuousAt_id hD hx).continuousWithinAt

theorem lowerMain_eq {D z : ℝ} (hD : 0 < D) (hz : 0 < z) :
    lowerMain D z = 2 / z * (jr1965f (D / z) / jr1965DelayConstant) := by
  unfold lowerMain leafLowerProfile
  field_simp

/-- The derivative in the sifting limit. The two profiles exchange roles. -/
private theorem hasDerivAt_main {D z : ℝ} (hz : 0 < z) (h : 2 * z < D)
    {F f : ℝ → ℝ}
    (hF : ∀ {s : ℝ}, 2 < s → HasDerivAt (fun u => u * F u) (f (s-1)) s) :
    HasDerivAt (fun t : ℝ => 2 / D * (D / t * F (D / t) / jr1965DelayConstant))
      (-(2 / (D - z) * ((D - z) / z * f ((D - z) / z) / jr1965DelayConstant) / z)) z := by
  have hD : 0 < D := by linarith
  have hDz : 0 < D - z := by linarith
  have hs : 2 < D / z := (lt_div_iff₀ hz).mpr h
  have hd := (hasDerivAt_const z D).div (hasDerivAt_id' z) hz.ne'
  have h₀ := (((hF hs).comp z hd).div_const jr1965DelayConstant).const_mul (2 / D)
  convert h₀ using 1
  · rfl
  rw [show (D - z) / z = D / z - 1 by field_simp]
  field_simp
  ring

theorem upperMain_hasDerivAt {D z : ℝ} (hz : 0 < z) (h : 2 * z < D) :
    HasDerivAt (upperMain D) (-(lowerMain (D - z) z / z)) z :=
  hasDerivAt_main hz h (F := jr1965F) (f := jr1965f) (fun hs => hasDerivAt_mul_jr1965F hs)

theorem upperMain_integrand_continuousOn {D a z : ℝ} (ha : 0 < a) (hz : z < D) :
    ContinuousOn (fun t => upperMain (D - t) t / t) (Icc a z) := by
  intro t ht
  have ht₀ := ha.trans_le ht.1
  have hd : 0 < D - t := sub_pos.mpr (ht.2.trans_lt hz)
  exact ((upperMain_continuousAt (continuousAt_const.sub continuousAt_id)
    continuousAt_id hd ht₀).div continuousAt_id ht₀.ne').continuousWithinAt

theorem lowerMain_hasDerivAt {D z : ℝ} (hz : 0 < z) (h : 2 * z < D) :
    HasDerivAt (lowerMain D) (-(upperMain (D - z) z / z)) z :=
  hasDerivAt_main hz h (F := jr1965f) (f := jr1965F) (fun hs => hasDerivAt_mul_jr1965f hs)

theorem lowerMain_integrand_continuousOn {D a z : ℝ} (ha : 0 < a) (hz : z < D) :
    ContinuousOn (fun t => lowerMain (D - t) t / t) (Icc a z) := by
  intro t ht
  have ht₀ := ha.trans_le ht.1
  have hd : 0 < D - t := sub_pos.mpr (ht.2.trans_lt hz)
  exact ((lowerMain_continuousAt (continuousAt_const.sub continuousAt_id)
    continuousAt_id hd ht₀).div continuousAt_id ht₀.ne').continuousWithinAt

theorem upperMain_buchstab {D a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D) :
    upperMain D z = upperMain D a - ∫ t in a..z, lowerMain (D-t) t / t := by
  have hc : ContinuousOn (upperMain D) (Icc a z) :=
    (upperMain_continuousOn (by linarith : 0 < D)).mono (fun _ ht => ha.trans_le ht.1)
  have hi := (lowerMain_integrand_continuousOn ha (by linarith : z < D)).intervalIntegrable_of_Icc
    haz (μ := volume)
  have hder : ∀ t ∈ Ioo a z, HasDerivAt (fun u => -upperMain D u)
      (lowerMain (D - t) t / t) t := by
    intro t ht
    have h := (upperMain_hasDerivAt (ha.trans ht.1) (by linarith [ht.2] : 2*t < D)).neg
    rw [neg_neg] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haz hc.neg hder hi
  change (∫ t in a..z, lowerMain (D-t) t / t) = -upperMain D z - -upperMain D a at h
  linarith only [h]

theorem lowerMain_buchstab {D a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D) :
    lowerMain D z = lowerMain D a - ∫ t in a..z, upperMain (D-t) t / t := by
  have hc : ContinuousOn (lowerMain D) (Icc a z) :=
    (lowerMain_continuousOn (by linarith : 0 < D)).mono (fun _ ht => ha.trans_le ht.1)
  have hi := (upperMain_integrand_continuousOn ha (by linarith : z < D)).intervalIntegrable_of_Icc
    haz (μ := volume)
  have hder : ∀ t ∈ Ioo a z, HasDerivAt (fun u => -lowerMain D u)
      (upperMain (D - t) t / t) t := by
    intro t ht
    have h := (lowerMain_hasDerivAt (ha.trans ht.1) (by linarith [ht.2] : 2*t < D)).neg
    rw [neg_neg] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haz hc.neg hder hi
  change (∫ t in a..z, upperMain (D-t) t / t) = -lowerMain D z - -lowerMain D a at h
  linarith only [h]


end
end LegendreFloor.Sieve

end ProfileBuchstabPart
