import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafRosser
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealAll
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

/-!
SPDX-License-Identifier: Apache-2.0
At a prime square the strict Rosser conditions do not jump.
The support consists of squarefree integers and every tested initial segment
contains the cube of the terminal prime.
-/

noncomputable section
namespace WuChen.Leaf
open Finset Filter WangSieve Dyadic2k.RI

private theorem prefix_ne {p q : ℕ} (s : Finset ℕ) (hp : p ∈ s)
    (hpr : p.Prime) (hq : q.Prime) :
    (s.filter (fun r => p ≤ r)).prod id * p ^ 2 ≠ q ^ 2 := by
  intro h
  have hdiv : p ∣ q ^ 2 := by
    rw [← h, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have he := (Nat.prime_dvd_prime_iff_eq hpr hq).mp (hpr.dvd_of_dvd_pow hdiv)
  subst q
  have hf : p ∣ (s.filter (fun r => p ≤ r)).prod id :=
    dvd_prod_of_mem id (mem_filter.mpr ⟨hp, le_rfl⟩)
  have hu : (s.filter (fun r => p ≤ r)).prod id = 1 :=
    mul_right_cancel₀ (pow_ne_zero 2 hpr.ne_zero) (h.trans (one_mul _).symm)
  exact hpr.not_dvd_one (hu ▸ hf)

private theorem square_weight {q : ℕ} (hq : q.Prime)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (t : Bool) :
    rosserArithmeticWeight P (q^2 + 1) t = rosserArithmeticWeight P (q^2) t := by
  classical
  have hs : Squarefree (∏ p ∈ P, p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at h
  ext n
  have hcut (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.primeFactors.filter (fun r => p ≤ r)).prod id * p ^ 2 < q^2 + 1 ↔
      (n.primeFactors.filter (fun r => p ≤ r)).prod id * p ^ 2 < q^2 := by
    have := prefix_ne _ hp (Nat.prime_of_mem_primeFactors hp) hq
    omega
  have hlo : LowerRosserAdmissibleSet (q^2 + 1) n.primeFactors ↔
      LowerRosserAdmissibleSet (q^2) n.primeFactors :=
    ⟨fun h p hp he => (hcut p hp).mp (h p hp he), fun h p hp he => (hcut p hp).mpr (h p hp he)⟩
  have hup : UpperRosserAdmissibleSet (q^2 + 1) n.primeFactors ↔
      UpperRosserAdmissibleSet (q^2) n.primeFactors :=
    ⟨fun h p hp he => (hcut p hp).mp (h p hp he), fun h p hp he => (hcut p hp).mpr (h p hp he)⟩
  have hi : rosserPermitted P (q^2 + 1) t n ↔ rosserPermitted P (q^2) t n := by
    unfold rosserPermitted
    rw [hlo, hup]
    refine and_congr_right fun hn => and_congr ?_ Iff.rfl
    have hne : n ≠ q^2 := by
      intro h
      have hh := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hn).1 hs
      rw [Nat.squarefree_iff_prime_squarefree] at hh
      exact hh q hq (by rw [h, sq])
    omega
  change mainRosser P (q^2+1) t n = mainRosser P (q^2) t n
  simp only [rosser_signed_indicator, hi]

theorem half_cut {z η : ℝ} (N : ℕ) :
    ∃ D : ℕ, ⌊(N:ℝ)^(2*z)⌋₊ ≤ D ∧
      (∀ p ∈ band η z N, p < ⌈(D:ℝ)^(1/2:ℝ)⌉₊) ∧
      ∀ t : Bool, oddTotientMass D (rosserArithmeticWeight (band η z N) D t) =
        oddTotientMass ⌊(N:ℝ)^(2*z)⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^(2*z)⌋₊ t) := by
  let L := ⌊(N:ℝ)^(2*z)⌋₊
  have hb (p : ℕ) (hp : p ∈ band η z N) : p^2 ≤ L := by
    apply Nat.le_floor
    rw [Nat.cast_pow, mul_comm (2:ℝ) z, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg p) (band_mem.mp hp).2.2.2.2 _
  have hcut {D p : ℕ} (h : p^2 < D) : p < ⌈(D:ℝ)^(1/2:ℝ)⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt (by exact_mod_cast h)
  by_cases h : ∃ q ∈ band η z N, q^2 = L
  · obtain ⟨q,hq,hL⟩ := h
    refine ⟨L+1, Nat.le_succ _, fun p hp => hcut (Nat.lt_succ_of_le (hb p hp)), ?_⟩
    intro t
    have hwt : rosserArithmeticWeight (band η z N) (L+1) t =
        rosserArithmeticWeight (band η z N) L t := by
      rw [← hL]
      exact square_weight (band_info hq).1 (fun _ hp => band_info hp) t
    rw [hwt]
    exact oddMass_extend (Nat.le_succ L) (rosser_support (fun _ hp => band_info hp) le_rfl)
  · exact ⟨L, le_rfl, fun p hp => hcut ((hb p hp).lt_of_ne (fun he => h ⟨p,hp,he⟩)), fun _ => rfl⟩

end WuChen.Leaf
end

/-!
SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise/MainTerm.lean and Density.lean
at revision c6a5a42cd0b842eec733443a0beacaa839792dba.
Use continuity from the left to handle the integer level for both signs.
-/

noncomputable section
namespace WuChen.Leaf

open Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Topology

private theorem approach {t e : ℝ} (ht : 2 < t) (he : 0 < e) :
    ∃ s : ℝ, 2 < s ∧ s < t ∧
      suzukiContinuousLowerFactor t - e ≤ suzukiContinuousLowerFactor s - e/2 ∧
      suzukiContinuousUpperFactor s + e/2 ≤ suzukiContinuousUpperFactor t + e := by
  have hl : ContinuousAt suzukiContinuousLowerFactor t :=
    Ideal.lower_continuous.continuousAt (Ici_mem_nhds ht)
  have hu : ContinuousAt Ideal.upper t :=
    Ideal.upper_continuous.continuousAt (Ioi_mem_nhds (by linarith : 0 < t))
  have he' := half_pos he
  have ha := hl.eventually (lt_mem_nhds (sub_lt_self _ he'))
  have hb := hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ he'))
  have h : ∀ᶠ s in 𝓝[<] t, 2 < s ∧ s < t ∧
      suzukiContinuousLowerFactor t - e/2 < suzukiContinuousLowerFactor s ∧
      Ideal.upper s < Ideal.upper t + e/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),
      self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
      hb.filter_mono nhdsWithin_le_nhds] with s hs hs' hl' hu'
    exact ⟨hs, hs', hl', hu'⟩
  obtain ⟨s,hs,hs',hl',hu'⟩ := h.exists
  rw [Ideal.upper_eq (by linarith : 1 < s), Ideal.upper_eq (by linarith : 1 < t)] at hu'
  exact ⟨s, hs, hs', by linarith only [hl'], by linarith only [hu']⟩

theorem rosser_bounds {d z e : ℝ} (hz : 0 < z) (hd : 2*z ≤ d) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      rosserDensityProduct (band η z N) * (suzukiContinuousLowerFactor (d/z) - e) ≤
        oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false) ∧
      oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        rosserDensityProduct (band η z N) * (suzukiContinuousUpperFactor (d/z) + e) := by
  rcases hd.eq_or_lt with rfl | hlt
  · rw [mul_div_cancel_right₀ _ hz.ne']
    have hall := (rosser_lower_density (s := 2) le_rfl he).and
      (rosser_upper_density_wide (s := 2) (by norm_num) he)
    obtain ⟨D₀,h₀⟩ := eventually_atTop.mp hall
    filter_upwards [(floor_power_tendsto (by positivity : 0 < 2*z)).eventually_ge_atTop D₀]
      with N hN η
    obtain ⟨D,hD,hcut,hm⟩ := half_cut (z := z) (η := η) N
    obtain ⟨hL,hU⟩ := h₀ D (hN.trans hD)
    rw [← hm false, ← hm true]
    exact ⟨hL _ (fun _ h => band_gt h) hcut, hU _ (fun _ h => band_gt h) hcut⟩
  obtain ⟨s,hs,hs',hl,hu⟩ := approach ((lt_div_iff₀ hz).mpr hlt) he
  have hsd : z*s < d := by rw [mul_comm]; exact (lt_div_iff₀ hz).mp hs'
  have ht := floor_power_tendsto (by linarith : 0 < d)
  filter_upwards [band_cut hz.le (by linarith : 0 < s) hsd,
    ht.eventually (rosser_lower_density hs.le (half_pos he)),
    ht.eventually (rosser_upper_density_wide (by linarith : 3/2 ≤ s) (half_pos he))]
      with N hc hL hU η
  have hw := density_band_nonneg η z N
  exact ⟨(mul_le_mul_of_nonneg_left hl hw).trans (hL _ (fun _ h => band_gt h) (hc η)),
    (hU _ (fun _ h => band_gt h) (hc η)).trans (mul_le_mul_of_nonneg_left hu hw)⟩

def lowerRate (s e : ℝ) :=
  suzukiContinuousLowerFactor s - Real.exp e * e -
    (Real.exp e - 1 + e * Real.exp e) * (suzukiContinuousUpperFactor s + e)

def upperRate (s e : ℝ) :=
  Real.exp e * (suzukiContinuousUpperFactor s + e)

private theorem join {s V W e aL aU bL bU : ℝ} (hs : 2 ≤ s) (he : 0 < e)
    (hV : 0 ≤ V) (hW : 0 ≤ W)
    (haL : V * (1 - e * Real.exp e) ≤ aL) (haU : aU ≤ V * Real.exp e)
    (ha : V ≤ aU) (haLU : aL ≤ aU)
    (hbL : W * (suzukiContinuousLowerFactor s - e) ≤ bL)
    (hbU : bU ≤ W * (suzukiContinuousUpperFactor s + e)) :
    V * W * lowerRate s e ≤ aU * bL + (aL - aU) * bU ∧
    aU * bU ≤ V * W * upperRate s e := by
  have hl := Ideal.lower_nonneg hs
  have hu := Ideal.upper_pos (by linarith : 0 < s)
  rw [Ideal.upper_eq (by linarith : 1 < s)] at hu
  have h := presievedRosser_density_bounds hV hW hl (add_pos hu he).le
    haL haU ha haLU (bL := bL + W * e) (by linarith only [hbL]) hbU
  have hpay := mul_le_mul_of_nonneg_right haU (mul_nonneg hW he.le)
  refine ⟨?_, h.2⟩
  unfold lowerRate
  linarith only [h.1, hpay]

theorem joined {d z e : ℝ} (hz : 0 < z) (hd : 2*z ≤ d) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, η ≤ z →
      ∀ aL aU, SeedPair η e N aL aU → ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      rosserDensityProduct (primeSet z N) * lowerRate (d/z) e ≤
        oddTotientMass M (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) ∧
      oddTotientMass M (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        rosserDensityProduct (primeSet z N) * upperRate (d/z) e := by
  filter_upwards [rosser_bounds hz hd he, eventually_ge_atTop 1] with N hr hN η hη aL aU hseed M hM
  have hp : ∀ p ∈ band η z N, Nat.Prime p ∧ Odd p := fun _ h => band_info h
  let D := ⌊(N:ℝ)^d⌋₊
  have hq (t : Bool) : HasPrimeSupport (band η z N) (rosserArithmeticWeight (band η z N) D t) :=
    fun _ h => (rosserArithmeticWeight_support _ _ _ hp h).2.2.2
  have hmass := presievedRosser_totient_mass (band_disjoint η z N) aL aU
    (rosserArithmeticWeight (band η z N) D false) (rosserArithmeticWeight (band η z N) D true)
    hseed.lower.prime hseed.upper.prime (hq false) (hq true) hM hseed.lower.support
    hseed.upper.support (rosser_support hp le_rfl) (rosser_support hp le_rfl)
  unfold presievedUpper at hmass
  rw [hmass.1, hmass.2, ← density_split hN hη]
  exact join ((le_div_iff₀ hz).mpr hd) he (density_nonneg η N) (density_band_nonneg η z N)
    hseed.massL hseed.massU hseed.massV hseed.massLU (hr η).1 (hr η).2

end WuChen.Leaf
end

/-!
SPDX-License-Identifier: Apache-2.0
The two leaf masses at every fixed admissible level and sieve cutoff.
The normalization and error tolerance follow the Wang sieve estimates
in Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise at
c6a5a42cd0b842eec733443a0beacaa839792dba, adapted by Tazocin.
-/

noncomputable section
namespace WuChen.Leaf

open Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Topology

open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

theorem density_eq {z : ℝ} (_hz : 0 < z) :
    densityLimit z = 4 / suzukiLowerSieveAmplitude / z := by
  rw [densityLimit, rosserSieveAmplitude_eq, Real.exp_neg, ← div_eq_mul_inv, ← div_div,
    show (4:ℝ)/2 = 2 by norm_num]

private theorem tolerance {f : ℝ → ℝ} (hc : Continuous f) {z t ε : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) (hε : 0 < ε) (hf : densityLimit z * f 0 = t) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ᶠ N : ℕ in atTop,
        (t - ε) * sing N / Real.log N ≤ rosserDensityProduct (primeSet z N) * f e ∧
        rosserDensityProduct (primeSet z N) * f e ≤ (t + ε) * sing N / Real.log N := by
  have hcont : Continuous (fun e => densityLimit z * f e) := continuous_const.mul hc
  have ha : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), t - ε < densityLimit z * f e :=
    hcont.continuousAt.eventually (lt_mem_nhds (by
      change t - ε < densityLimit z * f 0
      rw [hf]
      exact sub_lt_self _ hε))
  have hb : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), densityLimit z * f e < t + ε :=
    hcont.continuousAt.eventually (gt_mem_nhds (by
      change densityLimit z * f 0 < t + ε
      rw [hf]
      exact lt_add_of_pos_right _ hε))
  obtain ⟨r,hr,hc'⟩ := Metric.eventually_nhds_iff.mp (ha.and hb)
  refine ⟨r/2, half_pos hr, ?_⟩
  intro e he he'
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]
    linarith only [hr,he']
  have h := (densityRatio_tendsto hz hz').mul_const (f e)
  filter_upwards [h.eventually_const_le (hc' hdist).1,
    h.eventually_le_const (hc' hdist).2, eventually_gt_atTop 1] with N h1 h2 hN
  have hs : 0 < sing N := by linarith only [sing_half N]
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hid : densityRatio z N * f e * (sing N / Real.log N) =
      rosserDensityProduct (primeSet z N) * f e := by
    unfold densityRatio
    field_simp
  rw [← hid, mul_div_assoc (t - ε), mul_div_assoc (t + ε)]
  exact ⟨mul_le_mul_of_nonneg_right h1 (div_pos hs hl).le,
    mul_le_mul_of_nonneg_right h2 (div_pos hs hl).le⟩

theorem upper_closed {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (_hd' : d ≤ 583/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      oddTotientMass M (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        (Ideal.plus d z + ε) * sing N / Real.log N := by
  have hc : Continuous (upperRate (d/z)) := by unfold upperRate; fun_prop
  have hf : densityLimit z * upperRate (d/z) 0 = Ideal.plus d z := by
    have ht : 1 < d/z := (lt_div_iff₀ hz).mpr (by linarith)
    rw [density_eq hz, Ideal.plus_as_upper (by linarith) hz, Ideal.upper_eq ht, upperRate,
      Real.exp_zero, add_zero, one_mul]
  obtain ⟨e₀, h₀, h⟩ := tolerance hc hz (by linarith) hε hf
  refine ⟨e₀, h₀, ?_⟩
  intro e he he' η _ hη
  filter_upwards [h e he he', joined hz hd he] with N ht hm aL aU hs M hM
  exact (hm η (lt_min_iff.mp hη).1.le aL aU hs M hM).2.trans ht.2

theorem upper {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 3*z ≤ d) (hd' : d ≤ 583/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      oddTotientMass M (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) ≤
        (Ideal.plus d z + ε) * sing N / Real.log N :=
  upper_closed hz hz' (by linarith) hd' hε

theorem lower_closed {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (_hd' : d ≤ 583/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      (-Ideal.minus d z - ε) * sing N / Real.log N ≤
        oddTotientMass M (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) := by
  have hc : Continuous (lowerRate (d/z)) := by unfold lowerRate; fun_prop
  have hf : densityLimit z * lowerRate (d/z) 0 = -Ideal.minus d z := by
    rw [density_eq hz, Ideal.minus, neg_neg]
    simp [lowerRate]
  obtain ⟨e₀, h₀, h⟩ := tolerance hc hz (by linarith) hε hf
  refine ⟨e₀, h₀, ?_⟩
  intro e he he' η _ hη
  filter_upwards [h e he he', joined hz hd he] with N ht hm aL aU hs M hM
  exact ht.1.trans (hm η (lt_min_iff.mp hη).1.le aL aU hs M hM).1

theorem lower {d z ε : ℝ} (hz : 0 < z) (hz' : z ≤ 152/1000)
    (hd : 2*z < d) (hd' : d ≤ 583/1000) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ η : ℝ, 0 < η → η < min z (1/100000) →
      ∀ᶠ N : ℕ in atTop, ∀ aL aU, SeedPair η e N aL aU →
      ∀ M : ℕ, smallLevel N * ⌊(N:ℝ)^d⌋₊ ≤ M →
      (-Ideal.minus d z - ε) * sing N / Real.log N ≤
        oddTotientMass M (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) :=
  lower_closed hz hz' hd.le hd' hε

end WuChen.Leaf
end
