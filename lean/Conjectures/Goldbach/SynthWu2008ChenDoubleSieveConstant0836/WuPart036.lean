import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart031

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedCaseIEndpoint

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem nat_lt_of_eq_ceil_iff {x : ℝ} {z p : ℕ} (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]

set_option maxHeartbeats 1200000 in

theorem suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt]
  rw [nat_lt_of_eq_ceil_iff hz]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiNatCeilPowerCarrier

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def suzukiSupportedBelowPowerReal
    (S : BoundingSieve) (x : ℝ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x)

noncomputable def suzukiSourceOuterCarrierPowerReal
    (n D : ℕ) (x : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p : ℕ => (p : ℝ) < x)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)

theorem nat_lt_natCeil_iff_lt_real
    {x : ℝ} {z p : ℕ} (_hx : 0 < x) (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]

theorem suzukiSupportedBelow_natCeil_eq_powerReal
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiSupportedBelow S z = suzukiSupportedBelowPowerReal S x := by
  ext p
  simp only [suzukiSupportedBelow, suzukiSupportedBelowPowerReal, mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSupportedBelow_filter_natCeil_eq_powerReal
    (S : BoundingSieve) (P : ℕ → Prop) [DecidablePred P]
    {x : ℝ} {z : ℕ} (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter P =
      (suzukiSupportedBelowPowerReal S x).filter P := by
  rw [suzukiSupportedBelow_natCeil_eq_powerReal S hx hz]

theorem suzukiSourceBaseCarrier_natCeil_eq_powerReal
    (S : BoundingSieve) (D : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) =
      (suzukiSupportedBelowPowerReal S x).filter (fun p => D ≤ p ^ 3) := by
  exact suzukiSupportedBelow_filter_natCeil_eq_powerReal S _ hx hz

theorem suzukiSourceOuterCarrier_natCeil_eq_powerReal
    (n D : ℕ) (P : Finset ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceOuterCarrier n D z P =
      suzukiSourceOuterCarrierPowerReal n D x P := by
  ext p
  simp only [suzukiSourceOuterCarrier, suzukiSourceOuterCarrierPowerReal,
    mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSourceV_succ_natCeil_eq_powerReal
    (S : BoundingSieve) {n D z : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D x S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  rw [suzukiSourceOuterCarrier_natCeil_eq_powerReal _ _ _ hx hz]

theorem suzukiVProduct_natCeil_eq_power
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSuffixCarrier_natCeil_eq_power
    (S : BoundingSieve) (p : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
      S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x) := by
  ext q
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]

theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _

theorem suzukiSourceV_succ_natCeil_rpow_eq
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hn : 0 < n) (hD : 0 < D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D ((D : ℝ) ^ (1 / s)) S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p :=
  suzukiSourceV_succ_natCeil_eq_powerReal S hn
    (natCast_rpow_one_div_pos hD s) hz

theorem rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    D ^ (1 / t) ≤ D ^ (1 / s) := by
  apply Real.rpow_le_rpow_of_exponent_le hD
  exact one_div_le_one_div_of_le hs hst

theorem natCeil_rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    ⌈D ^ (1 / t)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ :=
  Nat.ceil_mono (rpow_one_div_mono_of_le hD hs hst)

theorem natCeil_cuberoot_le_natCeil_power
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hs3 : s ≤ 3) :
    ⌈D ^ (1 / 3 : ℝ)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ := by
  exact natCeil_rpow_one_div_mono_of_le hD hs hs3

theorem caseII_hyz_of_natCeil_powerCutoffs
    {D : ℕ} {s : ℝ} {y z : ℕ} (hD : 1 ≤ D)
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    y ≤ z := by
  rw [hy, hz]
  apply natCeil_cuberoot_le_natCeil_power
  · exact_mod_cast hD
  · exact hs
  · exact hs3

theorem supported_cube_lt_of_eq_natCeil_cuberoot
    (S : BoundingSieve) {D y : ℕ} (hD : 0 < D)
    (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊) :
    ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D := by
  intro p hp
  have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hp).1
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hpP).pos
  have hroot0 : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hplt : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
    (nat_lt_natCeil_iff_lt_real hroot0 hy).1 (mem_filter.mp hp).2
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hplt
  exact_mod_cast hcubeR

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceRoundedGeometryPacket

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

structure SourceRoundedGeometryPacket
    (S : BoundingSieve) (D y z : ℕ) (d s : ℝ) : Prop where
  h3σ : 3 ≤ sourceSigma (D : ℝ) d
  hD : Real.exp 1 ≤ (D : ℝ)
  hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ)
  hwy : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤
    (D : ℝ) ^ (1 / (3 : ℝ))
  hy2 : 2 ≤ (y : ℝ)
  hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ))
  hw2 : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D
  hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s)
  hyz : y ≤ z
  hyLower : (y - 1) ^ 3 < D
  hyUpper : D ≤ y ^ 3
  hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2
  hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊
  hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)
  h3dlog : (3 : ℝ) ^ d ≤ Real.log (D : ℝ)

set_option maxHeartbeats 800000 in

theorem natCeil_cuberoot_cubeBracket (D : ℕ) (hD : 0 < D) :
    let y := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
    (y - 1) ^ 3 < D ∧ D ≤ y ^ 3 := by
  let r : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let y : ℕ := ⌈r⌉₊
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hr : 0 < r := Real.rpow_pos_of_pos hDR _
  have hypos : 0 < y := by
    dsimp [y]
    exact Nat.ceil_pos.mpr hr
  have hpred : (((y - 1 : ℕ) : ℝ)) < r := by
    have hceil : (y : ℝ) < r + 1 := by
      simpa [y] using Nat.ceil_lt_add_one hr.le
    rw [Nat.cast_sub (by omega : 1 ≤ y)]
    norm_num
    linarith
  have hrootle : r ≤ (y : ℝ) := by
    dsimp [y]
    exact Nat.le_ceil r
  have hlowerR : (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := ((y - 1 : ℕ) : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
      (by positivity) hDR.le (by norm_num)
    norm_num [one_div, r] at hiff hpred ⊢
    exact hiff.mp hpred
  have hupperR : (D : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by
    have hiff := Real.rpow_inv_le_iff_of_pos
      (x := (D : ℝ)) (y := (y : ℝ)) (z := (3 : ℝ))
      hDR.le (by positivity) (by norm_num)
    norm_num [one_div, r] at hiff hrootle ⊢
    exact hiff.mp hrootle
  exact ⟨by exact_mod_cast hlowerR, by exact_mod_cast hupperR⟩

set_option maxHeartbeats 800000 in

theorem exists_sourceSigma_doubleRounded_geometry_threshold
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (S : BoundingSieve) (D : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 1 < s → s ≤ 3 →
        SourceRoundedGeometryPacket S D
          ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
          ⌈(D : ℝ) ^ (1 / s)⌉₊ d s := by
  obtain ⟨Dσ, hDσ, hσ⟩ := exists_sourceSigma_geometry_threshold d hd
  let Elog : ℝ := Real.exp (2 * Real.log 2)
  let Ed : ℝ := Real.exp ((3 : ℝ) ^ d)
  let Dsize : ℝ := max 8 (max (Real.exp 1) (max Elog Ed))
  let D0 : ℝ := max Dσ Dsize
  have hD0 : 1 < D0 := hDσ.trans_le (le_max_left Dσ Dsize)
  refine ⟨D0, hD0, ?_⟩
  intro S D hDD0 s hs1 hs3
  have hDσD : Dσ ≤ (D : ℝ) :=
    (le_max_left Dσ Dsize).trans hDD0
  have hDsizeD : Dsize ≤ (D : ℝ) :=
    (le_max_right Dσ Dsize).trans hDD0
  change max 8 (max (Real.exp 1) (max Elog Ed)) ≤ (D : ℝ) at hDsizeD
  simp only [max_le_iff] at hDsizeD
  rcases hDsizeD with ⟨hD8R, hExpOne, hElog, hEd⟩
  have hD8 : 8 ≤ D := by exact_mod_cast hD8R
  have hDpos : 0 < D := by omega
  have hDrealpos : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ) := by
    apply (Real.le_log_iff_exp_le hDrealpos).2
    simpa [Elog] using hElog
  have h3dlog : (3 : ℝ) ^ d ≤ Real.log (D : ℝ) := by
    apply (Real.le_log_iff_exp_le hDrealpos).2
    simpa [Ed] using hEd
  obtain ⟨h3σ, hwy, hw2⟩ := hσ (D : ℝ) hDσD
  let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hs : 0 < s := zero_lt_one.trans hs1
  have hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊ := rfl
  have hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊ := rfl
  obtain ⟨hyLower, hyUpper⟩ := natCeil_cuberoot_cubeBracket D hDpos
  have hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D :=
    supported_cube_lt_of_eq_natCeil_cuberoot S hDpos hyceil
  have hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s) :=
    rpow_one_div_mono_of_le (by exact_mod_cast (show 1 ≤ D by omega)) hs hs3
  have hyz : y ≤ z :=
    caseII_hyz_of_natCeil_powerCutoffs (show 1 ≤ D by omega) hs hs3 hyceil hzceil
  obtain ⟨_, _, hy2, hyDhalf⟩ :=
    SwitchingPrinciple.SuzukiLemma144KappaOne.nat_cubic_cutoff_real_geometry
      hD8 hyLower hyUpper
  have hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)) := by
    have h8root : (8 : ℝ) ^ (1 / (3 : ℝ)) = 2 := by
      calc
        (8 : ℝ) ^ (1 / (3 : ℝ)) = (((2 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ))) := by
          norm_num
        _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    rw [← h8root]
    exact Real.rpow_le_rpow (by norm_num) hD8R (by norm_num)
  have hzr2 : 2 ≤ (D : ℝ) ^ (1 / s) := hyr2.trans hyrzr
  exact {
    h3σ := h3σ
    hD := hExpOne
    hDlarge := hDlarge
    hwy := hwy
    hy2 := hy2
    hyr2 := hyr2
    hw2 := hw2
    hycube := hycube
    hyceil := hyceil
    hyrzr := hyrzr
    hyz := hyz
    hyLower := hyLower
    hyUpper := hyUpper
    hyDhalf := hyDhalf
    hzceil := hzceil
    hzr2 := hzr2
    h3dlog := h3dlog }

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ActualRecurrenceStrictCeil

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

theorem suzukiSourceV_one_eq_zero_of_cube_lt_below
    (S : BoundingSieve) {D z : ℕ}
    (hCube : ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S 1 D z = 0 := by
  rw [suzukiSourceV_one]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpSupport, hDp⟩
  have hpz : p < z := (Finset.mem_filter.mp hpSupport).2
  exact (not_lt_of_ge hDp (hCube p hpz)).elim

theorem suzukiSourceV_succ_eq_unrestricted_strict
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddCarrier : Odd (n + 1) → ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp0 : 0 < p := hpPrime.pos
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      exact hOddCarrier hodd p hpz
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩, hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have h := Nat.lt_of_not_ge hLowerFails
      convert h using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]

theorem suzukiActualT_caseI_recurrence_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  induction N using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih ih1 =>
      cases n with
      | zero =>
          have hv := suzukiSourceV_succ_eq_unrestricted_strict
            (S := S) (n := 1) (D := D) (z := z) (by omega)
            (by simp)
          simpa [suzukiActualT] using hv
      | succ n =>
          cases n with
          | zero =>
              have hCube : ∀ p < z, p ^ 3 < D :=
                hOddCarrier (by norm_num)
              have hv1 := suzukiSourceV_one_eq_zero_of_cube_lt_below S hCube
              have hv3 := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := 2) (D := D) (z := z) (by omega)
                (by intro _; exact hCube)
              simpa [suzukiActualT, hv1] using hv3
          | succ k =>
              have hOddSmall : Odd (k + 2) → ∀ p < z, p ^ 3 < D := by
                intro hk
                apply hOddCarrier
                have hk' : Odd ((k + 2) + 2) :=
                  hk.add_even (by norm_num : Even (2 : ℕ))
                convert hk' using 1
              have hrecSmall := ih (by omega : 2 ≤ k + 2) hOddSmall
              have hv := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := k + 3) (D := D) (z := z) (by omega)
                (by
                  intro hk
                  apply hOddCarrier
                  convert hk using 1)
              rw [suzukiActualT_add_two, hv, hrecSmall]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro p hp
              change S.nu p * suzukiSourceV S (k + 3) (D ⌈/⌉ p) p +
                  S.nu p * suzukiActualT S (k + 1) (D ⌈/⌉ p) p =
                S.nu p * suzukiActualT S (k + 3) (D ⌈/⌉ p) p
              rw [show k + 3 = (k + 1) + 2 by omega, suzukiActualT_add_two]
              ring

theorem suzuki_equation14_9_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D)
    {a b : ℝ} (hab : a ≤ b) :
    suzukiActualT S N D z =
      suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
        suzukiSigmaTwo S N D z b := by
  rw [suzukiActualT_caseI_recurrence_strict S hN hOddCarrier]
  unfold suzukiSigmaZero suzukiSigmaOne suzukiSigmaTwo
  let P := suzukiSupportedBelow S z
  let f : ℕ → ℝ := fun p => S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
  change (∑ p ∈ P, f p) =
    (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
      (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
        ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p
  calc
    (∑ p ∈ P, f p) =
        (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < a), f p :=
      (Finset.sum_filter_add_sum_filter_not P
        (fun p : ℕ => (p : ℝ) < a) f).symm
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ((∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p) := by
      congr 1
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (P.filter (fun p : ℕ => ¬ (p : ℝ) < a))
        (fun p : ℕ => (p : ℝ) < b) f
      rw [← hsplit]
      congr 1
      · apply Finset.sum_congr
          (by ext p; simp [not_lt, and_assoc])
        intro p hp
        rfl
      · apply Finset.sum_congr
          (by
            ext p
            simp only [Finset.mem_filter, not_lt]
            constructor
            · rintro ⟨⟨hpP, hap⟩, hbp⟩
              exact ⟨hpP, hbp⟩
            · rintro ⟨hpP, hbp⟩
              exact ⟨⟨hpP, hab.trans hbp⟩, hbp⟩)
        intro p hp
        rfl
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p := by ring

theorem cube_lt_of_lt_natCeil_rpow
    {D z p : ℕ} {s : ℝ} (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hpz : p < z) :
    p ^ 3 < D := by
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < (D : ℝ) ^ (1 / s) := natCast_rpow_one_div_pos hD s
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (nat_lt_natCeil_iff_lt_real hx0 hz).1 hpz
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot_le : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (3 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) :=
    hpRoot.trans_le hroot_le
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hcubeR

theorem suzukiActualT_caseI_recurrence_natCeil
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  apply suzukiActualT_caseI_recurrence_strict S hN
  intro _ p hpz
  exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz

theorem suzuki_equation14_9_natCeil
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    {a b : ℝ} (hab : a ≤ b) :
    suzukiActualT S N D z =
      suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
        suzukiSigmaTwo S N D z b := by
  apply suzuki_equation14_9_strict S hN _ hab
  intro _ p hpz
  exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiLowerInternal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def proposition131iiLowerProfile (C s : ℝ) : ℝ :=
  Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s)

set_option maxHeartbeats 800000 in

def Proposition131iiUniformQuantitativeLower (H : Section13HatLayers) : Prop :=
  ∃ C M : ℝ, 0 ≤ C ∧ 3 ≤ M ∧
    ∀ (sign : ErrorSign) (s : ℝ), M ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceToLowerRosserDensityTransport

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144Equation1410

theorem lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum
    (S : BoundingSieve) {D z : ℕ} (qs : List ℕ)
    (hcarrier : qs.toFinset = suzukiSupportedBelow S z)
    (hprime : ∀ q ∈ qs, q.Prime) (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·)) (hD1 : 1 < D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        lowerRosserBoundaryAccum S.nu D (∅ : Finset ℕ) qs := by
  have hfoldAll : ∀ ls : List ℕ, ls.foldr insert ∅ = ls.toFinset := by
    intro ls
    induction ls with
    | nil => simp
    | cons q ls ih => simp [ih]
  have hfold := hfoldAll qs
  have hiter := lowerRosserSetDensitySum_foldr_insert
    S.nu D (∅ : Finset ℕ) qs hprime hD hordered (by simp) (by simp)
  rw [hfold, hcarrier] at hiter
  have hbase : lowerRosserSetDensitySum S.nu D ∅ = 1 := by
    have hrel := lowerRosserSetRelativeDensity_empty S.nu hD1
    simpa [lowerRosserSetRelativeDensity] using hrel
  have hprod : (qs.map (fun q => 1 - S.nu q)).prod =
      sourceDiscreteEuler S z := by
    rw [← List.prod_toFinset (fun q => 1 - S.nu q) hordered.nodup,
      hcarrier]
    rfl
  rw [hbase, hprod, mul_one] at hiter
  exact hiter

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SigmaTwoZeroKappaOne

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

set_option maxHeartbeats 1600000 in

theorem lemma144_correctedBranch_le_two
    {D : ℕ} (hD : 4 ≤ D) :
    (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ ≤ (2 : ℝ) := by
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hmono : Real.log (4 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
      (by
        change (0 : ℝ) < D
        exact_mod_cast (show 0 < D by omega))
      (by exact_mod_cast hD)
  have hratio : Real.log 2 / Real.log (D : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlogD]
    rw [hlog4] at hmono
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hden0 : 0 < 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hinv0 : 0 ≤ (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ :=
    inv_nonneg.mpr hden0.le
  have hmul := mul_le_mul_of_nonneg_right hden hinv0
  have hcancel :
      (1 - Real.log 2 / Real.log (D : ℝ)) *
          (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ = 1 := by
    exact mul_inv_cancel₀ (ne_of_gt hden0)
  rw [hcancel] at hmul
  linarith

set_option maxHeartbeats 1600000 in

theorem lemma144_realTau_eq_s_of_caseI
    {D : ℕ} {s : ℝ} (hD : 4 ≤ D) (hs : 2 ≤ s) :
    lemma144RealTau D s = s := by
  unfold lemma144RealTau
  exact max_eq_left ((lemma144_correctedBranch_le_two hD).trans hs)

set_option maxHeartbeats 1600000 in

theorem lemma144_nat_lt_z_iff_lt_root
    {D z p : ℕ} {s : ℝ} (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    p < z ↔ (p : ℝ) < (D : ℝ) ^ (1 / s) := by
  apply nat_lt_natCeil_iff_lt_real
  · exact natCast_rpow_one_div_pos (by omega) s
  · exact hz

set_option maxHeartbeats 1600000 in

theorem lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ}
    (hD : 4 ≤ D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSigmaTwo S N D z
      ((D : ℝ) ^ (1 / lemma144RealTau D s)) = 0 := by
  classical
  have htau : lemma144RealTau D s = s :=
    lemma144_realTau_eq_s_of_caseI hD hs
  unfold suzukiSigmaTwo
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : p < z := (Finset.mem_filter.mp hp'.1).2
  have hproot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (lemma144_nat_lt_z_iff_lt_root hD hz).1 hpz
  have hrootp : (D : ℝ) ^ (1 / s) ≤ (p : ℝ) := by
    simpa [htau] using hp'.2
  exact False.elim ((not_le_of_gt hproot) hrootp)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144IHInstantiation

open scoped Classical BigOperators

open Finset Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers

open SuzukiFiniteContinuousLayers.KappaOneModel

def CarrierQuotientThresholdGeometry
    (support : Finset ℕ) (D Dmin : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ, Dmin * p ≤ D

theorem ceilDiv_ge_threshold_of_scale
    {D p Dmin : ℕ} (hp : 0 < p) (hscale : Dmin * p ≤ D) :
    Dmin ≤ D ⌈/⌉ p := by
  have hfloor : Dmin ≤ D / p := by
    rw [Nat.le_div_iff_mul_le hp]
    simpa [Nat.mul_comm] using hscale
  have hdivceil : D / p ≤ D ⌈/⌉ p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    apply Nat.div_le_div_right
    omega
  exact hfloor.trans hdivceil

theorem recursiveCoordinate_power_identity
    {D p : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ D ⌈/⌉ p) :
    (((D ⌈/⌉ p : ℕ) : ℝ) ^ (1 / recursiveCoordinate D p) = (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hqR : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := by positivity
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
  have hlogq : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)))
  rw [Real.rpow_def_of_pos hqR, recursiveCoordinate]
  field_simp [hlogp, hlogq]
  rw [Real.exp_log hpR]

theorem parityDomain_mono {β : ℝ} {n : ℕ} {x y : ℝ}
    (hx : x ∈ KappaOneModel.parityDomain β n) (hxy : x ≤ y) :
    y ∈ KappaOneModel.parityDomain β n := by
  unfold KappaOneModel.parityDomain at hx ⊢
  by_cases hodd : n % 2 = 1
  · rw [ite_eq_left hodd] at hx ⊢
    exact hx.trans_le hxy
  · rw [ite_eq_right hodd] at hx ⊢
    exact hx.trans hxy

end SuzukiLemma144Equation1410

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpoint

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private theorem wu398_inheritedCoordinate_gt_one_of_lt_sqrt
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ))) :
    1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log
    (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (2 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have : (2 : ℝ) < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    norm_num [one_div] at hloglt ⊢
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in

theorem lemma144_caseI_even_endpoint_inherited_domain
    (S : BoundingSieve) {M D z : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
    ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
  have hcoord : 1 < inheritedCoordinate D p :=
    wu398_inheritedCoordinate_gt_one_of_lt_sqrt hpPrime.two_le (by omega) hpRoot
  have hMmod : M % 2 = 0 := Nat.even_iff.mp hM
  have hpredOdd : (M - 1) % 2 = 1 := by omega
  simp only [KappaOneModel.parityDomain, hpredOdd, ite_eq_left, Set.mem_Ioi]
  norm_num
  exact hcoord

set_option maxHeartbeats 2000000 in

theorem lemma144_caseI_even_endpoint_source_packet
    (S : BoundingSieve) {M D z : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
    ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
      finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
  have hpSquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hpSquare : p ^ 2 < D := by exact_mod_cast hpSquareR
  have h2p : 2 * p ≤ D := by
    have : 2 * p ≤ p ^ 2 := by nlinarith [hpPrime.two_le]
    omega
  have hinherited := lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD hz p hp
  have hrecursive : recursiveCoordinate D p ∈
      KappaOneModel.parityDomain 2 (M - 1) :=
    parityDomain_mono hinherited (coordinate_bounds hpPrime.two_le h2p).1
  refine ⟨hinherited, hrecursive, ?_⟩
  exact finiteSourceLayer_recursive_le_inherited (by norm_num) (M - 1) D p
    hpPrime.two_le h2p hinherited hrecursive

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIGeometryPacket

open scoped Classical BigOperators

open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

structure CaseIPreThresholdGeometryPacket
    (D : ℕ) (d s : ℝ) : Prop where
  hD4 : 4 ≤ D
  hsigma : 1 < sourceSigma (D : ℝ) d
  hpowerSigma : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  hpowerS : 2 ≤ (D : ℝ) ^ (1 / s)
  hpowerOrder :
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s)

set_option maxHeartbeats 1200000 in

theorem exists_caseI_preThreshold_geometry_packet
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (D _N : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
        CaseIPreThresholdGeometryPacket D d s := by
  obtain ⟨Dσ, hDσ, hσ⟩ :=
    exists_sourceSigma_geometry_threshold d hd
  let D0 : ℝ := max Dσ 4
  refine ⟨D0, hDσ.trans_le (le_max_left _ _), ?_⟩
  intro D N hD s hs hsσ
  have hDσD : Dσ ≤ (D : ℝ) := (le_max_left Dσ 4).trans hD
  have hD4R : (4 : ℝ) ≤ (D : ℝ) := (le_max_right Dσ 4).trans hD
  have hD4 : 4 ≤ D := by exact_mod_cast hD4R
  obtain ⟨hσ3aux, _hroot, hpowσaux⟩ := hσ (D : ℝ) hDσD
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := by
    simpa [sourceSigma] using hσ3aux
  have hpowσ : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) := by
    simpa [sourceSigma] using hpowσaux
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have horder := rpow_one_div_mono_of_le hD1 hs0 hsσ
  exact {
    hD4 := hD4
    hsigma := (by linarith : 1 < sourceSigma (D : ℝ) d)
    hpowerSigma := hpowσ
    hpowerS := hpowσ.trans horder
    hpowerOrder := horder }

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146iErrorEnvelopeTransport

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

theorem errorEnvelope_eq_lambda_div_internal
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]

theorem errorEnvelope_antitoneOn_of_claim14_6_internal
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  let sign := ErrorSign.ofDepth N
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hleft : 0 < H.betaHat + sign.epsilon := by
    rw [hH.betaHat_eq]
    linarith [hH.beta_gt_one]
  intro x hx y hy hxy
  have hx0 : 0 < x := hleft.trans_le hx.1
  have hy0 : 0 < y := hleft.trans_le hy.1
  have hlam : lambda H sign D d 0 y ≤ lambda H sign D d 0 x :=
    hi sign 0 (Or.inl rfl) hx hy hxy
  have hlamx0 : 0 ≤ lambda H sign D d 0 x :=
    lambda_nonneg H sign hD (by norm_num) hx0.le
      (hH.positive sign x hx0).le
  change errorEnvelope H N D d y ≤ errorEnvelope H N D d x
  rw [errorEnvelope_eq_lambda_div_internal H hy0,
    errorEnvelope_eq_lambda_div_internal H hx0]
  exact (div_le_div_of_nonneg_right hlam hy0.le).trans
    (div_le_div_of_nonneg_left hlamx0 hx0 hxy)

theorem errorEnvelope_endpoint_le_of_claim14_6
    {H : Section13HatLayers} {β D d σ s : ℝ} {N : ℕ}
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hs : s ∈ Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) :
    errorEnvelope H N D d σ ≤ errorEnvelope H N D d s := by
  have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
  exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ErrorEnvelopeTransportFull

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private theorem wu380_perturbation_div_antitoneOn_lowStrip
    {D d : ℝ} (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (fun t : ℝ => perturbation D d 0 t / t) (Icc 1 3) := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) 3)
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').continuousAt.continuousWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    have hslope := perturbationSlope_le (D := D) (d := d) (ε := 0)
      (t := t) (σ := 3) hlog hd htI.1 htI.2 (by norm_num) (by norm_num)
    have hslopeThird : perturbationSlope D d 0 t ≤ (1 / 3 : ℝ) := by
      apply hslope.trans
      rw [div_le_iff₀ hlog]
      simpa only [show (3 + 1 : ℝ) = 4 by norm_num] using hlarge
    have hthirdInv : (1 / 3 : ℝ) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) ht0]
      nlinarith [htI.2]
    have hP0 : 0 ≤ perturbation D d 0 t := by
      apply Real.rpow_nonneg
      have hz : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
    have hderiv := ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').deriv
    have hfun : (fun z => perturbation D d 0 z / z) = perturbation D d 0 / id := by
      funext z
      rfl
    have hderiv' : deriv (fun z => perturbation D d 0 z / z) t =
        (perturbation D d 0 t * perturbationSlope D d 0 t * t -
          perturbation D d 0 t * 1) / t ^ 2 := by
      rw [hfun]
      simpa [perturbationSlope] using hderiv
    rw [hderiv']
    change (perturbation D d 0 t * perturbationSlope D d 0 t * t -
      perturbation D d 0 t * 1) / t ^ 2 ≤ 0
    have hs : perturbationSlope D d 0 t ≤ 1 / t := hslopeThird.trans hthirdInv
    have hnum : perturbation D d 0 t * perturbationSlope D d 0 t * t -
        perturbation D d 0 t * 1 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hs hP0
      have hmul := mul_le_mul_of_nonneg_right this ht0.le
      calc
        perturbation D d 0 t * perturbationSlope D d 0 t * t -
            perturbation D d 0 t * 1 ≤
          perturbation D d 0 t * (1 / t) * t -
            perturbation D d 0 t * 1 := sub_le_sub_right hmul _
        _ = 0 := by field_simp [ht0.ne']; ring
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

set_option maxHeartbeats 2000000 in

theorem errorEnvelope_antitoneOn_plus_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d : ℝ} (hsign : ErrorSign.ofDepth N = .plus)
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (errorEnvelope H N D d) (Icc 1 3) := by
  have hpert := wu380_perturbation_div_antitoneOn_lowStrip hd hD hlarge
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hWx : weightedHat H (ErrorSign.ofDepth N) x = 1 := by
    rw [hsign]
    have hi := hH.initial_plus x hx0 (by norm_num at hx ⊢; exact hx.2)
    norm_num at hi ⊢
    exact hi
  have hWy : weightedHat H (ErrorSign.ofDepth N) y = 1 := by
    rw [hsign]
    have hi := hH.initial_plus y hy0 (by norm_num at hy ⊢; exact hy.2)
    norm_num at hi ⊢
    exact hi
  rw [errorEnvelope_eq_lambda_div_internal H hy0,
    errorEnvelope_eq_lambda_div_internal H hx0,
    lambda_eq_perturb_mul_weightedHat,
    lambda_eq_perturb_mul_weightedHat, hWy, hWx, mul_one, mul_one]
  exact hpert hx hy hxy

set_option maxHeartbeats 2000000 in

theorem errorEnvelope_coordinate_transport_full
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d σ x y : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hxdom : x ∈ KappaOneModel.parityDomain 2 N)
    (hxy : x ≤ y) (hyσ : y ≤ σ) :
    errorEnvelope H N D d y ≤ errorEnvelope H N D d x := by
  rcases Nat.even_or_odd N with hNeven | hNodd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hNeven
    have hnmod : N % 2 = 0 := Nat.even_iff.mp hNeven
    have hx2 : 2 ≤ x := by
      simpa [KappaOneModel.parityDomain, hnmod] using hxdom
    have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
    apply hanti
    · constructor
      · simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2
      · exact hxy.trans hyσ
    · constructor
      · exact (by simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2.trans hxy)
      · exact hyσ
    · exact hxy
  · have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hNodd
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hx1 : 1 < x := by
      simp [KappaOneModel.parityDomain, hnmod] at hxdom
      norm_num at hxdom ⊢
      exact hxdom
    have hlow := errorEnvelope_antitoneOn_plus_lowStrip hH hsign hd hD hlarge
    by_cases hy3 : y ≤ 3
    · exact hlow ⟨hx1.le, hxy.trans hy3⟩ ⟨hx1.le.trans hxy, hy3⟩ hxy
    · have h3y : 3 < y := lt_of_not_ge hy3
      have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
      by_cases h3x : 3 ≤ x
      · apply hanti
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3x
          · exact hxy.trans hyσ
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3y.le
          · exact hyσ
        · exact hxy
      · have hx3 : x < 3 := lt_of_not_ge h3x
        have hlowPart : errorEnvelope H N D d 3 ≤ errorEnvelope H N D d x :=
          hlow ⟨hx1.le, hx3.le⟩ ⟨by norm_num, le_rfl⟩ hx3.le
        have hhighPart : errorEnvelope H N D d y ≤ errorEnvelope H N D d 3 := by
          apply hanti
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
            · exact h3y.le.trans hyσ
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
              exact h3y.le
            · exact hyσ
          · exact h3y.le
        exact hhighPart.trans hlowPart

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma11Internal

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

namespace SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

open SuzukiLemma144Equation1410

set_option maxHeartbeats 1200000 in

theorem sigmaEleven_eq_lemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (z : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  classical
  unfold sigmaEleven
  apply congrArg (fun x : ℝ => suzukiVProduct S z * x)
  unfold suzukiLemmaEightSevenPrimeSum sigmaOneCarrier
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, hpz⟩, hpw, hpv⟩
      exact ⟨hpS, by simpa [one_div, hw] using hpw,
        by simpa [one_div, hv] using hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      refine ⟨⟨hpS, ?_⟩, by simpa [one_div, hw] using hpw,
        by simpa [one_div, hv] using hpv⟩
      exact_mod_cast hpv.trans_le hvz
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpz : (p : ℝ) < (z : ℝ) := hp'.2.2.trans_le hvz
    rw [show S.nu p * suzukiVProduct S (p : ℝ) / suzukiVProduct S (z : ℝ) =
      S.nu p * (suzukiVProduct S (p : ℝ) / suzukiVProduct S (z : ℝ)) by ring]
    rw [suzukiVProduct_div_eq_suffix S hpz]
    congr 1

set_option maxHeartbeats 1200000 in

theorem sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    (S : BoundingSieve) (β σ τ w v r : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvr : v ≤ r) (hz : z = ⌈r⌉₊) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  have hrz : r ≤ (z : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hz).symm
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum S β σ τ w v N D z hw hv
    (hvr.trans hrz)]
  apply congrArg (fun x : ℝ => suzukiVProduct S z * x)
  classical
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hcarrier :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
        S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < r) := by
    ext q
    simp only [Finset.mem_filter]
    rw [Nat.cast_lt, hz, Nat.lt_ceil]
  rw [hcarrier]

set_option maxHeartbeats 1200000 in

theorem caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {β s τ σ K : ℝ} {N D z : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ ≤
      suzukiVProduct S z * finiteSourceLayer 1 β N s +
        suzukiVProduct S z *
          ((6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hβ hτdom hτσ hD hroot2 hv2 hw2 hwv hvroot rfl rfl rfl hK hlocal
  have hmain := Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ
  have hprime := h87.trans (add_le_add hmain le_rfl)
  have hscale := mul_le_mul_of_nonneg_left hprime (suzukiVProduct_pos S z).le
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    S β σ τ w v r N D z rfl rfl hvroot (by simpa [r] using hz)]
  simpa only [w, mul_add, mul_assoc] using hscale

end SuzukiLemma144KappaOne

end SwitchingPrinciple

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132EndpointSlack

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def lemma132HatTailSlack (H : Section13HatLayers) : ℝ :=
  ∫ t in Ioi (3 : ℝ), H.T .minus (t - 1)

set_option maxHeartbeats 800000 in

theorem integral_Ioi_hatTailIntegrand_plus_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), hatTailIntegrand H .plus t) =
        weightedHat H .plus 3 := by
  let f : ℝ → ℝ := weightedHat H .plus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .plus t
  have hTcont : ContinuousAt (H.T .plus) 3 :=
    (hH.continuous .plus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (3 : ℝ)) 3 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (3 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .plus x (by
        have hx' : 3 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (3 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 3 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .minus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (3 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  have htail : IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (3 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

set_option maxHeartbeats 800000 in

theorem integrableOn_lemma132HatTailSlack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => H.T .minus (t - 1)) (Ioi (3 : ℝ)) := by
  have htail := (integral_Ioi_hatTailIntegrand_plus_three hH).1
  apply htail.mono'
  · apply ContinuousOn.aestronglyMeasurable
    · apply (hH.continuous .minus).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      have ht' : 3 < t := ht
      change 0 < t - 1
      linarith [ht']
    · exact measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    have hpos : 0 < H.T .minus (t - 1) :=
      hH.positive .minus (t - 1) (by linarith [ht'])
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    dsimp only [hatTailIntegrand, ErrorSign.opposite]
    nlinarith [ht']

set_option maxHeartbeats 800000 in

theorem lemma132HatTailSlack_pos
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    0 < lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  have hu := integrableOn_lemma132HatTailSlack hH
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))] u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    exact (hH.positive .minus (t - 1) (by linarith [ht'])).le
  rw [lemma132HatTailSlack]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hu).2
  have hsubset : Ioc (3 : ℝ) 4 ⊆ Function.support u := by
    intro t ht
    exact ne_of_gt (hH.positive .minus (t - 1) (by linarith [ht.1]))
  calc
    0 < (volume.restrict (Ioi (3 : ℝ))) (Ioc 3 4) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      simp only [Ioc_inter_Ioi, max_eq_left (by norm_num : (3 : ℝ) ≤ 3)]
      rw [Real.volume_Ioc]
      norm_num
    _ ≤ (volume.restrict (Ioi (3 : ℝ))) (Function.support u) :=
      measure_mono hsubset

set_option maxHeartbeats 800000 in

theorem lemma132_weightedHat_plus_three_endpoint_slack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => (t - 1) * H.T .minus (t - 1)) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) =
        weightedHat H .plus 3 - lemma132HatTailSlack H ∧
      weightedHat H .plus 3 - lemma132HatTailSlack H =
        1 - lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  let v : ℝ → ℝ := fun t => (t - 1) * H.T .minus (t - 1)
  have htail := integral_Ioi_hatTailIntegrand_plus_three hH
  have hu : IntegrableOn u (Ioi (3 : ℝ)) := integrableOn_lemma132HatTailSlack hH
  have hv : IntegrableOn v (Ioi (3 : ℝ)) := by
    have hd := htail.1.sub hu
    exact hd.congr (ae_of_all _ fun t => by
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring)
  refine ⟨hv, ?_, ?_⟩
  · have hadd := MeasureTheory.integral_add hv hu
    have hpoint : (fun t => v t + u t) = hatTailIntegrand H .plus := by
      funext t
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring
    rw [hpoint] at hadd
    rw [lemma132HatTailSlack]
    dsimp only [v, u] at hadd ⊢
    linarith [htail.2]
  · have hinit := hH.initial_plus 3 (by norm_num) (by norm_num)
    have hval : weightedHat H .plus 3 = 1 := by
      norm_num at hinit ⊢
      exact hinit
    rw [hval]

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132FiniteHatUniformInterface

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

def Section13FiniteLayerHatUniform (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
    1 ≤ M →
    x ∈ KappaOneModel.parityDomain 2 M →
    x * finiteSourceLayer 1 2 M x ≤
      C * x ^ 2 * H.T (ErrorSign.ofDepth M) x

theorem finiteSourceLayer_le_uniform_mul_hat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
      1 ≤ M →
      0 < x →
      x ∈ KappaOneModel.parityDomain 2 M →
      finiteSourceLayer 1 2 M x ≤
        C * (x * H.T (ErrorSign.ofDepth M) x) := by
  obtain ⟨C, hC, hmajor⟩ := hbridge
  refine ⟨C, hC, ?_⟩
  intro M x hM hx hxdom
  apply le_of_mul_le_mul_left _ hx
  calc
    x * finiteSourceLayer 1 2 M x ≤
        C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
    _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring

theorem finiteSourceLayer_pred_le_uniform_oppositeHat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (s : ℝ),
      2 ≤ N →
      2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        C * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
  obtain ⟨C, hC, hmajor⟩ := finiteSourceLayer_le_uniform_mul_hat hbridge
  refine ⟨C, hC, ?_⟩
  intro N s hN hs hsdom
  have hpred : 1 ≤ N - 1 := by omega
  have hx : 0 < s - 1 := by linarith
  have h := hmajor (N - 1) (s - 1) hpred hx hsdom
  rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ N)] at h
  exact h

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132BaseOneDirect

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

private lemma wu359_finiteSourceLayer_one_eq_suzukiLayer_one (x : ℝ) :
    finiteSourceLayer 1 2 1 x = suzukiLayer 1 2 1 x := by
  simp [finiteSourceLayer]

private lemma wu359_weighted_finiteSourceLayer_one_of_le_three
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 1 x = 3 - x := by
  rw [wu359_finiteSourceLayer_one_eq_suzukiLayer_one]
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp

theorem lemma132_base_one_direct_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 1 →
      x * finiteSourceLayer 1 2 1 x ≤
        2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by
  intro x hxdom
  have hx1 : 1 < x := by
    norm_num [KappaOneModel.parityDomain] at hxdom ⊢
    exact hxdom
  have hx0 : 0 < x := by linarith
  by_cases hx3 : x ≤ 3
  · have hfinite := wu359_weighted_finiteSourceLayer_one_of_le_three hx0 hx3
    have hhat : x ^ 2 * H.T (ErrorSign.ofDepth 1) x = 1 := by
      have hi := hH.initial_plus x hx0 (by norm_num; exact hx3)
      norm_num [weightedHat] at hi ⊢
      exact hi
    rw [hfinite]
    calc
      3 - x ≤ 2 * 1 := by linarith
      _ = 2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
        congrArg (fun z : ℝ => 2 * z) hhat.symm
      _ = 2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
  · have h3x : 3 ≤ x := le_of_not_ge hx3
    have hzero : finiteSourceLayer 1 2 1 x = 0 :=
      finiteSourceLayer_eq_zero_of_le 2 1 (by norm_num; exact h3x)
    rw [hzero, mul_zero]
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth 1) x :=
      (hH.positive _ x hx0).le
    positivity

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132SlackFinal

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

private lemma wu360_pred_parityDomain_of_exact_threshold
    (N : ℕ) {x t : ℝ}
    (hN : 2 ≤ N) (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) (ht : t ∈ Ioi x) :
    t - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  change x < t at ht
  have hflip : (N - 1) % 2 = 1 - N % 2 := by omega
  have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith

set_option maxHeartbeats 800000 in

private lemma wu360_integral_Ioi_hatTailIntegrand_minus_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t) =
        weightedHat H .minus 2 := by
  let f : ℝ → ℝ := weightedHat H .minus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .minus t
  have hTcont : ContinuousAt (H.T .minus) 2 :=
    (hH.continuous .minus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (2 : ℝ)) 2 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .minus x (by
        have hx' : 2 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (2 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 2 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .plus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (2 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  have htail : IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (2 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

set_option maxHeartbeats 800000 in

private lemma wu360_shiftedHatTail_le_weightedHat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (N : ℕ) (x : ℝ) (_hN : 2 ≤ N)
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn
        (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
        (Ioi x) ∧
      (∫ t in Ioi x,
          (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
        weightedHat H (ErrorSign.ofDepth N) x := by
  have hx2 : 2 ≤ x := by
    have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hshift_meas : AEStronglyMeasurable
      (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
      (volume.restrict (Ioi x)) := by
    apply ContinuousOn.aestronglyMeasurable
    · apply (continuousOn_id.sub continuousOn_const).mul
      apply (hH.continuous (ErrorSign.ofDepth N).opposite).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      change x < t at ht
      change 0 < t - 1
      linarith
    · exact measurableSet_Ioi
  have norm_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖(t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)‖ ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hT0)]
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have point_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1) ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hEven
    by_cases hxeq : x = 2
    · subst x
      rw [hsign]
      rcases wu360_integral_Ioi_hatTailIntegrand_minus_two hH with ⟨hHatInt, hHatEq⟩
      have hShiftInt : IntegrableOn
          (fun t => (t - 1) * H.T .plus (t - 1)) (Ioi (2 : ℝ)) := by
        apply hHatInt.mono'
        · simpa [hsign, ErrorSign.opposite] using hshift_meas
        · simpa [hsign, ErrorSign.opposite] using norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi (2 : ℝ), (t - 1) * H.T .plus (t - 1)) ≤
            ∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hT0 : 0 ≤ H.T .plus (t - 1) :=
              (hH.positive _ _ (by linarith [show (2 : ℝ) < t from ht])).le
            dsimp only [hatTailIntegrand, ErrorSign.opposite]
            exact mul_le_mul_of_nonneg_right
              (by linarith [show (2 : ℝ) < t from ht]) hT0)
        _ = weightedHat H .minus 2 := hHatEq
    · have hxgt : 2 < x := lt_of_le_of_ne hx2 (Ne.symm hxeq)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
  · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hOdd
    rw [hmod] at hx
    norm_num at hx
    by_cases hx3 : x = 3
    · subst x
      rw [hsign]
      rcases lemma132_weightedHat_plus_three_endpoint_slack hH with ⟨hInt, hEq, _⟩
      refine ⟨by simpa only [ErrorSign.opposite] using hInt, ?_⟩
      change (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) ≤
        weightedHat H .plus 3
      rw [hEq]
      exact sub_le_self _ (lemma132HatTailSlack_pos hH).le
    · have hxgt : 3 < x := lt_of_le_of_ne hx (Ne.symm hx3)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond

set_option maxHeartbeats 800000 in

theorem lemma132_finiteLayerHatUniform_slack
    {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) :
    Section13FiniteLayerHatUniform H := by
  let δ : ℝ := lemma132HatTailSlack H
  let C : ℝ := max 2 (2 / δ)
  have hδ : 0 < δ := lemma132HatTailSlack_pos hH
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 2 ≤ C * δ := by
    calc
      2 = (2 / δ) * δ := by field_simp
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  refine ⟨C, hC1, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro x hN hxdom
      by_cases hN1 : N = 1
      · subst N
        have hbase := lemma132_base_one_direct_two hH x hxdom
        have hx1 : 1 < x := by
          change 2 - 1 < x at hxdom
          norm_num at hxdom
          exact hxdom
        have hweight0 : 0 ≤ x ^ 2 * H.T (ErrorSign.ofDepth 1) x :=
          mul_nonneg (sq_nonneg x) (hH.positive _ x (by linarith)).le
        calc
          x * finiteSourceLayer 1 2 1 x ≤
              2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) := by
                simpa only [mul_assoc] using hbase
          _ ≤ C * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
            mul_le_mul_of_nonneg_right hC2 hweight0
          _ = C * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
      · have hN2 : 2 ≤ N := by omega
        have hpred : 1 ≤ N - 1 := by omega
        have hsignPred : ErrorSign.ofDepth (N - 1) =
            (ErrorSign.ofDepth N).opposite :=
          ErrorSign.ofDepth_pred_eq_opposite (by omega)
        have predecessor_bound (y : ℝ)
            (hy : 2 + ((N % 2 : ℕ) : ℝ) ≤ y) :
            ∀ t ∈ Ioi y,
              finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
          intro t ht
          have htdom := wu360_pred_parityDomain_of_exact_threshold N hN2 hy ht
          have hIH := ih (N - 1) (by omega) (t - 1) hpred htdom
          rw [hsignPred] at hIH
          have ht1 : 0 < t - 1 := by
            have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            change y < t at ht
            linarith
          apply le_of_mul_le_mul_left _ ht1
          calc
            (t - 1) * finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * (t - 1) ^ 2 *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1) := hIH
            _ = (t - 1) *
                (C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1))) := by ring
        have high_bound : ∀ y : ℝ,
            2 + ((N % 2 : ℕ) : ℝ) ≤ y →
            y * finiteSourceLayer 1 2 N y ≤
              C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
          intro y hy
          rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N y hN2 hy with
            ⟨hFinInt, hFinTail⟩
          rcases wu360_shiftedHatTail_le_weightedHat hH N y hN2 hy with
            ⟨hShiftInt, hShiftTail⟩
          have hpoint := predecessor_bound y hy
          have hIntegral :
              (∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                ∫ t in Ioi y,
                  C * ((t - 1) *
                    H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
            apply MeasureTheory.integral_mono_ae hFinInt (hShiftInt.const_mul C)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpoint t ht
          rw [MeasureTheory.integral_const_mul] at hIntegral
          calc
            y * finiteSourceLayer 1 2 N y =
                ∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1) := hFinTail
            _ ≤ C * (∫ t in Ioi y,
                  (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) := hIntegral
            _ ≤ C * weightedHat H (ErrorSign.ofDepth N) y := by
              exact mul_le_mul_of_nonneg_left hShiftTail hC0
            _ = C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
              rw [weightedHat]
              ring
        rcases Nat.even_or_odd N with hEven | hOdd
        · have hmod : N % 2 = 0 := Nat.even_iff.mp hEven
          apply high_bound x
          unfold KappaOneModel.parityDomain at hxdom
          rw [hmod] at hxdom ⊢
          norm_num at hxdom ⊢
          exact hxdom
        · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
          by_cases hx3 : x ≤ 3
          · have hx1 : 1 < x := by
              unfold KappaOneModel.parityDomain at hxdom
              rw [hmod] at hxdom
              norm_num at hxdom
              exact hxdom
            have hsource := finiteSourceLayer_odd_lowStrip_exact
              N x (by omega) hmod hx1 hx3
            rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N 3 hN2
                (by rw [hmod]; norm_num) with ⟨hFinInt3, hFinTail3⟩
            rcases lemma132_weightedHat_plus_three_endpoint_slack hH with
              ⟨hShiftInt3, hShiftEq3, hWeightEq3⟩
            have hpoint3 := predecessor_bound 3 (by rw [hmod]; norm_num)
            have hIntegral3 :
                (∫ t in Ioi (3 : ℝ), finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                  ∫ t in Ioi (3 : ℝ),
                    C * ((t - 1) * H.T .minus (t - 1)) := by
              apply MeasureTheory.integral_mono_ae hFinInt3
                (hShiftInt3.const_mul C)
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              simpa [ErrorSign.ofDepth_of_odd hOdd, ErrorSign.opposite] using hpoint3 t ht
            rw [MeasureTheory.integral_const_mul, hShiftEq3, hWeightEq3] at hIntegral3
            have hAtThreeSlack :
                3 * finiteSourceLayer 1 2 N 3 ≤ C * (1 - δ) := by
              rw [hFinTail3]
              simpa [δ] using hIntegral3
            have hsign : ErrorSign.ofDepth N = .plus :=
              ErrorSign.ofDepth_of_odd hOdd
            have hhatx := hH.initial_plus x (by linarith) (by norm_num; exact hx3)
            have hweightedx : x ^ 2 * H.T .plus x = 1 := by
              norm_num [weightedHat] at hhatx ⊢
              exact hhatx
            calc
              x * finiteSourceLayer 1 2 N x =
                  (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := hsource
              _ ≤ (3 - x) + C * (1 - δ) := add_le_add (le_refl _) hAtThreeSlack
              _ ≤ 2 + C * (1 - δ) := by linarith
              _ ≤ C := by nlinarith
              _ = C * (x ^ 2 * H.T .plus x) := by rw [hweightedx, mul_one]
              _ = C * x ^ 2 * H.T (ErrorSign.ofDepth N) x := by rw [hsign]; ring
          · apply high_bound x
            rw [hmod]
            norm_num
            exact le_of_not_ge hx3

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12QDEnvelopePointwise

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

noncomputable def caseISigma12QDFixedFactor
    (H : Section13HatLayers) (N : ℕ) (Δ s : ℝ) : ℝ :=
  (s / (s - 1)) ^ Δ *
    (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
      H.T (ErrorSign.ofDepth N) s)

set_option maxHeartbeats 1600000 in

theorem caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (N : ℕ) {D d Δ s : ℝ} (hD : 1 < D) (hs : 2 ≤ s) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ s ≤
      caseISigma12QDFixedFactor H N Δ s * errorEnvelope H N D d s := by
  let sign := ErrorSign.ofDepth N
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hz : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := zero_le_one.trans hbase
  have hpow :
      (1 + s ^ d / Real.log D) ^ (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s := by
    exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hTcur : 0 < H.T sign s := hH.positive sign s hs0
  have hTcur_ne : H.T (ErrorSign.ofDepth N) s ≠ 0 := by
    simpa [sign] using hTcur.ne'
  have hTdelay : 0 ≤ H.T sign.opposite (s - 1) :=
    (hH.positive sign.opposite (s - 1) hsm0).le
  have hratio : 0 ≤ (s / (s - 1)) ^ Δ :=
    Real.rpow_nonneg (div_nonneg hs0.le hsm0.le) _
  have hcore :
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s * s := by
    calc
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
          (1 + s ^ d / Real.log D) ^ s * (s - 1) :=
        mul_le_mul_of_nonneg_right hpow hsm0.le
      _ ≤ (1 + s ^ d / Real.log D) ^ s * s :=
        mul_le_mul_of_nonneg_left (by linarith)
          (Real.rpow_nonneg hbase0 s)
  unfold qD errorEnvelope Section13HatLayers.kappaHat
  dsimp [caseISigma12QDFixedFactor, sign]
  norm_num [Real.rpow_one]
  have hscaled := mul_le_mul_of_nonneg_right hcore (mul_nonneg hTdelay hratio)
  calc
    (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) *
          (s / (s - 1)) ^ Δ =
        ((1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1)) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := by ring
    _ ≤ ((1 + s ^ d / Real.log D) ^ s * s) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := hscaled
    _ = ((s / (s - 1)) ^ Δ *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
            H.T (ErrorSign.ofDepth N) s)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            H.T (ErrorSign.ofDepth N) s) := by
      have hcancel :
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
              H.T (ErrorSign.ofDepth N) s) *
            H.T (ErrorSign.ofDepth N) s =
          H.T (ErrorSign.ofDepth N).opposite (s - 1) :=
        div_mul_cancel₀ _ hTcur_ne
      rw [show ((s / (s - 1)) ^ Δ *
              (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s)) *
            ((1 + s ^ d / Real.log D) ^ s * s *
              H.T (ErrorSign.ofDepth N) s) =
          ((1 + s ^ d / Real.log D) ^ s * s * (s / (s - 1)) ^ Δ) *
            ((H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s) *
              H.T (ErrorSign.ofDepth N) s) by ring, hcancel]
      ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerDepthFourMass

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

private theorem wu237_supportedBelow_pos {S : BoundingSieve} {z p : ℕ}
    (hp : p ∈ suzukiSupportedBelow S z) : 0 < p := by
  have hpP : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hp).1
  exact (Nat.prime_of_mem_primeFactors hpP).pos

theorem suzukiSourceV_odd_succ_eq_upper_only
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n) (hodd : Odd (n + 1)) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2.2 hodd⟩
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpUpper hpNotCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S z :=
      (Finset.mem_filter.mp hpUpper).1
    have hpPos := wu237_supportedBelow_pos hpSupport
    have hUpper : p ^ 3 < D := (Finset.mem_filter.mp hpUpper).2
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mp hpSupport, hLower, fun _ => hUpper⟩
    have hvanish : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hceil : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hpPos).2 hceil
      have hDceil : D ≤ p * (D ⌈/⌉ p) :=
        (ceilDiv_le_iff_le_mul hpPos).1 le_rfl
      have hpowsucc : p * p ^ (n + 2) = p ^ ((n + 1) + 2) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ ((n + 1) + 2) := rfl
      rw [hpowsucc] at hmul
      exact hLowerFails (hDceil.trans hmul.le)
    rw [suzukiSourceV_eq_zero_of_pow_le S hn hvanish, mul_zero]

noncomputable def lowerRosserBoundaryLayerMass (S : BoundingSieve) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
        S.nu q * sourceDiscreteEuler S q
  | n + 2, D, z =>
      ∑ p ∈ if Odd (n + 2) then
          (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D)
        else suzukiSupportedBelow S z,
        S.nu p * lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ p) p

theorem suzukiSourceV_eq_lowerRosserBoundaryLayerMass
    (S : BoundingSieve) (n D z : ℕ) (hn : 0 < n) :
    suzukiSourceV S n D z = lowerRosserBoundaryLayerMass S n D z := by
  induction n using Nat.strong_induction_on generalizing D z with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp [lowerRosserBoundaryLayerMass, suzukiSourceV_one]
          | succ n =>
              have hstep (prime : ℕ) :
                  suzukiSourceV S (n + 1) (D ⌈/⌉ prime) prime =
                    lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ prime) prime :=
                ih (n + 1) (by omega) (D ⌈/⌉ prime) prime (by omega)
              by_cases hodd : Odd (n + 2)
              · rw [suzukiSourceV_odd_succ_eq_upper_only S (by omega) hodd]
                simp only [lowerRosserBoundaryLayerMass, ite_eq_left hodd, hstep]
              · rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
                    (fun h => (hodd h).elim)]
                simp only [lowerRosserBoundaryLayerMass, ite_eq_right hodd, hstep]

noncomputable def lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) : ℝ :=
  lowerRosserBoundaryLayerMass S (2 * (m + 1)) D z

theorem suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiSourceV S (2 * (m + 1)) D z =
      lowerRosserEvenBoundaryLayerMass S m D z := by
  unfold lowerRosserEvenBoundaryLayerMass
  exact suzukiSourceV_eq_lowerRosserBoundaryLayerMass S _ D z (by omega)

theorem suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiActualT S (2 * m) D z =
      ∑ k ∈ Finset.range m, lowerRosserEvenBoundaryLayerMass S k D z := by
  induction m with
  | zero => simp [suzukiActualT]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        suzukiActualT_add_two,
        show 2 * m + 2 = 2 * (m + 1) by omega,
        suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass,
        ih]
      simp [Finset.sum_range_succ, add_comm]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Rosser.LowerRosserSuzukiActualBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def suzukiSupportedBelowList (S : BoundingSieve) (z : ℕ) : List ℕ :=
  (suzukiSupportedBelow S z).sort (· ≤ ·)

@[simp] theorem suzukiSupportedBelowList_toFinset (S : BoundingSieve) (z : ℕ) :
    (suzukiSupportedBelowList S z).toFinset = suzukiSupportedBelow S z := by
  exact Finset.sort_toFinset _ _

private theorem wu238_foldr_insert_empty_eq_toFinset : ∀ qs : List ℕ,
    qs.foldr insert ∅ = qs.toFinset
  | [] => by simp
  | q :: qs => by simp [wu238_foldr_insert_empty_eq_toFinset qs]

private theorem wu238_lowerRosserBoundaryAccum_list_expansion
    (nu : ℕ → ℝ) (D : ℕ) : ∀ qs : List ℕ,
    qs.Nodup → qs.Pairwise (· < ·) →
    lowerRosserBoundaryAccum nu D ∅ qs =
      ∑ q ∈ qs.toFinset,
        nu q * (∏ r ∈ qs.toFinset.filter (fun r => r < q), (1 - nu r)) *
          lowerRosserBoundaryMass nu D q
            (qs.toFinset.filter (fun r => q < r))
  | [], _, _ => by simp [lowerRosserBoundaryAccum]
  | q :: qs, hnodup, hsorted => by
      have hn := List.nodup_cons.mp hnodup
      have hs := List.pairwise_cons.mp hsorted
      rw [lowerRosserBoundaryAccum,
        wu238_lowerRosserBoundaryAccum_list_expansion nu D qs hn.2 hs.2]
      have hqnot : q ∉ qs.toFinset := by simpa using hn.1
      simp only [List.toFinset_cons]
      have hlt : ∀ r ∈ qs.toFinset, q < r := by
        intro r hr
        exact hs.1 r (by simpa using hr)
      have hqPrefix : (insert q qs.toFinset).filter (fun r => r < q) = ∅ := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · omega
          · exact False.elim ((Nat.not_lt_of_ge (hlt r hr).le) hrq)
        · intro h
          simp at h
      have hqSuffix : (insert q qs.toFinset).filter (fun r => q < r) = qs.toFinset := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hqr⟩
          · omega
          · exact hr
        · intro hr
          exact ⟨Or.inr hr, hlt r hr⟩
      rw [Finset.sum_insert hqnot, hqPrefix, hqSuffix,
        wu238_foldr_insert_empty_eq_toFinset]
      simp only [Finset.prod_empty]
      have htail :
          (∑ r ∈ qs.toFinset,
            nu r * (∏ a ∈ (insert q qs.toFinset).filter (fun a => a < r),
              (1 - nu a)) *
              lowerRosserBoundaryMass nu D r
                ((insert q qs.toFinset).filter (fun a => r < a))) =
          (1 - nu q) *
            ∑ r ∈ qs.toFinset,
              nu r * (∏ a ∈ qs.toFinset.filter (fun a => a < r), (1 - nu a)) *
                lowerRosserBoundaryMass nu D r
                  (qs.toFinset.filter (fun a => r < a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hqr := hlt r hr
        have hqnotPrefix : q ∉ qs.toFinset.filter (fun a => a < r) := by simp [hn.1]
        have hprefix :
            (insert q qs.toFinset).filter (fun a => a < r) =
              insert q (qs.toFinset.filter (fun a => a < r)) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, har⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, har⟩
          · rintro (rfl | ⟨ha, har⟩)
            · exact ⟨Or.inl rfl, hqr⟩
            · exact ⟨Or.inr ha, har⟩
        have hsuffix :
            (insert q qs.toFinset).filter (fun a => r < a) =
              qs.toFinset.filter (fun a => r < a) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hra⟩
            · exact False.elim ((Nat.not_lt_of_ge hqr.le) hra)
            · exact ⟨ha, hra⟩
          · rintro ⟨ha, hra⟩
            exact ⟨Or.inr ha, hra⟩
        rw [hprefix, hsuffix, Finset.prod_insert hqnotPrefix]
        ring
      rw [htail]
      ring

private theorem wu238_lowerRosserBoundaryMass_eq_sum_chains
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map nu).prod := by
  unfold lowerRosserBoundaryMass
  rw [← sum_lowerRosserBoundary_eq_sum_chains D q P nu]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact (lowerRosserBoundarySet_iff_cube_le
      (fun h => hqP (hsub h)) hqprime
      (fun p hp => hqmin p (hsub hp))).symm
  · intro s hs
    rfl

theorem lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ k ∈ Finset.range (P.card + 1),
        lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k := by
  rw [wu238_lowerRosserBoundaryMass_eq_sum_chains nu hqP hqprime hqmin]
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨k, hk, huniq⟩ := lowerRosserBoundaryChains_exists_unique_depth hl
  obtain ⟨hnodup, _, hlsub, _⟩ :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  have hkRange : k ∈ Finset.range (P.card + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j hj hjk
    simp only [ite_eq_right_iff]
    intro hjlen
    exact False.elim (hjk (huniq j hjlen))
  · intro hknot
    exact False.elim (hknot hkRange)

theorem lowerRosserBoundaryAccum_supportedBelow_eq_primeSum
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r)) := by
  classical
  rw [wu238_lowerRosserBoundaryAccum_list_expansion S.nu D
    (suzukiSupportedBelowList S z)
    (Finset.sort_nodup _ _) (Finset.sortedLT_sort _).pairwise,
    suzukiSupportedBelowList_toFinset]
  apply Finset.sum_congr rfl
  intro q hq
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  apply congrArg (fun x : ℝ => S.nu q * x *
    lowerRosserBoundaryMass S.nu D q
      ((suzukiSupportedBelow S z).filter (fun r => q < r)))
  unfold sourceDiscreteEuler
  apply Finset.prod_congr
  · unfold suzukiSupportedBelow
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrS, hrz⟩, hrq⟩
      exact ⟨hrS, hrq⟩
    · rintro ⟨hrS, hrq⟩
      exact ⟨⟨hrS, hrq.trans hqz⟩, hrq⟩
  · intro r hr
    rfl

noncomputable def lowerSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q * lowerSuzukiDiscreteKernel S D z k q

theorem ceilDiv_ceilDiv_eq {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hb).2
    apply (ceilDiv_le_iff_le_mul ha).2
    rw [← mul_assoc]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).1 le_rfl
  · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).2
    rw [mul_assoc]
    exact (ceilDiv_le_iff_le_mul ha).1
      ((ceilDiv_le_iff_le_mul hb).1 le_rfl)

private theorem wu238_lowerRosserEvenBoundaryLayerMass_succ_pair
    (S : BoundingSieve) (k D z : ℕ) :
    lowerRosserEvenBoundaryLayerMass S (k + 1) D z =
      ∑ p₀ ∈ suzukiSupportedBelow S z,
        S.nu p₀ *
          ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
              (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
            S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
              ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ := by
  unfold lowerRosserEvenBoundaryLayerMass
  rw [show 2 * (k + 1 + 1) = (2 * k + 2) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [ite_eq_right (show ¬ Odd (2 * k + 2 + 2) from
    Nat.not_odd_iff_even.mpr
      (show Even (2 * k + 2 + 2) from ⟨k + 2, by omega⟩))]
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  congr 1
  rw [show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [ite_eq_left (show Odd (2 * k + 1 + 2) from ⟨k + 1, by omega⟩)]
  rfl

theorem lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hzD : z ≤ D) :
    lowerRosserEvenBoundaryLayerMass S k D z =
      lowerSuzukiUnnormalizedLayer S D z k := by
  induction k using Nat.strong_induction_on generalizing D z with
  | ind k ih =>
      cases k with
      | zero =>
          classical
          unfold lowerRosserEvenBoundaryLayerMass lowerSuzukiUnnormalizedLayer
          simp only [lowerRosserBoundaryLayerMass, ite_eq_right (by norm_num : ¬ Odd 2)]
          simp_rw [Finset.mul_sum]
          have hreindex :
              (∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S p).filter
                    (fun q => D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q)) =
              ∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S z).filter
                    (fun q => q < p ∧ D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q) := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr
            · ext q
              simp only [suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hqS, hqp⟩, hDq⟩
                exact ⟨⟨hqS, hqp.trans (Finset.mem_filter.mp hp).2⟩, hqp, hDq⟩
              · rintro ⟨⟨hqS, hqz⟩, hqp, hDq⟩
                exact ⟨⟨hqS, hqp⟩, hDq⟩
            · intro q hq
              rfl
          rw [hreindex]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          have hqprime : q.Prime :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hqnot : q ∉ (suzukiSupportedBelow S z).filter (fun p => q < p) := by simp
          have hqmin : ∀ p ∈ (suzukiSupportedBelow S z).filter (fun p => q < p), q ≤ p := by
            intro p hp
            exact (Finset.mem_filter.mp hp).2.le
          rw [lowerSuzukiDiscreteKernel,
            lowerRosserBoundaryChainsFixedPairDepth0Density_zero
              S.nu hqnot hqprime hqmin]
          have hcarrier :
              (suzukiSupportedBelow S z).filter
                  (fun p => q < p ∧ D ⌈/⌉ p ≤ q ^ 3) =
                ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
                  (fun p => p < D ∧ D ≤ p * q ^ 3) := by
            ext p
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpSupport, hqp, hceil⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              have hpD : p < D :=
                (Finset.mem_filter.mp hpSupport).2.trans_le hzD
              exact ⟨⟨hpSupport, hqp⟩, hpD,
                (ceilDiv_le_iff_le_mul hp0).1 hceil⟩
            · rintro ⟨⟨hpSupport, hqp⟩, hpD, hmul⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              exact ⟨hpSupport, hqp, (ceilDiv_le_iff_le_mul hp0).2 hmul⟩
          rw [← Finset.sum_filter, hcarrier, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
      | succ k =>
          classical
          rw [wu238_lowerRosserEvenBoundaryLayerMass_succ_pair]
          have hleft :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
                      ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            congr 1
            apply Finset.sum_congr rfl
            intro p₁ hp₁
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
            have hp₁bound : p₁ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
              by_contra hn
              have hceil : (D ⌈/⌉ p₀) ⌈/⌉ p₁ ≤ p₁ :=
                (Nat.lt_of_not_ge hn).le
              have hsmall := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hceil
              have hlarge := (Finset.mem_filter.mp hp₁).2
              nlinarith [hp₁prime.two_le]
            rw [ih k (Nat.lt_succ_self k) ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hp₁bound,
              ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]
          rw [hleft]
          have hcanonical :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                        S.nu q * sourceDiscreteEuler S q *
                          lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            apply congrArg (fun x : ℝ => S.nu p₀ * x)
            apply Finset.sum_congr
            · apply Finset.ext
              intro p₁
              simp only [Finset.mem_filter, suzukiSupportedBelow]
              have hcut : p₁ ^ 3 < D ⌈/⌉ p₀ ↔ p₀ * p₁ ^ 3 < D := by
                rw [← not_le, ceilDiv_le_iff_le_mul hp₀pos]
                omega
              constructor
              · rintro ⟨⟨hp₁S, hp₁p₀⟩, hceil⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩, hp₁p₀, hcut.mp hceil⟩
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, hprod⟩
                exact ⟨⟨hp₁S, hp₁p₀⟩, hcut.mpr hprod⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2.1
              have hp₁z : p₁ < z :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              unfold lowerSuzukiUnnormalizedLayer
              apply congrArg (fun x : ℝ => S.nu p₁ * x)
              apply Finset.sum_congr
              · apply Finset.ext
                intro q
                simp only [Finset.mem_filter, suzukiSupportedBelow]
                constructor
                · intro hq
                  rcases hq with ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩, hqp₁⟩
                · intro hq
                  rcases hq with ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
              · intro q hq
                rfl
          rw [hcanonical]
          unfold lowerSuzukiUnnormalizedLayer
          have hswapInner (p₀ : ℕ) :
              (∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                    (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                S.nu p₁ *
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                    S.nu q * sourceDiscreteEuler S q *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) =
              ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                      (fun p => q < p)).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            calc
              _ = ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  simp_rw [Finset.mul_sum]
              _ = ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  apply Finset.sum_comm'
                  intro p₁ q
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
                    exact ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩,
                      hqz, hqp₁.trans hp₁p₀⟩
                  · rintro ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩, hqz, hqp₀⟩
                    exact ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
              _ = _ := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p₁ hp₁
                  ring
          simp_rw [hswapInner]
          have hright :
              (∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  lowerSuzukiDiscreteKernel S D z (k + 1) q) =
              ∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₀ * S.nu p₁ *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [lowerSuzukiDiscreteKernel_succ S hq k]
          rw [hright]
          calc
            _ = ∑ p₀ ∈ suzukiSupportedBelow S z,
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                simp_rw [Finset.mul_sum]
            _ = ∑ q ∈ suzukiSupportedBelow S z,
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                apply Finset.sum_comm'
                intro p₀ q
                simp only [Finset.mem_filter]
                tauto
            _ = _ := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₀ hp₀
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₁ hp₁
                ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Rosser.LowerRosserAccumulatorNormalization

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

private theorem wu242_lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p)
    (hk : P.card < k) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k = 0 := by
  classical
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  apply Finset.sum_eq_zero
  intro l hl
  have hl' := Finset.mem_filter.mp hl
  have hnodup : l.Nodup :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl'.1 |>.1
  have hlsub : l.toFinset ⊆ P := by
    unfold lowerRosserBoundaryChains at hl'
    obtain ⟨s, hs, hsort⟩ := Finset.mem_image.mp hl'.1
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    simpa [← hsort] using hsub
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  omega

private theorem wu242_lowerRosserBoundaryMass_eq_sum_commonPairDepth
    (S : BoundingSieve) {D z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    lowerRosserBoundaryMass S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiDiscreteKernel S D z k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqprime : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqP : q ∉ P := by simp [P]
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  rw [lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    S.nu hqP hqprime hqmin]
  have hsub : P ⊆ suzukiSupportedBelow S z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcard : P.card + 1 ≤ (suzukiSupportedBelow S z).card + 1 := by
    exact Nat.succ_le_succ (Finset.card_le_card hsub)
  apply Finset.sum_subset (Finset.range_mono hcard)
  intro k hkGlobal hkLocal
  have hklt : P.card < k := by
    simp only [Finset.mem_range] at hkGlobal hkLocal
    omega
  change lowerSuzukiDiscreteKernel S D z k q = 0
  unfold lowerSuzukiDiscreteKernel
  exact wu242_lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    S.nu hqP hqprime hqmin hklt

theorem lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiUnnormalizedLayer S D z k := by
  classical
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_primeSum]
  calc
    (∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r))) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
            lowerSuzukiDiscreteKernel S D z k q) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [wu242_lowerRosserBoundaryMass_eq_sum_commonPairDepth S hq]
    _ = ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiUnnormalizedLayer S D z k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold lowerSuzukiUnnormalizedLayer
            rfl

theorem sourceDiscreteEuler_mul_suzukiSuffixRatio
    (S : BoundingSieve) {z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    sourceDiscreteEuler S z * suzukiSuffixRatio S z q =
      sourceDiscreteEuler S q := by
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  have hreal := suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S
    (show (q : ℝ) < (z : ℝ) by exact_mod_cast hqz)
  have hVz : suzukiVProduct S (z : ℝ) = sourceDiscreteEuler S z := by
    unfold suzukiVProduct sourceDiscreteEuler suzukiSupportedBelow
    congr 1
    ext p
    simp
  have hratio : suzukiLocalRatio S (q : ℝ) (z : ℝ) =
      suzukiSuffixRatio S z q := by
    rw [suzukiLocalRatio_nat_right S z (by positivity : (0 : ℝ) ≤ (q : ℝ))]
    norm_num
  simpa [hVz, hratio] using hreal

theorem lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer
    (S : BoundingSieve) (D z k : ℕ) :
    lowerSuzukiUnnormalizedLayer S D z k =
      sourceDiscreteEuler S z * lowerSuzukiNormalizedLayer S D 0 z k := by
  classical
  rw [lowerSuzukiNormalizedLayer_eq_primeSum]
  simp only [Nat.zero_le, Finset.filter_true]
  rw [Finset.mul_sum]
  unfold lowerSuzukiUnnormalizedLayer
  apply Finset.sum_congr rfl
  intro q hq
  rw [← sourceDiscreteEuler_mul_suzukiSuffixRatio S hq]
  ring

theorem lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]

theorem suzukiActualT_even_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * m) D z =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range m, lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer S D z k hzD,
    lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]

theorem suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    (S : BoundingSieve) (D z : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z =
      lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) := by
  rw [suzukiActualT_even_eq_euler_mul_sum_normalizedLayers S D z _ hzD,
    lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaElementaryHead

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

private lemma wu446_fixed_gap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  let x : ℝ := 1 - 1 / (M + 2)
  have hMpos : 0 < M := by linarith
  have hMp2 : 0 < M + 2 := by linarith
  have hx0 : 0 < x := by
    dsimp [x]
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have hx1 : x < 1 := by
    dsimp [x]
    have : 0 < 1 / (M + 2) := one_div_pos.mpr hMp2
    linarith
  have hp0 : 0 ≤ gap / 2 := by positivity
  have hp1 : 0 ≤ 1 - gap / 2 := by linarith
  have hweights : gap / 2 + (1 - gap / 2) = 1 := by ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hp0 hp1 hx0.le (show 0 ≤ (1 : ℝ) by norm_num) hweights
  rw [Real.one_rpow, mul_one] at hamgm
  have hlinear : x ^ (gap / 2) ≤ 1 - gap / (2 * (M + 2)) := by
    calc
      x ^ (gap / 2) ≤ (gap / 2) * x + (1 - gap / 2) * 1 := hamgm
      _ = 1 - gap / (2 * (M + 2)) := by
        dsimp [x]
        field_simp [ne_of_gt hMp2]
        ring
  have hstrict : 1 - gap / (2 * (M + 2)) < 1 - gap / (4 * M) := by
    rw [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hMpos)
      (mul_pos (by norm_num) hMp2)]
    nlinarith
  exact hlinear.trans_lt hstrict

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end
