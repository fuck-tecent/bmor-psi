import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AuxiliaryCutoff
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DyadicSwitchDesign
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowSelbergUpper

open Filter Finset

namespace Dyadic2k.RI
noncomputable section

def designedLower (η : ℝ) (sL sU : ℕ → ArithmeticFunction ℝ) (k d : ℕ) : ℝ :=
  let Q := largeRosserPrimes (dyadicFloorPower η k) (cutoffLo k)
  let D := dyadicFloorPower design k
  presievedLower (sL k) (sU k) (rosserArithmeticWeight Q D false)
    (rosserArithmeticWeight Q D true) d

def designedFirstUpper (η : ℝ) (sU : ℕ → ArithmeticFunction ℝ) (k q d : ℕ) : ℝ :=
  let Q := largeRosserPrimes (dyadicFloorPower η k) (cutoffLo k)
  firstSwitchUpper k (fun j => presievedUpper (sU k)
    (rosserArithmeticWeight Q (firstSwitchLevel k j) true)) q d

def designedSecondUpper (k : ℕ) : ℕ → ℕ → ℝ := narrowSelbergUpper (lowLevel k)

theorem firstSwitchLevel_le_design (k j : ℕ) :
    firstSwitchLevel k j ≤ dyadicFloorPower design k := Nat.div_le_self _ _

theorem eventually_designedRosser_levels :
    ∀ᶠ k : ℕ in atTop, cutoffLo k ≤ dyadicFloorPower design k ∧
      (∀ j ∈ firstSwitchBins k, cutoffLo k ≤ firstSwitchLevel k j) ∧
      ∀ p < cutoffLo k, p ^ 2 ≤ dyadicFloorPower design k := by
  have hgap : 0 < design - middle - a := by norm_num [design, middle, b, a]
  have hs := (tendsto_rpow_atTop hgap).comp dyadicCast_tendsto_atTop
  have hsq := eventually_power_floor_dominates (c := 2 * a) (d := design)
    (by norm_num [a]) (by norm_num [a, design])
  filter_upwards [hs.eventually_ge_atTop (16 : ℝ), eventually_firstSwitchLevels_lower_bound,
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ), hsq] with k hs hD hp hsq
  let H : ℝ := (2 ^ k : ℕ)
  have hp0 : 0 < H := zero_lt_one.trans_le hp
  have hL : ∀ j ∈ firstSwitchBins k, cutoffLo k ≤ firstSwitchLevel k j := by
    intro j hj
    apply Nat.ceil_le.mpr
    change H ^ a ≤ _
    refine le_trans ?_ (hD j hj)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ ≤ H ^ a * H ^ (design - middle - a) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [← Real.rpow_add hp0, show a + (design - middle - a) = design - middle by ring]
  refine ⟨(hL 0 (mem_range.mpr (Nat.zero_lt_succ _))).trans (firstSwitchLevel_le_design k 0),
    hL, ?_⟩
  intro p hpz
  have hpa : (p : ℝ) ≤ H ^ a := (Nat.lt_ceil.mp hpz).le
  have hp2 : (p : ℝ) ^ 2 ≤ (dyadicFloorPower design k : ℝ) := by
    calc
      _ ≤ (H ^ a) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpa 2
      _ = H ^ (2 * a) := by rw [← Real.rpow_mul_natCast hp0.le]; push_cast; ring_nf
      _ ≤ _ := hsq
  exact_mod_cast hp2

theorem designedRosser_primes {η : ℝ} {k : ℕ} :
    ∀ p ∈ largeRosserPrimes (dyadicFloorPower η k) (cutoffLo k),
      p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ η) ≤ p ∧ p ≤ 2 ^ k := by
  intro p hp
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
  obtain ⟨hcut, hpr⟩ := mem_filter.mp hin
  have hsmall : dyadicFloorPower η k < p := by
    by_contra! h
    exact hout (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), hpr⟩)
  have hz : p < cutoffLo k := by have h := mem_range.mp hcut; omega
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  refine ⟨hpr.1, (Nat.lt_of_floor_lt hsmall).le, ?_⟩
  apply Nat.le_of_lt
  have hpH : (p : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    refine (Nat.lt_ceil.mp hz).trans_le ?_
    simpa [a] using Real.rpow_le_rpow_of_exponent_le hH (show a ≤ 1 by norm_num [a])
  exact_mod_cast hpH

theorem branch_of_inBand {k q : ℕ} (hq : inBand (cutoffLo k) (cutoffMid k) q) :
    Nat.log 2 q ∈ firstSwitchBins k :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hq.2.2.le))

private theorem designedUpper_local {σ η e : ℝ} {k : ℕ} (sL sU : ℕ → ArithmeticFunction ℝ)
    (hz₀ : 3 ≤ cutoffLo k) (hz : dyadicFloorPower η k < cutoffLo k)
    (hs : AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e (sL k) (sU k))
    (j : ℕ) (hD : cutoffLo k ≤ firstSwitchLevel k j) :
    let w := presievedUpper (sU k) (rosserArithmeticWeight
      (largeRosserPrimes (dyadicFloorPower η k) (cutoffLo k)) (firstSwitchLevel k j) true)
    (∀ n, ¬ (Odd n ∧ n ≤ dyadicFloorPower σ k * firstSwitchLevel k j) → w n = 0) ∧
    (∀ n, |w n| ≤ (n.divisors.card : ℝ)) ∧
    ∀ m, Odd m → roughIndicator (cutoffLo k) m ≤ divisorSum w m := by
  obtain ⟨hss, hb, hsL, hsU, hsp, _⟩ := hs
  obtain ⟨h₁, h₂, h₃, _⟩ := narrowPresievedRosser_weights _ _ _ _ _ (by omega) hz hD
    (by omega) le_rfl (sL k) (sU k) hsL hsU hss hb hsp
  exact ⟨fun n hn => (h₁ n hn).2, fun n => (h₂ n).2, fun m hm => (h₃ m hm).2⟩

theorem designedWeights_pointwise_support {σ η e : ℝ} {k : ℕ} (sL sU : ℕ → ArithmeticFunction ℝ)
    (hσ : σ + design ≤ 14 / 25) (hz₀ : 3 ≤ cutoffLo k) (hz : dyadicFloorPower η k < cutoffLo k)
    (hs : AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e (sL k) (sU k))
    (hMain : cutoffLo k ≤ dyadicFloorPower design k)
    (hSwitch : ∀ j ∈ firstSwitchBins k, cutoffLo k ≤ firstSwitchLevel k j)
    (hSelberg : ∀ q, inBand (cutoffMid k) (cutoffHi k) q →
      2 ≤ narrowSelbergRadius (lowLevel k) q ∧ narrowSelbergRadius (lowLevel k) q < cutoffLo k) :
    SieveWeightsSupported (lowLevel k) (sieveLevel k) (designedLower η sL sU k)
      (designedFirstUpper η sU k) (designedSecondUpper k) ∧
    SieveWeightsPointwise (cutoffLo k) (cutoffMid k) (cutoffHi k) (designedLower η sL sU k)
      (designedFirstUpper η sU k) (designedSecondUpper k) ∧
    (∀ n, |designedLower η sL sU k n| ≤ 3 * (n.divisors.card : ℝ)) ∧
      ∀ q n, |designedFirstUpper η sU k q n| ≤ (n.divisors.card : ℝ) := by
  classical
  have hlocal (j : ℕ) (hj : j ∈ firstSwitchBins k) :=
    designedUpper_local sL sU hz₀ hz hs j (hSwitch j hj)
  obtain ⟨hss, hb, hsL, hsU, hsp, _⟩ := hs
  obtain ⟨hL, hbL, hpL, _⟩ := narrowPresievedRosser_weights _ _ _ _ _ (by omega) hz hMain
    (by omega) (dyadicFloorPower_mul_le hσ k) (sL k) (sU k) hsL hsU hss hb hsp
  have hsU₁ : ∀ q d, ¬ (Odd d ∧ d ≤ sieveLevel k / q) → designedFirstUpper η sU k q d = 0 := by
    intro q d hd
    by_cases hq : inBand (cutoffLo k) (cutoffMid k) q
    · have hj := branch_of_inBand hq
      have hqmax := (firstSwitchBin_prime_bounds (show firstSwitchBin k (Nat.log 2 q) q from
        ⟨hq.2.1, hq.2.2, rfl⟩) hq.1.pos).1
      have hmul : q * (dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q)) ≤ sieveLevel k := by
        calc
          _ = dyadicFloorPower σ k * (q * firstSwitchLevel k (Nat.log 2 q)) := by ring
          _ ≤ dyadicFloorPower σ k * (binEnd (Nat.log 2 q) * firstSwitchLevel k (Nat.log 2 q)) := by gcongr
          _ ≤ _ := (Nat.mul_le_mul_left _ (firstSwitchLevel_product_le k _)).trans
            (dyadicFloorPower_mul_le hσ k)
      have hle : dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q) ≤ sieveLevel k / q :=
        (Nat.le_div_iff_mul_le hq.1.pos).mpr (by simpa [Nat.mul_comm] using hmul)
      have h := (hlocal _ hj).1 d (fun h => hd ⟨h.1, h.2.trans hle⟩)
      simpa only [designedFirstUpper, firstSwitchUpper, ite_eq_left hq] using h
    · simp [designedFirstUpper, firstSwitchUpper, hq]
  refine ⟨⟨fun n hn => (hL n hn).1, hsU₁, narrowSelbergUpper_supported _⟩, ?_,
    fun n => (hbL n).1, ?_⟩
  · refine ⟨fun m hm => (hpL m hm).1, ?_, ?_⟩
    · intro m hm q hq
      obtain ⟨hpm, hband⟩ := mem_filter.mp hq
      have hpm' := Nat.mem_primeFactors.mp hpm
      have hq' : inBand (cutoffLo k) (cutoffMid k) q := ⟨hpm'.1, hband⟩
      have hod : Odd (m / q) := (Nat.odd_mul.mp (by rwa [Nat.mul_div_cancel' hpm'.2.1] :
        Odd (q * (m / q)))).2
      have h := (hlocal _ (branch_of_inBand hq')).2.2 _ hod
      convert h using 1
      congr 1
      funext d
      simp [designedFirstUpper, firstSwitchUpper, hq']
    · intro m _ q hq
      obtain ⟨hpm, hband⟩ := mem_filter.mp hq
      have hs := hSelberg q ⟨(Nat.mem_primeFactors.mp hpm).1, hband⟩
      exact narrowSelbergUpper_majorizes hs.1 hs.2
  · intro q n
    by_cases hq : inBand (cutoffLo k) (cutoffMid k) q
    · simpa only [designedFirstUpper, firstSwitchUpper, ite_eq_left hq] using
        (hlocal _ (branch_of_inBand hq)).2.1 n
    · simp [designedFirstUpper, firstSwitchUpper, hq]

end
end Dyadic2k.RI
