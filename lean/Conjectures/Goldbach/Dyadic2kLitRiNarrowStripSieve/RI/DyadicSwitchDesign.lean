import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunBlocks
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserBox
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels

namespace Dyadic2k.RI
noncomputable section

open Filter Finset

def firstSwitchBin (k j q : ℕ) : Prop :=
  cutoffLo k ≤ q ∧ q < cutoffMid k ∧ Nat.log 2 q = j

def firstSwitchBins (k : ℕ) : Finset ℕ := range (Nat.log 2 (cutoffMid k) + 1)

def firstSwitchLevel (k j : ℕ) : ℕ := dyadicFloorPower design k / binEnd j

open scoped Classical in
def firstSwitchUpper (k : ℕ) (w : ℕ → ArithmeticFunction ℝ) (q d : ℕ) : ℝ :=
  if inBand (cutoffLo k) (cutoffMid k) q then w (Nat.log 2 q) d else 0

theorem firstSwitchCoeff_eq_sum (k : ℕ) (w : ℕ → ArithmeticFunction ℝ) (r : ℕ) :
    switchCoeff (cutoffLo k) (cutoffMid k) (firstSwitchUpper k w) r =
      ∑ j ∈ firstSwitchBins k, (mark (firstSwitchBin k j) * w j) r := by
  apply switchCoeff_eq_sum_of_bins
  · intro q hprime hlo hhi
    refine ⟨Nat.log 2 q, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hhi.le)),
      ⟨hlo, hhi, rfl⟩, fun j _ hj => hj.2.2.symm, ?_⟩
    intro d
    exact ite_eq_left (show inBand (cutoffLo k) (cutoffMid k) q from ⟨hprime, hlo, hhi⟩)
  · intro j _ q hq
    exact ⟨hq.1, hq.2.1⟩

theorem firstSwitchBin_prime_bounds {k j q : ℕ} (h : firstSwitchBin k j q) (hq : 0 < q) :
    q ≤ binEnd j ∧ binEnd j ≤ 2 * q := by
  rw [← h.2.2]
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le, ?_⟩
  unfold binEnd
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')

theorem dyadicFloorPower_mul_le {a b c : ℝ} (hab : a + b ≤ c) (k : ℕ) :
    dyadicFloorPower a k * dyadicFloorPower b k ≤ dyadicFloorPower c k := by
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hp0 := zero_lt_one.trans_le hp
  change ⌊H ^ a⌋₊ * ⌊H ^ b⌋₊ ≤ ⌊H ^ c⌋₊
  apply (Nat.le_floor_iff (by positivity)).mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ H ^ a * H ^ b := mul_le_mul (Nat.floor_le (by positivity))
      (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp0]; exact Real.rpow_le_rpow_of_exponent_le hp hab

theorem firstSwitchLevel_product_le (k j : ℕ) :
    binEnd j * firstSwitchLevel k j ≤ dyadicFloorPower design k := by
  unfold firstSwitchLevel
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem firstSwitchUpper_support {k : ℕ} (w : ℕ → ArithmeticFunction ℝ) {σ : ℝ}
    (hσ : σ + design ≤ 14 / 25)
    (hw : ∀ j d, ¬ (Odd d ∧ d ≤ dyadicFloorPower σ k * firstSwitchLevel k j) → w j d = 0) :
    ∀ q d, ¬ (Odd d ∧ d ≤ sieveLevel k / q) → firstSwitchUpper k w q d = 0 := by
  classical
  intro q d hnot
  unfold firstSwitchUpper
  split
  · next hq =>
    apply hw
    intro hd
    have hqbin : firstSwitchBin k (Nat.log 2 q) q := ⟨hq.2.1, hq.2.2, rfl⟩
    have hqmax := (firstSwitchBin_prime_bounds hqbin hq.1.pos).1
    have hf := firstSwitchLevel_product_le k (Nat.log 2 q)
    have hD := dyadicFloorPower_mul_le hσ k
    have hprod : d * q ≤ sieveLevel k := by
      calc
        _ ≤ (dyadicFloorPower σ k * firstSwitchLevel k (Nat.log 2 q)) * binEnd (Nat.log 2 q) :=
          Nat.mul_le_mul hd.2 hqmax
        _ = dyadicFloorPower σ k * (binEnd (Nat.log 2 q) * firstSwitchLevel k (Nat.log 2 q)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ hf).trans hD
    exact hnot ⟨hd.1, (Nat.le_div_iff_mul_le hq.1.pos).mpr hprod⟩
  · rfl

theorem firstSwitchLevel_near_quotient {k q : ℕ} (hq : 0 < q)
    (hX : 8 * (q : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ design) :
    let H : ℝ := (2 ^ k : ℕ)
    H ^ design / (8 * (q : ℝ)) ≤ (firstSwitchLevel k (Nat.log 2 q) : ℝ) ∧
      (firstSwitchLevel k (Nat.log 2 q) : ℝ) ≤ H ^ design / (q : ℝ) := by
  let H : ℝ := (2 ^ k : ℕ)
  let U := binEnd (Nat.log 2 q)
  have hU : 0 < U := by unfold U binEnd; positivity
  have hqb : q ≤ U ∧ U ≤ 2 * q := by
    refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le, ?_⟩
    dsimp only [U, binEnd]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hX' : (1 : ℝ) ≤ H ^ design := by linarith [(by exact_mod_cast (Nat.succ_le_of_lt hq) : (1 : ℝ) ≤ q)]
  have hd := half_le_nat_floor hX'
  have hquot := FareyBrun.natDiv_le_div_le (dyadicFloorPower design k) U hU
  have hlo : H ^ design / (4 * (q : ℝ)) ≤ (dyadicFloorPower design k : ℝ) / U := by
    calc
      _ = (H ^ design / 2) / (2 * (q : ℝ)) := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (by positivity) hd hU' (by exact_mod_cast hqb.2)
  have hX'' : 2 ≤ H ^ design / (4 * (q : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * (q : ℝ))).mpr
    linarith
  have h := hlo.trans hquot.2
  change H ^ design / (8 * (q : ℝ)) ≤ ((dyadicFloorPower design k / U : ℕ) : ℝ) ∧
    ((dyadicFloorPower design k / U : ℕ) : ℝ) ≤ H ^ design / (q : ℝ)
  constructor
  · rw [show H ^ design / (8 * (q : ℝ)) = (H ^ design / (4 * (q : ℝ))) / 2 by field_simp; norm_num]
    linarith
  · exact hquot.1.trans (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hq'
      (by exact_mod_cast hqb.1))

theorem firstSwitchBins_card_le (k : ℕ) : (firstSwitchBins k).card ≤ k + 1 := by
  let H : ℝ := (2 ^ k : ℕ)
  have h1 : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hMid : cutoffMid k ≤ 2 ^ k := by
    change ⌈H ^ middle⌉₊ ≤ 2 ^ k
    apply Nat.ceil_le.mpr
    change H ^ middle ≤ H
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [middle, b] : middle ≤ 1)).trans_eq (Real.rpow_one _)
  rw [firstSwitchBins, card_range]
  have hlog : Nat.log 2 (cutoffMid k) ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right hMid
  rw [Nat.log_pow (by norm_num : (1 : ℕ) < 2)] at hlog
  omega

theorem firstSwitchBinEnd_le {k j : ℕ} (hj : j ∈ firstSwitchBins k) :
    (binEnd j : ℝ) ≤ 4 * (((2 ^ k : ℕ) : ℝ) ^ middle) := by
  let H : ℝ := (2 ^ k : ℕ)
  have h1 : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hpow : 1 ≤ H ^ middle := Real.one_le_rpow h1 (by norm_num [middle, b])
  have hm : cutoffMid k ≠ 0 := by
    change ⌈H ^ middle⌉₊ ≠ 0
    exact (Nat.lt_ceil.mpr (by linarith : (0 : ℝ) < H ^ middle)).ne'
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpow' := (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hj').trans (Nat.pow_log_le_self 2 hm)
  have hBin : binEnd j ≤ 2 * cutoffMid k := by
    unfold binEnd
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hpow'
  have hcut := Nat.ceil_lt_add_one (zero_le_one.trans hpow)
  have hcast : (cutoffMid k : ℝ) ≤ 2 * H ^ middle := by
    change (⌈H ^ middle⌉₊ : ℝ) ≤ 2 * H ^ middle
    linarith
  have hBin' : (binEnd j : ℝ) ≤ 2 * (cutoffMid k : ℝ) := by exact_mod_cast hBin
  linarith

theorem eventually_firstSwitchLevels_lower_bound :
    ∀ᶠ k : ℕ in atTop, ∀ j ∈ firstSwitchBins k,
      ((2 ^ k : ℕ) : ℝ) ^ (design - middle) / 16 ≤ (firstSwitchLevel k j : ℝ) := by
  have hincr : 0 < design - middle := by norm_num [design, middle, b]
  have ht := (tendsto_rpow_atTop hincr).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (16 : ℝ),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  intro j hj
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < binEnd j := by unfold binEnd; positivity
  have hdiv := FareyBrun.natDiv_le_div_le (dyadicFloorPower design k) (binEnd j) hb
  have hlow : H ^ (design - middle) / 8 ≤ (dyadicFloorPower design k : ℝ) / binEnd j := by
    rw [Real.rpow_sub hp]
    calc
      _ = (H ^ design / 2) / (4 * H ^ middle) := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (by positivity)
        (half_le_nat_floor (Real.one_le_rpow hH (by norm_num [design])))
        (by exact_mod_cast hb) (firstSwitchBinEnd_le hj)
  have h := hlow.trans hdiv.2
  change 16 ≤ H ^ (design - middle) at hk
  change H ^ (design - middle) / 16 ≤ (↑(dyadicFloorPower design k / binEnd j : ℕ) : ℝ)
  linarith

end
end Dyadic2k.RI
