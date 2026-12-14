import Conjectures.Goldbach.OaildGoldRough.FI.UpperCount

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/UpperBlock.lean, Apache-2.0. -/

/-!
The upper weight is supported inside the fixed dyadic interval of
moduli. The expansion can therefore be evaluated using exactly the
two progression estimates, even though the target itself need not
be a power of two.
-/

noncomputable section
namespace FIGold
open Filter Finset
open Dyadic2k.RI (dyadicFloorPower oddModuli oddTotientMass)
open Goldbach.Dyadic2k.HighModulus

def upperT (k : ℕ) : ℕ := dyadicFloorPower (14 / 25) k

theorem upper_clog_tendsto : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_gt_atTop (2 ^ n)] with H hH
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hH).le

theorem upper_clog_bounds {H : ℕ} (hH : 1 < H) :
    2 ^ Nat.clog 2 H ≤ 2 * H ∧ H ≤ 2 ^ Nat.clog 2 H := by
  have hpos := Nat.clog_pos (by decide : 1 < 2) hH
  have hlt := Nat.pow_pred_clog_lt_self 2 hH
  refine ⟨?_, Nat.le_pow_clog (by decide) _⟩
  calc
    _ = 2 ^ (Nat.clog 2 H - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
    _ = 2 * 2 ^ (Nat.clog 2 H - 1) := pow_succ' _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 hlt.le

theorem upper_scale_le {H k : ℕ} (hH : 1 < H) (h1 : 2 ^ k ≤ 2 * H) (h2 : H ≤ 2 ^ k) :
    scale k ≤ 2 * ((H : ℝ) / Real.log H) := by
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH1
  have h := Real.log_le_log hH0 (by exact_mod_cast h2 : (H : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) ((Real.log_pos hH1).le.trans h)).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.log_pos hH1) h)

theorem upper_level {H k : ℕ} (hH : 1 ≤ H) (h2 : H ≤ 2 ^ k) :
    upperA H * upperD H ≤ upperT k := by
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₀ := zero_lt_one.trans_le h₁
  apply (Nat.le_floor_iff (by positivity)).mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ (H : ℝ) ^ (1 / 100000 : ℝ) * (H : ℝ) ^ (5299 / 10000 : ℝ) :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)
    _ ≤ (H : ℝ) ^ (14 / 25 : ℝ) := by
      rw [← Real.rpow_add h₀]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow h₀.le (by exact_mod_cast h2) (by norm_num)

theorem upperZ_lt_D : ∀ᶠ H : ℕ in atTop, upperZ H < upperD H := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5299/10000 - 2649/10000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 3, eventually_ge_atTop 1] with H hpow hH
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₀ := zero_lt_one.trans_le h₁
  have hz : (upperZ H : ℝ) < (H : ℝ) ^ (2649/10000 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hp := Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 2649/10000)
  apply Nat.le_floor
  rw [Nat.cast_succ]
  calc
    _ ≤ 3 * (H : ℝ) ^ (2649/10000 : ℝ) := by linarith
    _ ≤ (H : ℝ) ^ (5299/10000 - 2649/10000 : ℝ) * (H : ℝ) ^ (2649/10000 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [← Real.rpow_add h₀, sub_add_cancel]

theorem upperZ_small {η : ℝ} (hη : η < 1 / 100000) {H : ℕ} (hH : 1 ≤ H) :
    ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H := by
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le h₁
    (show η ≤ 2649 / 10000 by linarith)).trans (Nat.le_ceil _))

theorem upperW_bound {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ} (hs : UpperBrun η H s)
    {J : ℕ} (hJ : 1 ≤ J) (n : ℕ) : |upperW η H s n| ≤ (J + 1 : ℝ) * (n.divisors.card : ℝ) ^ J := by
  by_cases hn : n = 0
  · rw [hn]
    simp [show J ≠ 0 by omega]
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  exact (upperW_abs hs n).trans ((le_self_pow₀ hcard (show J ≠ 0 by omega)).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

private theorem upper_split_error (k H : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime H d) :
    weightedError (oddModuli (upperT k)) w (progressionError H) =
      weightedError (smallMods k H) w (progressionError H) +
      weightedError (largeMods k H) w (progressionError H) := by
  have hlow : lowCutoff k ≤ upperT k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hh (d : ℕ) : d ∈ largeMods k H ↔
      (lowCutoff k < d ∧ d ≤ upperT k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [largeMods, highModuli, oddInterval, lowCutoff, upperT, dyadicFloorPower,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ smallMods k H ↔
      (0 < d ∧ d ≤ lowCutoff k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [smallMods, mem_filter, mem_Ioc, and_assoc]
  have hdis : Disjoint (smallMods k H) (largeMods k H) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ smallMods k H ∪ largeMods k H ↔
      d ∈ oddModuli (upperT k) ∧ Nat.Coprime H d := by
    rw [mem_union, hl, hh, oddModuli, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨hd0, hd⟩, ho, hcop⟩ | ⟨⟨hd0, hd⟩, ho, hcop⟩)
      · exact ⟨⟨⟨hd0, hd.trans hlow⟩, ho⟩, hcop⟩
      · exact ⟨⟨⟨by omega, hd⟩, ho⟩, hcop⟩
    · rintro ⟨⟨⟨hd0, hd⟩, ho⟩, hcop⟩
      rcases le_or_gt d (lowCutoff k) with h|h
      · exact Or.inl ⟨⟨hd0, h⟩, ho, hcop⟩
      · exact Or.inr ⟨⟨h, hd⟩, ho, hcop⟩
  unfold weightedError
  rw [← sum_union hdis]
  symm
  refine sum_subset (fun d hd => ((hun d).mp hd).1) ?_
  intro d hd hnot
  have hw : w d = 0 := by
    by_contra hne
    exact hnot ((hun d).mpr ⟨hd, hc d hne⟩)
  rw [hw, zero_mul]

theorem upper_progression_identity {η : ℝ} {H k : ℕ} {s : ArithmeticFunction ℝ}
    (hs : UpperBrun η H s) (hH : 1 ≤ H) (h2 : H ≤ 2 ^ k) :
    upperSum H (upperW η H s) =
      (H : ℝ) * oddTotientMass (upperT k) (upperW η H s) +
        (weightedError (smallMods k H) (upperW η H s) (progressionError H) +
        weightedError (largeMods k H) (upperW η H s) (progressionError H)) := by
  rw [← upper_split_error k H _ (fun _ hd => upperW_coprime hs hd)]
  exact upper_expansion H _ _ (fun _ hd => upperW_support hs (upper_level hH h2) hd)

end FIGold
