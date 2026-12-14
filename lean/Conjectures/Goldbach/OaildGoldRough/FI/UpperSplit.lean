import Conjectures.Goldbach.OaildGoldRough.FI.UpperWeights

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/UpperSplit.lean, Apache-2.0. -/

/-!
# Uniform factorization of the upper sieve

Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels
and RI.DesignedBilinear (Apache-2.0). The seed and Rosser levels are
measured at the target L. The two factors are measured at the top of
the dyadic interval. Their combined exponent exceeds the sum of the
two sieve exponents by 9 / 100000.
-/

noncomputable section
namespace FIGold
open Filter Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

private theorem split_budget (R : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, L ≤ 2 ^ k →
      ∀ x : ℝ, 0 ≤ x → x ≤ 53 / 100 →
        upperA L * (2 ^ (R + 2) * upperD L) ≤
          dyadicFloorPower x k * dyadicFloorPower (53 / 100 - x) k := by
  let σ : ℝ := 1 / 100000
  let d : ℝ := 5299 / 10000
  let θ : ℝ := 53 / 100
  have hgap : σ + d < θ := by unfold σ d θ; norm_num
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (4 * 2 ^ (R + 2)),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  intro L hL x hx hxt
  let H : ℝ := (2 ^ k : ℕ)
  have hpos : 0 < H := zero_lt_one.trans_le hH
  change (4 : ℝ) * 2 ^ (R + 2) ≤ H ^ (θ - (σ + d)) at hk
  have hLH : (L : ℝ) ≤ H := Nat.cast_le.mpr hL
  have hl : (upperA L : ℝ) ≤ H ^ σ :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hLH (by norm_num))
  have hd : (upperD L : ℝ) ≤ H ^ d :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hLH (by norm_num))
  have hf := floored_power_product_lower hH hx (sub_nonneg.mpr hxt)
  rw [add_sub_cancel] at hf
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ hf)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  calc
    _ = (4 * 2 ^ (R + 2)) * ((upperA L : ℝ) * upperD L) := by ring
    _ ≤ H ^ (θ - (σ + d)) * (H ^ σ * H ^ d) :=
      mul_le_mul hk (mul_le_mul hl hd (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = H ^ θ := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, sub_add_cancel]

private theorem split_cost (R : ℕ) :
    ∃ J : ℕ, R + 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, wholeRosserCost k R ≤ (1 + (k : ℝ)) ^ J := by
  obtain ⟨C, _, hbound⟩ := rosserWholeCost_dyadic R
  let j := (R + 1) ^ 2
  let J := max (R + 1) (j + 1)
  refine ⟨J, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈C⌉₊ : ℕ)] with k hk
  have hc : C ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  calc
    _ ≤ C * (1 + (k : ℝ)) ^ j := hbound k
    _ ≤ (1 + (k : ℝ)) * (1 + (k : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ = (1 + (k : ℝ)) ^ (j + 1) := (pow_succ' _ _).symm
    _ ≤ (1 + (k : ℝ)) ^ J :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)

private theorem half_power {L k : ℕ} (h2 : 2 ≤ L) (hl : 2^k ≤ 2*L)
    {x : ℝ} (hx : 0 ≤ x) : ((2 ^ k : ℕ) : ℝ) ^ (x/2) ≤ (L : ℝ) ^ x := by
  have hs : (2^k : ℕ) ≤ L^2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h2)
  calc
    _ ≤ ((L : ℝ)^2) ^ (x/2) := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hs) (by positivity)
    _ = (L : ℝ)^x := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
      rw [show 2 * (x/2) = x by ring]

/-- A single choice of J works for all targets in the dyadic interval
and every choice of the small-prime weight. -/
theorem upper_splittings {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 100000) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ s : ArithmeticFunction ℝ, UpperBrun η L s → APSplit J k (upperW η L s) := by
  let R := ⌈1 / (η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := split_cost R
  refine ⟨J,(by omega : 1 ≤ J),?_⟩
  filter_upwards [hcost,split_budget R,eventually_ge_atTop (2:ℕ),
    (dyadicFloorPower_tendsto (by norm_num : 0 < (5299/10000:ℝ)/2)).eventually_ge_atTop 2]
    with k hc hbud hk hd
  intro L _ hl hu s hs x hx hxt
  have h4 : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have h2 : 2 ≤ L := by omega
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2^k)
  have hD : 2 ≤ upperD L :=
    hd.trans (Nat.floor_mono (half_power h2 hl (by norm_num)))
  have hDN : upperD L ≤ 2^k := (Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (5299/10000:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))).trans hu
  have hPr (p : ℕ) (hp : p ∈ upperQ η L) :
      p.Prime ∧ ((2 ^ k : ℕ) : ℝ) ^ (η/2) ≤ p ∧ p ≤ 2 ^ k := by
    obtain ⟨hpr,_,_,hlo,hhi⟩ := upperQ_info hp
    refine ⟨hpr,(half_power h2 hl hη.le).trans hlo,hhi.trans (le_trans ?_ hu)⟩
    exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num : (2649/10000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hA : upperA L ≤ dyadicFloorPower x k := Nat.floor_mono
    ((Real.rpow_le_rpow (Nat.cast_nonneg L) (Nat.cast_le.mpr hu) (hη.trans hη').le).trans
      (Real.rpow_le_rpow_of_exponent_le hH (le_trans (by norm_num) hx)))
  have hB : 1 ≤ dyadicFloorPower (53/100-x) k :=
    Nat.le_floor (Real.one_le_rpow hH (sub_nonneg.mpr hxt))
  have he := seeded_rosser_real_split (J := 0) (by positivity : 0 < η/2) hD hDN
    (le_refl R) true (upperQ η L) hPr (by simp)
    (hbud L hu x (le_trans (by norm_num) hx) hxt) s (highModuli k) hA hB
    (fun n hn => hs.support n (fun hp => hn.not_ge hp.2))
    (fun n => by simpa using hs.bounded n)
  rw [Nat.zero_add] at he
  exact (he.exponent_mono (Nat.succ_pos _) hJ).cost_mono hc

end FIGold
