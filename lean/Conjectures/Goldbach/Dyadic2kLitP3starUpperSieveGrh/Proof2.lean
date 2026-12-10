import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1

section
/-! Sum the uniform prime-box sieve errors at the dyadic parameters. -/

open Filter

namespace Dyadic2k.P3star

private abbrev BoxIndex := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

noncomputable def dyadicBoxError (C : ℝ) (s k R : ℕ) (i : BoxIndex) : ℝ :=
  let H : ℕ := 2 ^ k
  let U := binPrimes s i.1
  let V := binPrimes s i.2.1
  let W := binPrimes s i.2.2
  (R : ℝ) ^ 2 * (C * Real.sqrt (binEnd s i.1) * Real.sqrt (binEnd s i.2.1) *
    Real.sqrt (binEnd s i.2.2) * Real.log (2 * (R : ℝ) ^ 2 * (H : ℝ)) ^ 6) +
  ((Nat.log 2 (R ^ 2) : ℝ) * ((V.card : ℝ) * W.card + (U.card : ℝ) * W.card +
    (U.card : ℝ) * V.card)) * totientLcmBudget R + R

private theorem binPrimes_card_le (s : ℕ) (i : ℕ × ℕ) :
    (binPrimes s i).card ≤ binEnd s i := by
  unfold binPrimes primeInterval
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem binPrimes_le_end {s : ℕ} {i : ℕ × ℕ} {p : ℕ} (h : p ∈ binPrimes s i) :
    p ≤ binEnd s i := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2

private theorem admissible_box_endpoint_bounds {s k z₀ z₁ : ℕ} {i : BoxIndex}
    (hi : i ∈ admissibleDyadicBoxes s k z₀ z₁) :
    z₀ ≤ binEnd s i.1 ∧ z₀ ≤ binEnd s i.2.1 ∧ z₀ ≤ binEnd s i.2.2 := by
  obtain ⟨_, q, hqi, u, hui, v, hvi, hq₀, hq₁, hu₁, huv, _⟩ := Finset.mem_filter.mp hi
  exact ⟨hq₀.trans (binPrimes_le_end hqi),
    ((hq₀.trans hq₁.le).trans hu₁).trans (binPrimes_le_end hui),
    (((hq₀.trans hq₁.le).trans hu₁).trans huv).trans (binPrimes_le_end hvi)⟩

private theorem rpow_div_lower (x a b c H : ℝ) (hx : 0 < x) (hab : 0 ≤ a * b)
    (hc : x ≤ c) (h : a * b * c ≤ H) : a * b ≤ H / x :=
  (le_div_iff₀ hx).2 ((mul_le_mul_of_nonneg_left hc hab).trans h)

private theorem dyadic_log_eq (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private theorem one_le_dyadic (k : ℕ) : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_le_pow₀ (by norm_num)

private theorem dyadicBoxError_power_bound {C : ℝ} (hC : 0 ≤ C) (s k z₁ : ℕ)
    (hlog : 1 ≤ Real.log ((2 ^ k : ℕ) : ℝ))
    (hR : 1 ≤ ⌊((2 ^ k : ℕ) : ℝ) ^ (2499 / 10000 : ℝ)⌋₊)
    {i : BoxIndex}
    (hi : i ∈ admissibleDyadicBoxes s k ⌈((2 ^ k : ℕ) : ℝ) ^ (63 / 500 : ℝ)⌉₊ z₁) :
    dyadicBoxError C s k ⌊((2 ^ k : ℕ) : ℝ) ^ (2499 / 10000 : ℝ)⌋₊ i ≤
      (2187 * C + 1536 / Real.log 2 + 1) * ((2 ^ k : ℕ) : ℝ) ^ (4999 / 5000 : ℝ) *
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 7 := by
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  let R : ℕ := ⌊H ^ (2499 / 10000 : ℝ)⌋₊
  let a : ℝ := binEnd s i.1
  let b : ℝ := binEnd s i.2.1
  let c : ℝ := binEnd s i.2.2
  let A : ℝ := (binPrimes s i.1).card
  let B : ℝ := (binPrimes s i.2.1).card
  let D : ℝ := (binPrimes s i.2.2).card
  have hH : 1 ≤ H := one_le_dyadic k
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hlog₀ : 0 ≤ Real.log H := zero_le_one.trans hlog
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hRa : (R : ℝ) ≤ H ^ (2499 / 10000 : ℝ) := Nat.floor_le (Real.rpow_nonneg hH₀.le _)
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₂ : (R : ℝ) ^ 2 ≤ H ^ (2499 / 5000 : ℝ) := by
    calc
      _ ≤ (H ^ (2499 / 10000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hRa _
      _ = _ := by rw [pow_two, ← Real.rpow_add hH₀]; norm_num
  have hR₂H : (R : ℝ) ^ 2 ≤ H := hR₂.trans (by
    conv_rhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hRH : (R : ℝ) ≤ H := hRa.trans (by
    conv_rhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hlargeLog : Real.log (2 * (R : ℝ) ^ 2 * H) ≤ 3 * Real.log H := by
    have h2H : (2 : ℝ) ≤ H := by
      by_contra! hn
      have he := Real.log_le_log hH₀ hn.le
      have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    calc
      _ ≤ Real.log (H ^ 3) := Real.log_le_log (by positivity) (by
        calc
          2 * (R : ℝ) ^ 2 * H ≤ H * H * H := by gcongr
          _ = H ^ 3 := by ring)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlargeLog₀ : 0 ≤ Real.log (2 * (R : ℝ) ^ 2 * H) := Real.log_nonneg (by
    have h := mul_le_mul (one_le_pow₀ hR₁ : (1 : ℝ) ≤ (R : ℝ) ^ 2) hH
      zero_le_one (by positivity : 0 ≤ (R : ℝ) ^ 2)
    linarith only [h])
  have hprod : a * b * c ≤ 8 * H := by
    have hinv : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h := admissibleDyadicBoxes_endProduct_le hi
    refine h.trans ?_
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ((2 : ℝ) ^ s)⁻¹)
      (by linarith : 1 + ((2 : ℝ) ^ s)⁻¹ ≤ 2) 3
    norm_num at hcube
    exact mul_le_mul_of_nonneg_right hcube hH₀.le
  have hend := admissible_box_endpoint_bounds hi
  have hceil : H ^ (63 / 500 : ℝ) ≤ (⌈H ^ (63 / 500 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hxa : H ^ (63 / 500 : ℝ) ≤ a := hceil.trans (by dsimp only [H, a]; exact_mod_cast hend.1)
  have hxb : H ^ (63 / 500 : ℝ) ≤ b := hceil.trans (by dsimp only [H, b]; exact_mod_cast hend.2.1)
  have hxc : H ^ (63 / 500 : ℝ) ≤ c := hceil.trans (by dsimp only [H, c]; exact_mod_cast hend.2.2)
  have hA : A ≤ a := by dsimp only [A, a]; exact_mod_cast binPrimes_card_le s i.1
  have hB : B ≤ b := by dsimp only [B, b]; exact_mod_cast binPrimes_card_le s i.2.1
  have hD : D ≤ c := by dsimp only [D, c]; exact_mod_cast binPrimes_card_le s i.2.2
  have hpair : B * D + A * D + A * B ≤ 24 * H ^ (437 / 500 : ℝ) := by
    have hquot : 8 * H / H ^ (63 / 500 : ℝ) = 8 * H ^ (437 / 500 : ℝ) := by
      rw [mul_div_assoc]
      congr 1
      calc
        H / H ^ (63 / 500 : ℝ) = H ^ (1 : ℝ) / H ^ (63 / 500 : ℝ) := by rw [Real.rpow_one]
        _ = H ^ (437 / 500 : ℝ) := by rw [← Real.rpow_sub hH₀]; norm_num
    have hx : 0 < H ^ (63 / 500 : ℝ) := Real.rpow_pos_of_pos hH₀ _
    have hbc := rpow_div_lower _ b c a (8 * H) hx (by positivity) hxa (by
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hprod)
    have hac := rpow_div_lower _ a c b (8 * H) hx (by positivity) hxb (by
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hprod)
    have hab := rpow_div_lower _ a b c _ hx (by positivity) hxc hprod
    rw [hquot] at hbc hac hab
    have e₁ : B * D ≤ b * c := mul_le_mul hB hD (by positivity) (by positivity)
    have e₂ : A * D ≤ a * c := mul_le_mul hA hD (by positivity) (by positivity)
    have e₃ : A * B ≤ a * b := mul_le_mul hA hB (by positivity) (by positivity)
    linarith
  have hsqrt : Real.sqrt a * Real.sqrt b * Real.sqrt c ≤ 3 * H ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a), ← Real.sqrt_mul (by positivity : 0 ≤ a * b)]
    calc
      _ ≤ Real.sqrt (9 * H) := Real.sqrt_le_sqrt (hprod.trans (by linarith))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by norm_num,
        Real.sqrt_eq_rpow]
  have hNatLog : (Nat.log 2 (R ^ 2) : ℝ) ≤ Real.log H / Real.log 2 := by
    have hn : Nat.log 2 (R ^ 2) ≤ k := by
      have hcast : ((R ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, H] using hR₂H
      have hnat : R ^ 2 ≤ 2 ^ k := by exact_mod_cast hcast
      have he := Nat.log_mono_right hnat (b := 2)
      rwa [Nat.log_pow (by decide : 1 < (2 : ℕ))] at he
    rw [dyadic_log_eq, mul_div_cancel_right₀ _ hlog₂.ne']
    exact_mod_cast hn
  have hLcm : totientLcmBudget R ≤ (2 * Real.log H) ^ 6 := by
    have h := Goldbach.Dyadic2k.P3star.sum_inverse_totient_lcm_le R
    refine h.trans (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg R]) ?_ _)
    linarith [Real.log_le_log (zero_lt_one.trans_le hR₁) hRH]
  have hmajor := Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (437 / 500 : ℝ) ≤ 4999 / 5000)
  have hlog6 : Real.log H ^ 6 ≤ Real.log H ^ 7 := pow_le_pow_right₀ hlog (by norm_num)
  have hfirst : (R : ℝ) ^ 2 * (C * Real.sqrt a * Real.sqrt b * Real.sqrt c *
      Real.log (2 * (R : ℝ) ^ 2 * H) ^ 6) ≤
      (2187 * C) * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7 := by
    calc
      _ = (R : ℝ) ^ 2 * (C * (Real.sqrt a * Real.sqrt b * Real.sqrt c) *
          Real.log (2 * (R : ℝ) ^ 2 * H) ^ 6) := by ring
      _ ≤ H ^ (2499 / 5000 : ℝ) * (C * (3 * H ^ (1 / 2 : ℝ)) * (3 * Real.log H) ^ 6) := by gcongr
      _ = (2187 * C) * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 6 := by
        rw [show (4999 / 5000 : ℝ) = 2499 / 5000 + 1 / 2 by norm_num, Real.rpow_add hH₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog6 (by positivity)
  have hsecond : ((Nat.log 2 (R ^ 2) : ℝ) * (B * D + A * D + A * B)) * totientLcmBudget R ≤
      (1536 / Real.log 2) * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7 := by
    have hLCM₀ : 0 ≤ totientLcmBudget R := by unfold totientLcmBudget; positivity
    calc
      _ ≤ (Real.log H / Real.log 2 * (24 * H ^ (437 / 500 : ℝ))) * (2 * Real.log H) ^ 6 := by gcongr
      _ = (1536 / Real.log 2) * H ^ (437 / 500 : ℝ) * Real.log H ^ 7 := by ring
      _ ≤ _ := by gcongr
  have hthird : (R : ℝ) ≤ H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7 := by
    exact (hRa.trans (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))
  change (R : ℝ) ^ 2 * (C * Real.sqrt a * Real.sqrt b * Real.sqrt c *
      Real.log (2 * (R : ℝ) ^ 2 * H) ^ 6) +
      ((Nat.log 2 (R ^ 2) : ℝ) * (B * D + A * D + A * B)) * totientLcmBudget R + R ≤
        (2187 * C + 1536 / Real.log 2 + 1) * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7
  nlinarith only [hfirst, hsecond, hthird]

theorem dyadicBoxError_eventually_sum_le (s : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z₁ : ℕ,
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      let z₀ : ℕ := ⌈H ^ (63 / 500 : ℝ)⌉₊
      let R : ℕ := ⌊H ^ (2499 / 10000 : ℝ)⌋₊
      ∑ i ∈ admissibleDyadicBoxes s k z₀ z₁, dyadicBoxError C s k R i ≤
        ε * (H / Real.log H ^ 2) := by
  let D := 2187 * C + 1536 / Real.log 2 + 1
  let M := D * ((2 : ℝ) ^ s / Real.log 2) ^ 3
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hHlim : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hlogs : ∀ᶠ H : ℝ in atTop, Real.log H ^ (12 : ℕ) ≤ (ε / M) * H ^ (1 / 5000 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 12
      (by norm_num : (0 : ℝ) < 1 / 5000)).bound (div_pos hε hM),
      eventually_ge_atTop (1 : ℝ)] with H hH hH₁
    have hH₀ := zero_le_one.trans hH₁
    have hlog₀ := Real.log_nonneg hH₁
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog₀ _),
      abs_of_nonneg (Real.rpow_nonneg hH₀ _), ← Real.rpow_natCast, Nat.cast_ofNat] using hH
  filter_upwards [hHlim.eventually hlogs, (Real.tendsto_log_atTop.comp hHlim).eventually_ge_atTop 1]
      with k hk hkl z₁
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  let z₀ : ℕ := ⌈H ^ (63 / 500 : ℝ)⌉₊
  let R : ℕ := ⌊H ^ (2499 / 10000 : ℝ)⌋₊
  let S := admissibleDyadicBoxes s k z₀ z₁
  have hH := one_le_dyadic k
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hlog : 0 < Real.log H := zero_lt_one.trans_le hkl
  have hR : 1 ≤ R := Nat.le_floor (by
    norm_cast
    exact Real.one_le_rpow hH (by norm_num))
  have hcard : (S.card : ℝ) ≤ ((2 : ℝ) ^ s / Real.log 2) ^ 3 * Real.log H ^ 3 := by
    have hcardN := card_admissibleDyadicBoxes_le s k z₀ z₁
    have hcast : (S.card : ℝ) ≤ ((k : ℝ) * (2 : ℝ) ^ s) ^ 3 := by exact_mod_cast hcardN
    refine hcast.trans_eq ?_
    rw [dyadic_log_eq]
    field_simp [hlog₂.ne']
  change ∑ i ∈ S, dyadicBoxError C s k R i ≤ ε * (H / Real.log H ^ 2)
  calc
    _ ≤ ∑ _i ∈ S, D * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7 :=
      Finset.sum_le_sum (fun _ hi => dyadicBoxError_power_bound hC s k z₁ hkl hR hi)
    _ = (S.card : ℝ) * (D * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 10 := by
      calc
        _ ≤ (((2 : ℝ) ^ s / Real.log 2) ^ 3 * Real.log H ^ 3) *
          (D * H ^ (4999 / 5000 : ℝ) * Real.log H ^ 7) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by dsimp only [M]; ring
    _ ≤ ε * (H / Real.log H ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlog 2), mul_assoc, ← pow_add]
      have hsmall : Real.log H ^ (12 : ℕ) ≤ ε / M * H ^ (1 / 5000 : ℝ) := hk
      calc
        _ ≤ M * H ^ (4999 / 5000 : ℝ) * (ε / M * H ^ (1 / 5000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = ε * (H ^ (4999 / 5000 : ℝ) * H ^ (1 / 5000 : ℝ)) := by field_simp
        _ = _ := by
          rw [← Real.rpow_add hH₀, show (4999 / 5000 : ℝ) + 1 / 5000 = 1 by norm_num, Real.rpow_one]

end Dyadic2k.P3star
end

section
/-! A rational upper certificate for the limiting three-prime box mass. -/

open scoped BigOperators
open MeasureTheory

namespace Dyadic2k.P3star

theorem log_le_atanh_bound (y : ℝ) (hy : 0 ≤ y) (hy₁ : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤
      2 * y + (2 / 3) * y ^ 3 + (2 / 5) * y ^ 5 / (1 - y ^ 2) := by
  let c (n : ℕ) : ℝ := 2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1)
  have hA : HasSum c (Real.log ((1 + y) / (1 - y))) := by
    rw [Real.log_div (by linarith : 1 + y ≠ 0) (by linarith : 1 - y ≠ 0)]
    exact Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg hy])
  have hy₂ : |y ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg y)]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy₁.le)]
  have hgeom : HasSum (fun n : ℕ => ((2 / 5 : ℝ) * y ^ 5) * (y ^ 2) ^ n)
      ((2 / 5) * y ^ 5 / (1 - y ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_abs_lt_one hy₂).mul_left ((2 / 5 : ℝ) * y ^ 5)
  have hterm (n : ℕ) : c (n + 2) ≤ ((2 / 5 : ℝ) * y ^ 5) * (y ^ 2) ^ n := by
    have hnat : 2 * (n + 2) + 1 = 5 + 2 * n := by omega
    have hcoeff : 2 * (1 / (2 * ((n + 2 : ℕ) : ℝ) + 1)) ≤ (2 / 5 : ℝ) := by
      have hv : (1 : ℝ) / (2 * ((n + 2 : ℕ) : ℝ) + 1) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    dsimp only [c]
    rw [hnat, pow_add, pow_mul]
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring)
  have htail : (∑' n : ℕ, c (n + 2)) ≤ ((2 / 5 : ℝ) * y ^ 5) / (1 - y ^ 2) := by
    rw [← hgeom.tsum_eq]
    have hinj : Function.Injective (fun n : ℕ => n + 2) := by
      intro m n he
      change m + 2 = n + 2 at he
      omega
    exact (hA.summable.comp_injective hinj).tsum_le_tsum hterm hgeom.summable
  rw [← hA.tsum_eq, ← hA.summable.sum_add_tsum_nat_add 2]
  have hfirst : (∑ n ∈ Finset.range 2, c n) = 2 * y + (2 / 3) * y ^ 3 := by
    norm_num [Finset.sum_range_succ, c]
  rw [hfirst]
  exact add_le_add le_rfl htail

end Dyadic2k.P3star
end

section
/-! An exact upper certificate for the displaced grid in the prime-box main term. -/

namespace Dyadic2k.P3star

noncomputable def mainMassSlack : ℝ := 1 / 10000000
noncomputable def mainMassStart : ℝ := 63 / 500 - mainMassSlack
noncomputable def mainMassStop : ℝ := 1 / 3 + mainMassSlack
noncomputable def mainMassLower : ℝ := 1 / 3 - mainMassSlack
noncomputable def mainMassGridSize : ℕ :=
  Classical.choose (show ∃ n : ℕ, n = 2048 from ⟨2048, rfl⟩)

private theorem mainMassGridSize_eq : mainMassGridSize = 2048 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 2048 from ⟨2048, rfl⟩)
noncomputable def mainMassStep : ℝ := (mainMassStop - mainMassStart) / mainMassGridSize
noncomputable def mainMassGrid (i : ℕ) : ℝ := mainMassStart + mainMassStep * i
noncomputable def mainMassRemaining (i : ℕ) : ℝ := 1 - mainMassGrid i - mainMassStep
noncomputable def mainMassUpper (i : ℕ) : ℝ := (1 - mainMassGrid i) / 2 + mainMassSlack
noncomputable def mainMassGridDensity (i : ℕ) : ℝ :=
  Real.log (mainMassUpper i * (mainMassRemaining i - mainMassLower) /
    (mainMassLower * (mainMassRemaining i - mainMassUpper i))) /
    (mainMassGrid i * mainMassRemaining i)

theorem mainMassStep_pos : 0 < mainMassStep := by
  norm_num [mainMassStep, mainMassGridSize_eq, mainMassStop, mainMassStart, mainMassSlack]

@[simp] theorem mainMassGrid_zero : mainMassGrid 0 = mainMassStart := by simp [mainMassGrid]

theorem mainMassGrid_end : mainMassGrid mainMassGridSize = mainMassStop := by
  norm_num [mainMassGrid, mainMassStep, mainMassGridSize_eq, mainMassStart, mainMassStop, mainMassSlack]

theorem mainMassGrid_succ (i : ℕ) : mainMassGrid (i + 1) = mainMassGrid i + mainMassStep := by
  unfold mainMassGrid
  push_cast
  ring

theorem mainMassGrid_mem {i : ℕ} (hi : i ≤ mainMassGridSize) :
    mainMassGrid i ∈ Set.Icc mainMassStart mainMassStop := by
  have h₁ : (i : ℝ) ≤ mainMassGridSize := by exact_mod_cast hi
  have h₂ : (0 : ℝ) ≤ i := by positivity
  unfold mainMassGrid
  constructor
  · linarith [mul_nonneg mainMassStep_pos.le h₂]
  · have h := mul_le_mul_of_nonneg_left h₁ mainMassStep_pos.le
    norm_num [mainMassGridSize_eq, mainMassStep, mainMassStop, mainMassStart, mainMassSlack] at h ⊢
    linarith

theorem mainMassGrid_order {i : ℕ} (hi : i ≤ mainMassGridSize) :
    0 < mainMassGrid i ∧ 0 < mainMassLower ∧ mainMassLower ≤ mainMassUpper i ∧
      mainMassUpper i < mainMassRemaining i := by
  have ht := mainMassGrid_mem hi
  have h₀ := ht.1
  have h₁ := ht.2
  norm_num [mainMassStart, mainMassStop, mainMassSlack] at h₀ h₁
  simp only [mainMassUpper, mainMassLower, mainMassRemaining, mainMassStep, mainMassGridSize_eq,
    mainMassStart, mainMassStop, mainMassSlack]
  refine ⟨by linarith, by norm_num, by linarith, by linarith⟩

theorem mainMass_grid_order {i : ℕ} (hi : i < mainMassGridSize) :
    (1 : ℝ) / 10 ≤ mainMassGrid i ∧ mainMassGrid i < mainMassGrid (i + 1) ∧
      (1 : ℝ) / 10 ≤ mainMassLower ∧ mainMassLower ≤ mainMassUpper i ∧
      (1 : ℝ) / 10 ≤ mainMassRemaining i - mainMassUpper i := by
  have ht := mainMassGrid_mem hi.le
  have h₀ := ht.1
  have h₁ := ht.2
  norm_num [mainMassStart, mainMassStop, mainMassSlack] at h₀ h₁
  refine ⟨by linarith, ?_, ?_, (mainMassGrid_order hi.le).2.2.1, ?_⟩
  · rw [mainMassGrid_succ]
    linarith [mainMassStep_pos]
  · norm_num [mainMassLower, mainMassSlack]
  · simp only [mainMassRemaining, mainMassUpper, mainMassStep, mainMassGridSize_eq,
      mainMassStart, mainMassStop, mainMassSlack]
    linarith

theorem mainMassGridDensity_nonneg {i : ℕ} (hi : i ≤ mainMassGridSize) :
    0 ≤ mainMassGridDensity i := by
  obtain ⟨ht, hc, hcd, hda⟩ := mainMassGrid_order hi
  have ha : 0 < mainMassRemaining i := hc.trans_le hcd |>.trans hda
  unfold mainMassGridDensity
  apply div_nonneg _ (mul_nonneg ht.le ha.le)
  apply Real.log_nonneg
  apply (le_div_iff₀ (mul_pos hc (sub_pos.mpr hda))).2
  nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hcd)]

private def den : ℕ := 122880000000
private def stepNum : ℕ := 12440012
private def tNum (i : ℕ) : ℕ := 15482867712 + stepNum * i
private def aNum (i : ℕ) : ℕ := den - tNum i - stepNum
private def cNum : ℕ := 40959987712
private def dNum (i : ℕ) : ℕ := (den - tNum i) / 2 + 12288
private def xNum (i : ℕ) : ℕ := dNum i * (aNum i - cNum)
private def xDen (i : ℕ) : ℕ := cNum * (aNum i - dNum i)
private def yNum (i : ℕ) : ℕ := xNum i - xDen i
private def yDen (i : ℕ) : ℕ := xNum i + xDen i

private def upperNum (i : ℕ) : ℕ :=
  let u := yNum i
  let v := yDen i
  let e := v ^ 2 - u ^ 2
  1000000 * den ^ 2 * (30 * u * v ^ 2 * e + 10 * u ^ 3 * e + 6 * u ^ 5)

private def upperDen (i : ℕ) : ℕ :=
  let u := yNum i
  let v := yDen i
  15 * v ^ 3 * (v ^ 2 - u ^ 2) * tNum i * aNum i

private def roundedUpper (i : ℕ) : ℕ := upperNum i / upperDen i + 1

private def roundedSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => roundedSum n + roundedUpper n

private theorem tNum_cast (i : ℕ) : (tNum i : ℝ) = (den : ℝ) * mainMassGrid i := by
  norm_num [tNum, stepNum, den, mainMassGrid, mainMassStep, mainMassGridSize_eq,
    mainMassStart, mainMassStop, mainMassSlack]
  ring

private theorem aNum_cast {i : ℕ} (hi : i ≤ mainMassGridSize) :
    (aNum i : ℝ) = (den : ℝ) * mainMassRemaining i := by
  have hi' : i ≤ 2048 := by simpa only [mainMassGridSize_eq] using hi
  have h₀ : tNum i ≤ den := by unfold tNum stepNum den; omega
  have h₁ : stepNum ≤ den - tNum i := by unfold tNum stepNum den; omega
  rw [aNum, Nat.cast_sub h₁, Nat.cast_sub h₀, tNum_cast]
  norm_num [mainMassRemaining, mainMassStep, mainMassGridSize_eq,
    mainMassStart, mainMassStop, mainMassSlack, stepNum, den]
  ring

private theorem cNum_cast : (cNum : ℝ) = (den : ℝ) * mainMassLower := by
  norm_num [cNum, den, mainMassLower, mainMassSlack]

private theorem dNum_cast {i : ℕ} (hi : i ≤ mainMassGridSize) :
    (dNum i : ℝ) = (den : ℝ) * mainMassUpper i := by
  have hi' : i ≤ 2048 := by simpa only [mainMassGridSize_eq] using hi
  have h₀ : tNum i ≤ den := by unfold tNum stepNum den; omega
  have h₂ : ((den - tNum i) / 2) * 2 = den - tNum i := by unfold tNum stepNum den; omega
  have hcast : (((den - tNum i) / 2 : ℕ) : ℝ) * 2 = (den : ℝ) - (tNum i : ℝ) := by
    rw [← Nat.cast_sub h₀]
    exact_mod_cast h₂
  rw [tNum_cast] at hcast
  rw [dNum, Nat.cast_add]
  norm_num [mainMassUpper, mainMassSlack, den] at hcast ⊢
  linarith

set_option maxRecDepth 4096 in
private theorem density_grid_le {i : ℕ} (hi : i ≤ mainMassGridSize) :
    mainMassGridDensity i ≤ (roundedUpper i : ℝ) / 1000000 := by
  let T := mainMassGrid i
  let A := mainMassRemaining i
  let C := mainMassLower
  let D := mainMassUpper i
  let K : ℝ := den
  have hK : 0 < K := by norm_num [K, den]
  obtain ⟨hT, hC, hCD, hDA⟩ := mainMassGrid_order hi
  have hD : 0 < D := hC.trans_le hCD
  have hA : 0 < A := hD.trans hDA
  have hAC : C ≤ A := hCD.trans hDA.le
  have hc : cNum ≤ aNum i := by
    have hcast : (cNum : ℝ) ≤ aNum i := by
      rw [cNum_cast, aNum_cast hi]
      exact mul_le_mul_of_nonneg_left hAC hK.le
    exact_mod_cast hcast
  have hd : dNum i ≤ aNum i := by
    have hcast : (dNum i : ℝ) ≤ aNum i := by
      rw [dNum_cast hi, aNum_cast hi]
      exact mul_le_mul_of_nonneg_left hDA.le hK.le
    exact_mod_cast hcast
  let P := D * (A - C)
  let Q := C * (A - D)
  have hQ : 0 < Q := mul_pos hC (sub_pos.mpr hDA)
  have hpq : Q ≤ P := by
    dsimp only [P, Q]
    nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hCD)]
  have hx : (xNum i : ℝ) = K ^ 2 * P := by
    rw [xNum, Nat.cast_mul, Nat.cast_sub hc, dNum_cast hi, aNum_cast hi, cNum_cast]
    dsimp only [K, P, A, C, D]
    ring
  have hz : (xDen i : ℝ) = K ^ 2 * Q := by
    rw [xDen, Nat.cast_mul, Nat.cast_sub hd, cNum_cast, aNum_cast hi, dNum_cast hi]
    dsimp only [K, Q, A, C, D]
    ring
  have hnum : xDen i ≤ xNum i := by
    have hp : (xDen i : ℝ) ≤ xNum i := by
      rw [hx, hz]
      exact mul_le_mul_of_nonneg_left hpq (sq_nonneg K)
    exact_mod_cast hp
  have hQn : 0 < xDen i := by
    have hp : (0 : ℝ) < xDen i := by rw [hz]; positivity
    exact_mod_cast hp
  have huv : yNum i < yDen i := by unfold yNum yDen; omega
  have hsq : yNum i ^ 2 ≤ yDen i ^ 2 := Nat.pow_le_pow_left huv.le 2
  let y := (yNum i : ℝ) / (yDen i : ℝ)
  have hv : (0 : ℝ) < yDen i := by exact_mod_cast (Nat.zero_le _ |>.trans_lt huv)
  have hy : 0 ≤ y := by positivity
  have hy₁ : y < 1 := (div_lt_one hv).2 (by exact_mod_cast huv)
  have hyratio : (yNum i : ℝ) = (yDen i : ℝ) * y := by
    dsimp only [y]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hv.ne']
  have hsub : (yNum i : ℝ) = K ^ 2 * (P - Q) := by
    rw [yNum, Nat.cast_sub hnum, hx, hz]
    ring
  have hadd : (yDen i : ℝ) = K ^ 2 * (P + Q) := by
    rw [yDen, Nat.cast_add, hx, hz]
    ring
  have hyform : y = (P - Q) / (P + Q) := by
    dsimp only [y]
    rw [hsub, hadd, mul_div_mul_left _ _ (pow_ne_zero _ hK.ne')]
  have harg : (1 + y) / (1 - y) = P / Q := by
    rw [hyform]
    field_simp [hQ.ne', show P + Q ≠ 0 by linarith]
    ring
  have hlog := log_le_atanh_bound y hy hy₁
  rw [harg] at hlog
  have hdd : 0 < T * A := mul_pos hT hA
  have hdenNat : 0 < upperDen i := by
    unfold upperDen
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ?_)
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left huv (by decide : 2 ≠ 0)))) ?_) ?_
    · exact pow_pos (Nat.zero_le _ |>.trans_lt huv) _
    · have hc' : (0 : ℝ) < tNum i := by rw [tNum_cast]; positivity
      exact_mod_cast hc'
    · have hd' : (0 : ℝ) < aNum i := by rw [aNum_cast hi]; positivity
      exact_mod_cast hd'
  have hceil : (upperNum i : ℝ) < (upperDen i : ℝ) * (roundedUpper i : ℝ) := by
    exact_mod_cast (show upperNum i < upperDen i * roundedUpper i from by
      unfold roundedUpper
      rw [Nat.mul_succ]
      have hl := Nat.add_lt_add_left (Nat.mod_lt (upperNum i) hdenNat)
        (upperDen i * (upperNum i / upperDen i))
      rwa [Nat.div_add_mod] at hl)
  have hvalue : (upperNum i : ℝ) / (upperDen i : ℝ) =
      1000000 * (2 * y + (2 / 3) * y ^ 3 + (2 / 5) * y ^ 5 / (1 - y ^ 2)) / (T * A) := by
    have hen : (1 - y ^ 2 : ℝ) ≠ 0 := by
      have hp := mul_pos (show 0 < 1 - y by linarith) (show 0 < 1 + y by linarith)
      exact (show 0 < 1 - y ^ 2 by nlinarith only [hp]).ne'
    have hdiff : (yDen i : ℝ) ^ 2 - ((yDen i : ℝ) * y) ^ 2 ≠ 0 := by
      rw [show (yDen i : ℝ) ^ 2 - ((yDen i : ℝ) * y) ^ 2 =
        (yDen i : ℝ) ^ 2 * (1 - y ^ 2) by ring]
      exact mul_ne_zero (pow_ne_zero _ hv.ne') hen
    unfold upperNum upperDen
    push_cast [Nat.cast_sub hsq]
    rw [hyratio, tNum_cast, aNum_cast hi]
    change _ / (15 * (yDen i : ℝ) ^ 3 * ((yDen i : ℝ) ^ 2 - ((yDen i : ℝ) * y) ^ 2) *
      (K * T) * (K * A)) = _
    field_simp [hv.ne', hen, hT.ne', hA.ne', hK.ne', hdiff]
    ring
  have hupper : (2 * y + (2 / 3) * y ^ 3 + (2 / 5) * y ^ 5 / (1 - y ^ 2)) / (T * A) ≤
      (roundedUpper i : ℝ) / 1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mpr
    have hquot := (div_lt_iff₀ (show (0 : ℝ) < upperDen i by exact_mod_cast hdenNat)).2
      (by simpa only [mul_comm] using hceil)
    rw [hvalue] at hquot
    convert hquot.le using 1
    ring
  exact (div_le_div_of_nonneg_right hlog hdd.le).trans hupper

private theorem sum_roundedUpper (n : ℕ) :
    (∑ i ∈ Finset.range n, roundedUpper i) = roundedSum n := by
  induction n with
  | zero => simp [roundedSum]
  | succ n ih => rw [Finset.sum_range_succ, ih, roundedSum]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 12000000 in
private theorem roundedCertificate : roundedSum mainMassGridSize ≤ 3547119407 := by
  rw [mainMassGridSize_eq]
  decide

theorem mainMass_grid_bound :
    mainMassStep * (∑ i ∈ Finset.range mainMassGridSize, mainMassGridDensity i) <
      (3591 : ℝ) / 10000 := by
  have hsum : (∑ i ∈ Finset.range mainMassGridSize, mainMassGridDensity i) ≤
      (3547119407 : ℝ) / 1000000 := by
    calc
      _ ≤ ∑ i ∈ Finset.range mainMassGridSize, (roundedUpper i : ℝ) / 1000000 :=
        Finset.sum_le_sum (fun _ hi => density_grid_le (Finset.mem_range.mp hi).le)
      _ = (roundedSum mainMassGridSize : ℝ) / 1000000 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_roundedUpper]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast roundedCertificate) (by norm_num)
  calc
    _ ≤ mainMassStep * ((3547119407 : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left hsum mainMassStep_pos.le
    _ < _ := by norm_num [mainMassStep, mainMassGridSize_eq, mainMassStart, mainMassStop, mainMassSlack]

end Dyadic2k.P3star
end

section
/-! Count the full mass of the covering boxes in one slightly enlarged region. -/

open scoped BigOperators

namespace Dyadic2k.P3star

private theorem before_bin {s k : ℕ} {i j : ℕ × ℕ}
    (hi : i ∈ dyadicBins s k) (hij : i.1 < j.1) : binEnd s i < binStart s j := by
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  have hi' : i ∈ dyadicBins s (i.1 + 1) := Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi₁).1, by omega⟩, hi₂⟩
  exact (bin_bounds hi').2.2.trans_le ((Nat.pow_le_pow_right (by decide) hij).trans (Nat.le_add_right ..))

private theorem eq_bin_of_mem {s k p : ℕ} {i j : ℕ × ℕ}
    (hi : i ∈ dyadicBins s k) (hj : j ∈ dyadicBins s k)
    (hpi : p ∈ binPrimes s i) (hpj : p ∈ binPrimes s j) : i = j := by
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
  have hil : binStart s i ≤ p := by omega
  have hjl : binStart s j ≤ p := by omega
  have hfst : i.1 = j.1 := by
    obtain h | h | h := lt_trichotomy i.1 j.1
    · exact (not_lt_of_ge (hjl.trans hi₁) (before_bin hi h)).elim
    · exact h
    · exact (not_lt_of_ge (hil.trans hj₁) (before_bin hj h)).elim
  have has (a b : ℕ × ℕ) (hab : a.1 = b.1) (hsnd : a.2 < b.2) : binEnd s a < binStart s b := by
    have hm := Nat.mul_le_mul_right (binStep s a) (Nat.succ_le_of_lt hsnd)
    rw [Nat.succ_mul] at hm
    have hstep : binStep s a = binStep s b := by simp [binStep, hab]
    have hpow : (2 : ℕ) ^ a.1 = 2 ^ b.1 := by rw [hab]
    rw [hstep] at hm
    have hbase : binStart s a + binStep s a ≤ binStart s b := by
      simp only [binStart, hstep, hpow]
      omega
    exact (Nat.sub_lt (by unfold binStart binStep; positivity) (by decide)).trans_le hbase
  refine Prod.ext hfst ?_
  obtain h | h | h := lt_trichotomy i.2 j.2
  · exact (not_lt_of_ge (hjl.trans hi₁) (has i j hfst h)).elim
  · exact h
  · exact (not_lt_of_ge (hil.trans hj₁) (has j i hfst.symm h)).elim

noncomputable def relaxedPrimeTuples (H z₀ z₁ : ℕ) (r : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  open Classical in
  let P := Nat.primesLE H
  (P ×ˢ (P ×ˢ P)).filter fun t =>
    (z₀ : ℝ) ≤ r * t.1 ∧ (t.1 : ℝ) < r * z₁ ∧ (z₁ : ℝ) ≤ r * t.2.1 ∧
      (t.2.1 : ℝ) ≤ r ^ 2 * t.2.2 ∧ (t.1 : ℝ) * t.2.1 * t.2.2 ≤ r ^ 3 * H

/-- The subdivision has disjoint prime tuples. The box main masses can therefore
be bounded by a single count with multiplicative slack in the inequalities. -/
theorem sum_card_binPrimes_le_relaxed (s k z₀ z₁ : ℕ) :
    (∑ i ∈ admissibleDyadicBoxes s k z₀ z₁,
      (binPrimes s i.1).card * (binPrimes s i.2.1).card * (binPrimes s i.2.2).card) ≤
        (relaxedPrimeTuples (2 ^ k) z₀ z₁ (1 + ((2 : ℝ) ^ s)⁻¹)).card := by
  classical
  let I := admissibleDyadicBoxes s k z₀ z₁
  let G (i : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
    binPrimes s i.1 ×ˢ (binPrimes s i.2.1 ×ˢ binPrimes s i.2.2)
  let r := 1 + ((2 : ℝ) ^ s)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hbins {i} (hi : i ∈ I) : i.1 ∈ dyadicBins s k ∧ i.2.1 ∈ dyadicBins s k ∧ i.2.2 ∈ dyadicBins s k := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨hi₁, (Finset.mem_product.mp hi₂).1, (Finset.mem_product.mp hi₂).2⟩
  have hproj {t i} (ht : t ∈ G i) :
      t.1 ∈ binPrimes s i.1 ∧ t.2.1 ∈ binPrimes s i.2.1 ∧ t.2.2 ∈ binPrimes s i.2.2 := by
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_product.mp ht
    exact ⟨ht₁, (Finset.mem_product.mp ht₂).1, (Finset.mem_product.mp ht₂).2⟩
  have hdisjoint : (I : Set ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))).PairwiseDisjoint G := by
    intro i hi j hj hij
    change Disjoint (G i) (G j)
    rw [Finset.disjoint_left]
    intro t hti htj
    obtain ⟨hi₁, hi₂, hi₃⟩ := hbins hi
    obtain ⟨hj₁, hj₂, hj₃⟩ := hbins hj
    obtain ⟨ht₁, ht₂, ht₃⟩ := hproj hti
    obtain ⟨ht'₁, ht'₂, ht'₃⟩ := hproj htj
    exact hij (Prod.ext (eq_bin_of_mem hi₁ hj₁ ht₁ ht'₁)
      (Prod.ext (eq_bin_of_mem hi₂ hj₂ ht₂ ht'₂) (eq_bin_of_mem hi₃ hj₃ ht₃ ht'₃)))
  have hsub : I.biUnion G ⊆ relaxedPrimeTuples (2 ^ k) z₀ z₁ r := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hi₁, hi₂, hi₃⟩ := hbins hi
    obtain ⟨ht₁, ht₂, ht₃⟩ := hproj hti
    obtain ⟨_, q, hq, u, hu, v, hv, hq₀, hq₁, hu₁, huv, _⟩ := Finset.mem_filter.mp hi
    have hmem {p j} (hij : j ∈ dyadicBins s k) (hp : p ∈ binPrimes s j) : p ∈ Nat.primesLE (2 ^ k) := by
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨((Finset.mem_Ioc.mp hpI).2.trans_lt (bin_bounds hij).2.2).le, hpP⟩
    have hcomp {p w j} (hij : j ∈ dyadicBins s k) (hp : p ∈ binPrimes s j) (hw : w ∈ binPrimes s j) :
        (p : ℝ) ≤ r * w := by
      have hpI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hwI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw).1).1
      have hs := (Finset.mem_Ico.mp (Finset.mem_product.mp hij).1).1
      have hw' : binStart s j ≤ w := by omega
      have hp' : (p : ℝ) ≤ binEnd s j := by exact_mod_cast hpI
      exact hp'.trans (binEnd_le_mul hs hw')
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hmem hi₁ ht₁, Finset.mem_product.mpr ⟨hmem hi₂ ht₂, hmem hi₃ ht₃⟩⟩, ?_⟩
    refine ⟨(by exact_mod_cast hq₀ : (z₀ : ℝ) ≤ q).trans (hcomp hi₁ hq ht₁),
      (hcomp hi₁ ht₁ hq).trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast hq₁) hr),
      (by exact_mod_cast hu₁ : (z₁ : ℝ) ≤ u).trans (hcomp hi₂ hu ht₂), ?_, ?_⟩
    · calc
        _ ≤ r * u := hcomp hi₂ ht₂ hu
        _ ≤ r * v := mul_le_mul_of_nonneg_left (by exact_mod_cast huv) hr.le
        _ ≤ r * (r * t.2.2) := mul_le_mul_of_nonneg_left (hcomp hi₃ hv ht₃) hr.le
        _ = _ := by ring
    · have hpEnd {p j} (hp : p ∈ binPrimes s j) : (p : ℝ) ≤ binEnd s j := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact (mul_le_mul (mul_le_mul (hpEnd ht₁) (hpEnd ht₂) (by positivity) (by positivity))
        (hpEnd ht₃) (by positivity) (by positivity)).trans (admissibleDyadicBoxes_endProduct_le hi)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisjoint] at hcard
  simpa only [G, Finset.card_product, Nat.mul_assoc] using hcard

end Dyadic2k.P3star
end

section
/-! The principal prime count on a box side under the same GRH assumption. -/

open scoped BigOperators
open Filter MeasureTheory

namespace Dyadic2k.P3star

theorem grh_primeInterval_card_mul_log_le (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ L X : ℕ, 2 ≤ L → L ≤ X →
      ((primeInterval L X).card : ℝ) * Real.log L ≤
        (X : ℝ) - L + C * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro L X hL hLX
  let ψ (m : ℕ) := ∑ n ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt n
  have hψ (m : ℕ) (hm : 2 ≤ m) : |ψ m - m| ≤ C * Real.sqrt m * Real.log (2 * (m : ℝ)) ^ 2 := by
    simpa [ψ, Nat.mod_one] using hbound 1 1 m (by decide) (by decide) hm
  have hsub : Finset.range (L + 1) ⊆ Finset.range (X + 1) :=
    Finset.range_mono (by omega)
  have hIoc : Finset.Ioc L X = Finset.range (X + 1) \ Finset.range (L + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    omega
  have hsum : ∑ n ∈ Finset.Ioc L X, ArithmeticFunction.vonMangoldt n = ψ X - ψ L := by
    rw [hIoc]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  have hmono : C * Real.sqrt L * Real.log (2 * (L : ℝ)) ^ 2 ≤
      C * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2 := by
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hLX' : (L : ℝ) ≤ X := by exact_mod_cast hLX
    have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 2 * L) (show 2 * (L : ℝ) ≤ 2 * X by
      linarith)
    have hlog₀ := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * L)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLX') hC.le)
      (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _) (by positivity)
  calc
    _ = ∑ _p ∈ primeInterval L X, Real.log L := by simp
    _ ≤ ∑ p ∈ primeInterval L X, ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
      exact Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) (by
        exact_mod_cast (Finset.mem_Ioc.mp hpI).1.le)
    _ ≤ ∑ n ∈ Finset.Ioc L X, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ψ X - ψ L := hsum
    _ ≤ _ := by
      have hLψ := neg_le_of_abs_le ((hψ L hL).trans hmono)
      have hXψ := le_of_abs_le (hψ X (hL.trans hLX))
      linarith

/-- The upper side of the prime number theorem, uniform above one threshold. -/
theorem primeCounting_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
  have hden : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  have hnear := h.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε by linarith))
  filter_upwards [hnear, eventually_gt_atTop (1 : ℝ)] with x hupper hx
  apply ((div_lt_iff₀ (div_pos (by linarith : 0 < x) (Real.log_pos hx))).mp hupper).le

private noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem primeIndicator_sum (n : ℕ) :
    ∑ p ∈ Finset.Icc 0 n, primeIndicator p = (Nat.primeCounting n : ℝ) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hI : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_range, Nat.zero_le, true_and]
    omega
  rw [hI]
  simp [primeIndicator]

/-- The upper estimate for reciprocal prime mass on a real interval obtained by
Abel summation of the prime counting function. -/
theorem primeInterval_reciprocal_le {L U B : ℝ} (hL : 1 < L) (hLU : L ≤ U)
    (hpnt : ∀ x ∈ Set.Icc L U, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ B * (x / Real.log x)) :
    (∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹) ≤
      B * ((Real.log U)⁻¹ + (Real.log (Real.log U) - Real.log (Real.log L))) := by
  let F (x : ℝ) := x⁻¹
  let P (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
  have xpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < x := by linarith [hx.1]
  have logpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < Real.log x := Real.log_pos (hL.trans_le hx.1)
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc L U) : HasDerivAt F (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv (xpos hx).ne'
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc L U) :=
    (continuousOn_id.pow 2).inv₀ fun _ hx => pow_ne_zero _ (xpos hx).ne'
  have hint : IntegrableOn (deriv F) (Set.Icc L U) := by
    refine (hcont.neg.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro x hx
    exact (hderiv x hx).deriv.symm
  have hsum := sum_mul_eq_sub_sub_integral_mul (f := F) primeIndicator
    (by linarith : 0 ≤ L) hLU (fun x hx => (hderiv x hx).differentiableAt) hint
  simp only [primeIndicator_sum] at hsum
  have hsum' : (∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹) =
      U⁻¹ * P U - L⁻¹ * P L + ∫ t in L..U, (t ^ 2)⁻¹ * P t := by
    have hleft : (∑ k ∈ Finset.Ioc ⌊L⌋₊ ⌊U⌋₊, F k * primeIndicator k) =
        ∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹ := by
      simp [F, primeIndicator, primeInterval, Finset.sum_filter, mul_ite]
    have hright : (∫ t in Set.Ioc L U, deriv F t * P t) =
        -(∫ t in L..U, (t ^ 2)⁻¹ * P t) := by
      rw [intervalIntegral.integral_of_le hLU, ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change deriv F x * P x = -((x ^ 2)⁻¹ * P x)
      rw [(hderiv x (Set.Ioc_subset_Icc_self hx)).deriv, neg_mul]
    rw [hleft] at hsum
    change _ = U⁻¹ * P U - L⁻¹ * P L - (∫ t in Set.Ioc L U, deriv F t * P t) at hsum
    rw [hright, sub_neg_eq_add] at hsum
    exact hsum
  have hfun : IntervalIntegrable (fun t => (t ^ 2)⁻¹ * P t) volume L U := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hLU).mpr
    simpa only [primeIndicator_sum] using (integrableOn_mul_sum_Icc (m := 0) primeIndicator
      (by linarith : 0 ≤ L) (hcont.integrableOn_compact isCompact_Icc)).mono_set Set.Ioc_subset_Icc_self
  have hbase : ContinuousOn (fun x : ℝ => (x * Real.log x)⁻¹) (Set.Icc L U) := by
    have hlog : ContinuousOn Real.log (Set.Icc L U) := fun x hx =>
      (Real.continuousAt_log (xpos hx).ne').continuousWithinAt
    exact (continuousOn_id.mul hlog).inv₀ fun _ hx => (mul_pos (xpos hx) (logpos hx)).ne'
  have hbase' : IntervalIntegrable (fun x : ℝ => (x * Real.log x)⁻¹) volume L U :=
    hbase.intervalIntegrable_of_Icc hLU
  have hi : (∫ x in L..U, (x ^ 2)⁻¹ * P x) ≤ B * (Real.log (Real.log U) - Real.log (Real.log L)) := by
    calc
      _ ≤ ∫ x in L..U, B * (x * Real.log x)⁻¹ := by
        apply intervalIntegral.integral_mono_on hLU hfun (hbase'.const_mul B)
        intro x hx
        calc
          _ ≤ (x ^ 2)⁻¹ * (B * (x / Real.log x)) :=
            mul_le_mul_of_nonneg_left (hpnt x hx) (by positivity)
          _ = _ := by field_simp [(xpos hx).ne', (logpos hx).ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hbase']
        rw [Set.uIcc_of_le hLU] at hx
        convert (Real.hasDerivAt_log (xpos hx).ne').log (logpos hx).ne' using 1
        rw [mul_inv_rev, mul_comm, div_eq_mul_inv]
  have hU : U ∈ Set.Icc L U := ⟨hLU, le_rfl⟩
  have hend : U⁻¹ * P U ≤ B * (Real.log U)⁻¹ := by
    calc
      _ ≤ U⁻¹ * (B * (U / Real.log U)) := mul_le_mul_of_nonneg_left (hpnt U hU) (inv_nonneg.mpr (xpos hU).le)
      _ = _ := by field_simp [(xpos hU).ne']
  have hstart : 0 ≤ L⁻¹ * P L := by dsimp [P]; positivity
  rw [hsum']
  linarith

/-- Abel summation with a nonnegative decreasing prime weight. -/
theorem primeInterval_weighted_le {L U B : ℝ} (hL : 1 < L) (hLU : L ≤ U) (hB : 0 ≤ B)
    {F D g : ℝ → ℝ} (hF : ∀ x ∈ Set.Icc L U, HasDerivAt F (-(D x)) x)
    (hends : 0 ≤ F L ∧ 0 ≤ F U) (hD : ContinuousOn D (Set.Icc L U))
    (hD₀ : ∀ x ∈ Set.Icc L U, 0 ≤ D x) (hg : IntervalIntegrable g volume L U)
    (hdom : ∀ x ∈ Set.Icc L U, D x * (x / Real.log x) ≤ g x)
    (hpnt : ∀ x ∈ Set.Icc L U, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ B * (x / Real.log x)) :
    (∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, F p) ≤
      B * (F U * (U / Real.log U) + ∫ t in L..U, g t) := by
  let P (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
  have hint : IntegrableOn (deriv F) (Set.Icc L U) :=
    (hD.neg.integrableOn_compact isCompact_Icc).congr_fun
      (fun x hx => (hF x hx).deriv.symm) measurableSet_Icc
  have hsum := sum_mul_eq_sub_sub_integral_mul (f := F) primeIndicator
    (by linarith : 0 ≤ L) hLU (fun x hx => (hF x hx).differentiableAt) hint
  simp only [primeIndicator_sum] at hsum
  have hleft : (∑ k ∈ Finset.Ioc ⌊L⌋₊ ⌊U⌋₊, F k * primeIndicator k) =
      ∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, F p := by
    simp [primeIndicator, primeInterval, Finset.sum_filter, mul_ite]
  have hright : (∫ t in Set.Ioc L U, deriv F t * P t) = -(∫ t in L..U, D t * P t) := by
    rw [intervalIntegral.integral_of_le hLU, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change deriv F x * P x = -(D x * P x)
    rw [(hF x (Set.Ioc_subset_Icc_self hx)).deriv, neg_mul]
  rw [hleft] at hsum
  change _ = F U * P U - F L * P L - (∫ t in Set.Ioc L U, deriv F t * P t) at hsum
  rw [hright, sub_neg_eq_add] at hsum
  have hDP : IntervalIntegrable (fun t => D t * P t) volume L U := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hLU).mpr
    simpa only [primeIndicator_sum] using (integrableOn_mul_sum_Icc (m := 0) primeIndicator
      (by linarith : 0 ≤ L) (hD.integrableOn_compact isCompact_Icc)).mono_set Set.Ioc_subset_Icc_self
  have hi : (∫ t in L..U, D t * P t) ≤ B * ∫ t in L..U, g t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hLU hDP (hg.const_mul B)
    intro x hx
    calc
      _ ≤ D x * (B * (x / Real.log x)) := mul_le_mul_of_nonneg_left (hpnt x hx) (hD₀ x hx)
      _ = B * (D x * (x / Real.log x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdom x hx) hB
  have hend : F U * P U ≤ F U * (B * (U / Real.log U)) :=
    mul_le_mul_of_nonneg_left (hpnt U ⟨hLU, le_rfl⟩) hends.2
  have hstart : 0 ≤ F L * P L := mul_nonneg hends.1 (Nat.cast_nonneg _)
  rw [hsum, mul_add]
  linarith

/-- The weighted reciprocal prime mass for a fixed band of exponents. -/
theorem primeExponentBand_reciprocal_le {H A c d B : ℝ} (hH : 1 < H)
    (hc : 0 < c) (hcd : c ≤ d) (hsize : (Real.log H)⁻¹ ≤ A - d) (hB : 0 ≤ B)
    (hpnt : ∀ x ∈ Set.Icc (H ^ c) (H ^ d),
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ B * (x / Real.log x)) :
    (∑ p ∈ primeInterval ⌊H ^ c⌋₊ ⌊H ^ d⌋₊,
      ((p : ℝ) * (A - Real.log p / Real.log H))⁻¹) ≤
      B * ((d * Real.log H * (A - d))⁻¹ +
        ((Real.log d - Real.log (A - d)) - (Real.log c - Real.log (A - c))) / A) := by
  let L := H ^ c
  let U := H ^ d
  let ell := Real.log H
  let V (x : ℝ) := A - Real.log x / ell
  let F (x : ℝ) := (x * V x)⁻¹
  let D (x : ℝ) := (V x - ell⁻¹) / (x * V x) ^ 2
  let g (x : ℝ) := (x * Real.log x * V x)⁻¹
  have hH₀ : 0 < H := by linarith
  have dell : 0 < ell := Real.log_pos hH
  have hd : 0 < d := hc.trans_le hcd
  have hAd : 0 < A - d := (inv_pos.mpr dell).trans_le hsize
  have hAc : 0 < A - c := by linarith
  have hA : 0 < A := by linarith
  have hL : 1 < L := Real.one_lt_rpow hH hc
  have hLU : L ≤ U := Real.rpow_le_rpow_of_exponent_le hH.le hcd
  have hlogL : Real.log L = c * ell := by dsimp [L, ell]; rw [Real.log_rpow hH₀, mul_comm]
  have hlogU : Real.log U = d * ell := by dsimp [U, ell]; rw [Real.log_rpow hH₀, mul_comm]
  have hx₀ {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < x := by linarith [hx.1]
  have hlog₀ {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < Real.log x := Real.log_pos (hL.trans_le hx.1)
  have hV {x : ℝ} (hx : x ∈ Set.Icc L U) : ell⁻¹ ≤ V x := by
    have hlog := Real.log_le_log (hx₀ hx) hx.2
    rw [hlogU] at hlog
    have hu := (div_le_iff₀ dell).mpr hlog
    dsimp [V]
    linarith
  have hV₀ {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < V x := (inv_pos.mpr dell).trans_le (hV hx)
  have hLmem : L ∈ Set.Icc L U := ⟨le_rfl, hLU⟩
  have hUmem : U ∈ Set.Icc L U := ⟨hLU, le_rfl⟩
  have hcLog : ContinuousOn Real.log (Set.Icc L U) := fun x hx =>
    (Real.continuousAt_log (hx₀ hx).ne').continuousWithinAt
  have hcV : ContinuousOn V (Set.Icc L U) := continuousOn_const.sub (hcLog.div_const ell)
  have hdV (x : ℝ) (hx : x ∈ Set.Icc L U) : HasDerivAt V (0 - x⁻¹ / ell) x :=
    (hasDerivAt_const x A).sub ((Real.hasDerivAt_log (hx₀ hx).ne').div_const ell)
  have hdF (x : ℝ) (hx : x ∈ Set.Icc L U) : HasDerivAt F (-(D x)) x := by
    convert ((hasDerivAt_id x).mul (hdV x hx)).inv (mul_pos (hx₀ hx) (hV₀ hx)).ne' using 1
    · funext y
      rfl
    · change -((V x - ell⁻¹) / (x * V x) ^ 2) = -(1 * V x + x * (0 - x⁻¹ / ell)) / (x * V x) ^ 2
      field_simp [(hx₀ hx).ne', dell.ne', (hV₀ hx).ne']
      ring
  have hcD : ContinuousOn D (Set.Icc L U) :=
    (hcV.sub continuousOn_const).div ((continuousOn_id.mul hcV).pow 2) fun x hx =>
      pow_ne_zero _ (mul_pos (hx₀ hx) (hV₀ hx)).ne'
  have hg : IntervalIntegrable g volume L U :=
    (((continuousOn_id.mul hcLog).mul hcV).inv₀ fun x hx =>
      (mul_pos (mul_pos (hx₀ hx) (hlog₀ hx)) (hV₀ hx)).ne').intervalIntegrable_of_Icc hLU
  have hbound := primeInterval_weighted_le hL hLU hB hdF
    ⟨(inv_pos.mpr (mul_pos (hx₀ hLmem) (hV₀ hLmem))).le,
      (inv_pos.mpr (mul_pos (hx₀ hUmem) (hV₀ hUmem))).le⟩ hcD
    (fun x hx => div_nonneg (sub_nonneg.mpr (hV hx)) (sq_nonneg _)) hg
    (fun x hx => ?_) hpnt
  · have hUend : V U = A - d := by dsimp only [V]; rw [hlogU, mul_div_cancel_right₀ _ dell.ne']
    have hLend : V L = A - c := by dsimp only [V]; rw [hlogL, mul_div_cancel_right₀ _ dell.ne']
    have hend : F U * (U / Real.log U) = (d * ell * (A - d))⁻¹ := by
      dsimp only [F]
      rw [hUend, hlogU]
      field_simp [(hx₀ hUmem).ne', hAd.ne', hd.ne', dell.ne']
    let G (x : ℝ) := (Real.log (Real.log x) - Real.log (V x)) / A
    have hdG (x : ℝ) (hx : x ∈ Set.uIcc L U) : HasDerivAt G (g x) x := by
      rw [Set.uIcc_of_le hLU] at hx
      convert (((Real.hasDerivAt_log (hx₀ hx).ne').log (hlog₀ hx).ne').sub
        ((hdV x hx).log (hV₀ hx).ne')).div_const A using 1
      dsimp only [g]
      field_simp [(hx₀ hx).ne', (hlog₀ hx).ne', (hV₀ hx).ne', dell.ne', hA.ne']
      dsimp only [V]
      field_simp [dell.ne']
      ring
    rw [hend, intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hg] at hbound
    have hG : G U - G L =
        ((Real.log d - Real.log (A - d)) - (Real.log c - Real.log (A - c))) / A := by
      dsimp only [G]
      rw [hUend, hLend, hlogU, hlogL, Real.log_mul hd.ne' dell.ne', Real.log_mul hc.ne' dell.ne']
      ring
    rw [hG] at hbound
    exact hbound
  · have hh : D x ≤ V x / (x * V x) ^ 2 :=
      div_le_div_of_nonneg_right (sub_le_self _ (inv_nonneg.mpr dell.le)) (sq_nonneg _)
    calc
      _ ≤ (V x / (x * V x) ^ 2) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hh (div_nonneg (hx₀ hx).le (hlog₀ hx).le)
      _ = _ := by
        dsimp only [g]
        field_simp [(hx₀ hx).ne', (hlog₀ hx).ne', (hV₀ hx).ne']

end Dyadic2k.P3star
end

section
/-! Count prime triples in one fixed exponent slab of the enlarged region. -/

open scoped BigOperators

namespace Dyadic2k.P3star

theorem primeTripleSlab_card_le {H r a b c d B : ℝ} (hH : 1 < H) (hr : 1 ≤ r)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (hsize : (Real.log H)⁻¹ ≤ 1 - b - d) (hB : 0 ≤ B)
    (hpnt : ∀ x : ℝ, min (H ^ a) (min (H ^ c) (H ^ (1 - b - d))) ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ B * (x / Real.log x))
    (P : Finset (ℕ × ℕ × ℕ))
    (hP : ∀ t ∈ P, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      H ^ a < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ H ^ b ∧ H ^ c < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ H ^ d ∧
        (t.1 : ℝ) * t.2.1 * t.2.2 ≤ r ^ 3 * H) :
    (P.card : ℝ) ≤ B ^ 3 * r ^ 3 * (H / Real.log H) *
      ((b * Real.log H)⁻¹ + (Real.log b - Real.log a)) *
      ((d * Real.log H * (1 - b - d))⁻¹ +
        ((Real.log d - Real.log (1 - b - d)) - (Real.log c - Real.log (1 - b - c))) / (1 - b)) := by
  classical
  let A : ℝ := 1 - b
  let ell := Real.log H
  let Q := primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊
  let S := primeInterval ⌊H ^ c⌋₊ ⌊H ^ d⌋₊
  let Y (q u : ℕ) := r ^ 3 * H / ((q : ℝ) * u)
  let V (u : ℕ) := A - Real.log u / ell
  let F (u : ℕ) := ((u : ℝ) * V u)⁻¹
  let E₁ := (b * ell)⁻¹ + (Real.log b - Real.log a)
  let E₂ := (d * ell * (A - d))⁻¹ +
    ((Real.log d - Real.log (A - d)) - (Real.log c - Real.log (A - c))) / A
  have hH₀ : 0 < H := by linarith
  have hell : 0 < ell := Real.log_pos hH
  have hb : 0 < b := ha.trans_le hab
  have hr₀ : 0 ≤ r := by linarith
  have hr₃ : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ hr
  have hAd : 0 < A - d := (inv_pos.mpr hell).trans_le hsize
  have hmem {l u : ℝ} {n : ℕ} (hn : n.Prime) (hl : l < n) (hu : (n : ℝ) ≤ u) :
      n ∈ primeInterval ⌊l⌋₊ ⌊u⌋₊ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hn⟩
    · exact (Nat.floor_lt' hn.ne_zero).mpr hl
    · exact (Nat.le_floor_iff' hn.ne_zero).mpr hu
  have hinterval {l u : ℝ} {n : ℕ} (hn : n ∈ primeInterval ⌊l⌋₊ ⌊u⌋₊) :
      l < (n : ℝ) ∧ (n : ℝ) ≤ u := by
    obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hn
    exact ⟨(Nat.floor_lt' hprime.ne_zero).mp (Finset.mem_Ioc.mp hI).1,
      (Nat.le_floor_iff' hprime.ne_zero).mp (Finset.mem_Ioc.mp hI).2⟩
  let fibers (t : ℕ × ℕ) := (Nat.primesLE ⌊Y t.1 t.2⌋₊).map
    ⟨fun v => (t.1, t.2, v), fun _ _ h => congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h⟩
  have hsub : P ⊆ (Q ×ˢ S).biUnion fibers := by
    intro t ht
    obtain ⟨hq, hu, hv, hq₁, hq₂, hu₁, hu₂, hp⟩ := hP t ht
    have hqu : 0 < (t.1 : ℝ) * t.2.1 := by
      exact_mod_cast Nat.mul_pos hq.pos hu.pos
    have hY : (t.2.2 : ℝ) ≤ Y t.1 t.2.1 := (le_div_iff₀ hqu).mpr (by simpa [mul_comm, mul_assoc, mul_left_comm] using hp)
    refine Finset.mem_biUnion.mpr ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨hmem hq hq₁ hq₂, hmem hu hu₁ hu₂⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨t.2.2, Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hv.ne_zero).mpr hY, hv⟩, rfl⟩
  have hcard : (P.card : ℝ) ≤ ∑ q ∈ Q, ∑ u ∈ S, (Nat.primeCounting ⌊Y q u⌋₊ : ℝ) := by
    have hh : P.card ≤ ∑ t ∈ Q ×ˢ S, (fibers t).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast (show P.card ≤ ∑ q ∈ Q, ∑ u ∈ S, Nat.primeCounting ⌊Y q u⌋₊ by
      simpa only [fibers, Finset.card_map, Nat.primesLE_card_eq_primeCounting, Finset.sum_product] using hh)
  have hF₀ {u : ℕ} (hu : u ∈ S) : 0 ≤ F u := by
    have hlog := Real.log_le_log ((Real.rpow_pos_of_pos hH₀ c).trans (hinterval hu).1) (hinterval hu).2
    have hv : 0 < V u := by
      rw [Real.log_rpow hH₀] at hlog
      have hdlog : Real.log u / ell ≤ d := (div_le_iff₀ hell).mpr (by simpa [ell, mul_comm] using hlog)
      dsimp [V]; linarith
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hv.le)
  have hpi {q u : ℕ} (hq : q ∈ Q) (hu : u ∈ S) :
      (Nat.primeCounting ⌊Y q u⌋₊ : ℝ) ≤
        (B * r ^ 3 * (H / ell)) * ((q : ℝ)⁻¹ * F u) := by
    obtain ⟨hq₁, hq₂⟩ := hinterval hq
    obtain ⟨hu₁, hu₂⟩ := hinterval hu
    have hq₀ := (Real.rpow_pos_of_pos hH₀ a).trans hq₁
    have hu₀ := (Real.rpow_pos_of_pos hH₀ c).trans hu₁
    have hV₀ : 0 < V u := by
      have hlog := Real.log_le_log hu₀ hu₂
      rw [Real.log_rpow hH₀] at hlog
      have hdlog : Real.log u / ell ≤ d := (div_le_iff₀ hell).mpr (by simpa [ell, mul_comm] using hlog)
      dsimp [V]; linarith
    have hY₁ : H ^ A / (u : ℝ) ≤ Y q u := by
      have hh : H ^ A * (q : ℝ) ≤ H := by
        calc
          _ ≤ H ^ A * H ^ b := mul_le_mul_of_nonneg_left hq₂ (Real.rpow_nonneg hH₀.le _)
          _ = H := by rw [← Real.rpow_add hH₀, show A + b = 1 by dsimp [A]; ring, Real.rpow_one]
      dsimp only [Y]
      apply (div_le_div_iff₀ hu₀ (mul_pos hq₀ hu₀)).mpr
      calc
        _ = (H ^ A * (q : ℝ)) * u := by ring
        _ ≤ H * u := mul_le_mul_of_nonneg_right hh hu₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hr₃ hH₀.le) hu₀.le
    have hY₂ : H ^ (A - d) ≤ Y q u := by
      apply le_trans _ hY₁
      apply (le_div_iff₀ hu₀).mpr
      calc
        _ ≤ H ^ (A - d) * H ^ d := mul_le_mul_of_nonneg_left hu₂ (Real.rpow_nonneg hH₀.le _)
        _ = _ := by rw [← Real.rpow_add hH₀, sub_add_cancel]
    have hlogY := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hH₀ A) hu₀) hY₁
    rw [Real.log_div (Real.rpow_pos_of_pos hH₀ A).ne' hu₀.ne', Real.log_rpow hH₀] at hlogY
    have hden : ell * V u ≤ Real.log (Y q u) := by
      convert hlogY using 1
      dsimp [V, ell]
      field_simp [show Real.log H ≠ 0 from hell.ne']
    calc
      _ ≤ B * (Y q u / Real.log (Y q u)) := hpnt _
        ((min_le_right _ _).trans ((min_le_right _ _).trans hY₂))
      _ ≤ B * (Y q u / (ell * V u)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by dsimp [Y]; positivity) (mul_pos hell hV₀) hden) hB
      _ = _ := by
        dsimp only [Y, F]
        field_simp [hq₀.ne', hu₀.ne', hell.ne', hV₀.ne']
  have hqsum : (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ B * E₁ := by
    have h := primeInterval_reciprocal_le (Real.one_lt_rpow hH ha)
      (Real.rpow_le_rpow_of_exponent_le hH.le hab) (fun x hx => hpnt x ((min_le_left _ _).trans hx.1))
    rw [Real.log_rpow hH₀, Real.log_rpow hH₀,
      Real.log_mul hb.ne' (Real.log_pos hH).ne', Real.log_mul ha.ne' (Real.log_pos hH).ne'] at h
    convert h using 1
    dsimp [E₁, ell]
    ring_nf
  have husum : (∑ u ∈ S, F u) ≤ B * E₂ :=
    primeExponentBand_reciprocal_le hH hc hcd hsize hB
      (fun x hx => hpnt x ((min_le_right _ _).trans ((min_le_left _ _).trans hx.1)))
  have hq₀ : 0 ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have hu₀ : 0 ≤ ∑ u ∈ S, F u := Finset.sum_nonneg fun _ hu => hF₀ hu
  have hK : 0 ≤ B * r ^ 3 * (H / ell) := by positivity
  calc
    _ ≤ ∑ q ∈ Q, ∑ u ∈ S, (Nat.primeCounting ⌊Y q u⌋₊ : ℝ) := hcard
    _ ≤ ∑ q ∈ Q, ∑ u ∈ S, (B * r ^ 3 * (H / ell)) * ((q : ℝ)⁻¹ * F u) :=
      Finset.sum_le_sum fun _ hq => Finset.sum_le_sum fun _ hu => hpi hq hu
    _ = (B * r ^ 3 * (H / ell)) * ((∑ q ∈ Q, (q : ℝ)⁻¹) * ∑ u ∈ S, F u) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ (B * r ^ 3 * (H / ell)) * ((B * E₁) * (B * E₂)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hqsum husum hu₀ (hq₀.trans hqsum)) hK
    _ = _ := by dsimp [E₁, E₂, A, ell]; ring

end Dyadic2k.P3star
end

section
/-! Bound the total principal mass of the covering boxes by the certified grid. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star


private noncomputable def pntFactor : ℝ := 1 + 1 / 50000
private noncomputable def coverRatio : ℝ := 1 + ((2 : ℝ) ^ (16 : ℕ))⁻¹

private noncomputable def gridKernel (i : ℕ) : ℝ :=
  let A := mainMassRemaining i
  let d := mainMassUpper i
  let c := mainMassLower
  ((Real.log d - Real.log (A - d)) - (Real.log c - Real.log (A - c))) / A

private noncomputable def gridBound (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range mainMassGridSize,
    (x / mainMassGrid (i + 1) + (Real.log (mainMassGrid (i + 1)) - Real.log (mainMassGrid i))) *
      (x / (mainMassUpper i * (mainMassRemaining i - mainMassUpper i)) + gridKernel i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem grid_data {i : ℕ} (hi : i < mainMassGridSize) :
    (1 / 10 : ℝ) ≤ mainMassGrid i ∧ mainMassGrid i ≤ mainMassGrid (i + 1) ∧
      mainMassGrid (i + 1) ≤ mainMassStop ∧ (1 / 10 : ℝ) ≤ mainMassLower ∧
      mainMassLower ≤ mainMassUpper i ∧ (1 / 10 : ℝ) ≤ mainMassRemaining i - mainMassUpper i := by
  obtain ⟨ht, hnext, hc, hcd, hA⟩ := mainMass_grid_order hi
  exact ⟨ht, hnext.le, (mainMassGrid_mem (Nat.succ_le_of_lt hi)).2, hc, hcd, hA⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem grid_kernel_eq {i : ℕ} (hi : i < mainMassGridSize) :
    gridKernel i = mainMassGrid i * mainMassGridDensity i := by
  obtain ⟨ht, _, _, hc, hcd, hdA⟩ := grid_data hi
  have hd : 0 < mainMassUpper i := by linarith
  have hc' : 0 < mainMassLower := by linarith
  have hAd : 0 < mainMassRemaining i - mainMassUpper i := by linarith
  have hAc : 0 < mainMassRemaining i - mainMassLower := by linarith
  have hA : 0 < mainMassRemaining i := by linarith
  have ht' : 0 < mainMassGrid i := by linarith
  unfold gridKernel mainMassGridDensity
  dsimp only
  rw [Real.log_div (mul_pos hd hAc).ne' (mul_pos hc' hAd).ne',
    Real.log_mul hd.ne' hAc.ne', Real.log_mul hc'.ne' hAd.ne']
  field_simp [ht'.ne', hA.ne']
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem grid_kernel_nonneg {i : ℕ} (hi : i < mainMassGridSize) : 0 ≤ gridKernel i := by
  rw [grid_kernel_eq hi]
  exact mul_nonneg (by linarith [(mainMass_grid_order hi).1]) (mainMassGridDensity_nonneg hi.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem gridBound_zero_lt : gridBound 0 < (3591 : ℝ) / 10000 := by
  unfold gridBound
  simp only [zero_div, zero_add]
  calc
    _ ≤ ∑ i ∈ Finset.range mainMassGridSize, mainMassStep * mainMassGridDensity i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨ha, hab, _, _, _, _⟩ := grid_data hi'
      have ha' : 0 < mainMassGrid i := by linarith
      have hb' := ha'.trans_le hab
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb' ha')
      rw [Real.log_div hb'.ne' ha'.ne'] at hlog
      have hnext : mainMassGrid (i + 1) - mainMassGrid i = mainMassStep := by
        rw [mainMassGrid_succ, add_sub_cancel_left]
      have hratio : mainMassGrid (i + 1) / mainMassGrid i - 1 = mainMassStep / mainMassGrid i := by
        rw [← hnext, sub_div, div_self ha'.ne']
      rw [hratio] at hlog
      calc
        _ ≤ (mainMassStep / mainMassGrid i) * gridKernel i :=
          mul_le_mul_of_nonneg_right hlog (grid_kernel_nonneg hi')
        _ = _ := by rw [grid_kernel_eq hi']; field_simp [ha'.ne']
    _ = mainMassStep * (∑ i ∈ Finset.range mainMassGridSize, mainMassGridDensity i) :=
      (Finset.mul_sum ..).symm
    _ < _ := mainMass_grid_bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem gridBound_continuous : Continuous gridBound := by
  unfold gridBound
  apply continuous_finsetSum
  intro i _
  exact ((continuous_id.div_const _).add continuous_const).mul
    ((continuous_id.div_const _).add continuous_const)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem grid_cell {a h x : ℝ} (ha : a < x) {N : ℕ}
    (hb : x ≤ a + h * N) : ∃ i < N, a + h * i < x ∧ x ≤ a + h * (i + 1 : ℕ) := by
  induction N with
  | zero => simp at hb; linarith
  | succ N ih =>
      by_cases hx : x ≤ a + h * N
      · obtain ⟨i, hi, hi₁, hi₂⟩ := ih hx
        exact ⟨i, hi.trans (Nat.lt_succ_self _), hi₁, hi₂⟩
      · exact ⟨N, Nat.lt_succ_self _, lt_of_not_ge hx, hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem relaxed_card_le_gridBound (H : ℕ) (hH : 1 < (H : ℝ))
    (hlarge : 32 < (H : ℝ) ^ mainMassSlack) (hlog : (Real.log H)⁻¹ ≤ 1 / 10)
    (hpnt : ∀ x : ℝ, (H : ℝ) ^ (1 / 10 : ℝ) ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ pntFactor * (x / Real.log x)) :
    let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
    let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
    ((relaxedPrimeTuples H z₀ z₁ coverRatio).card : ℝ) ≤
      pntFactor ^ 3 * coverRatio ^ 3 * ((H : ℝ) / Real.log H) * gridBound (Real.log H)⁻¹ := by
  classical
  intro z₀ z₁
  let r := coverRatio
  let ell := Real.log H
  let P := relaxedPrimeTuples H z₀ z₁ r
  let Q (i : ℕ) := P.filter fun t =>
    (H : ℝ) ^ mainMassGrid i < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (H : ℝ) ^ mainMassGrid (i + 1)
  have hH₀ : (0 : ℝ) < H := by linarith
  have hr : 1 ≤ r := by norm_num [r, coverRatio]
  have hr' : r < 2 := by norm_num [r, coverRatio]
  have hcancel {x y : ℝ} (h : r * x < r * y) : x < y := by
    by_contra! hle
    exact not_le_of_gt h (mul_le_mul_of_nonneg_left hle (by linarith))
  have hell : 0 < ell := Real.log_pos hH
  have hs₀ : (H : ℝ) ^ (63 / 500 : ℝ) ≤ z₀ := Nat.le_ceil _
  have hs₁ : (H : ℝ) ^ (1 / 3 : ℝ) ≤ z₁ := Nat.le_ceil _
  have hz₁ : (z₁ : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 3 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hH₀.le (1 / 3 : ℝ))
    have hp : 1 ≤ (H : ℝ) ^ (1 / 3 : ℝ) := (Real.one_lt_rpow hH (by norm_num)).le
    dsimp only [z₁]
    linarith
  have hcover₀ : r * (H : ℝ) ^ mainMassStart < (H : ℝ) ^ (63 / 500 : ℝ) := by
    rw [show (63 / 500 : ℝ) = mainMassStart + mainMassSlack by
      norm_num [mainMassStart, mainMassSlack], Real.rpow_add hH₀]
    rw [mul_comm r]
    exact mul_lt_mul_of_pos_left (hr'.trans ((by norm_num : (2 : ℝ) < 32).trans hlarge))
      (Real.rpow_pos_of_pos hH₀ _)
  have hcover₁ : r * (z₁ : ℝ) < (H : ℝ) ^ mainMassStop := by
    calc
      _ ≤ r * (2 * (H : ℝ) ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hz₁ (by linarith)
      _ < (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ mainMassSlack := by
        rw [← mul_assoc, mul_comm (r * 2)]
        apply mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hH₀ _)
      _ = _ := by rw [← Real.rpow_add hH₀]; rfl
  have hcover₂ : r * (H : ℝ) ^ mainMassLower < (H : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (1 / 3 : ℝ) = mainMassLower + mainMassSlack by
      norm_num [mainMassLower, mainMassSlack], Real.rpow_add hH₀]
    rw [mul_comm r]
    exact mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hH₀ _)
  have hsub : P ⊆ (Finset.range mainMassGridSize).biUnion Q := by
    intro t ht
    obtain ⟨htPr, ht₀, ht₁, _, _, _⟩ := Finset.mem_filter.mp ht
    have htP := (Nat.mem_primesLE.mp (Finset.mem_product.mp htPr).1).2
    have htpos : 0 < (t.1 : ℝ) := by exact_mod_cast htP.pos
    have ha : (H : ℝ) ^ mainMassStart < (t.1 : ℝ) := hcancel (hcover₀.trans_le (hs₀.trans ht₀))
    have hb : (t.1 : ℝ) ≤ (H : ℝ) ^ mainMassStop := (ht₁.trans hcover₁).le
    have ha' : mainMassStart < Real.log t.1 / ell := by
      apply (lt_div_iff₀ hell).mpr
      simpa only [Real.log_rpow hH₀, mul_comm, ell] using
        Real.log_lt_log (Real.rpow_pos_of_pos hH₀ mainMassStart) ha
    have hb' : Real.log t.1 / ell ≤ mainMassStart + mainMassStep * mainMassGridSize := by
      have he : mainMassStart + mainMassStep * mainMassGridSize = mainMassStop := by
        change mainMassGrid mainMassGridSize = mainMassStop
        exact mainMassGrid_end
      rw [he]
      apply (div_le_iff₀ hell).mpr
      simpa only [Real.log_rpow hH₀, mul_comm, ell] using Real.log_le_log htpos hb
    obtain ⟨i, hi, hi₁, hi₂⟩ := grid_cell ha' hb'
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
    · by_contra! hbad
      have hbad' := Real.log_le_log htpos hbad
      rw [Real.log_rpow hH₀] at hbad'
      have hgood := (lt_div_iff₀ hell).mp hi₁
      change mainMassGrid i * ell < Real.log t.1 at hgood
      linarith only [hgood, hbad']
    · by_contra! hbad
      have hbad' := Real.log_lt_log (Real.rpow_pos_of_pos hH₀ _) hbad
      rw [Real.log_rpow hH₀] at hbad'
      have hgood := (div_le_iff₀ hell).mp hi₂
      change Real.log t.1 ≤ mainMassGrid (i + 1) * ell at hgood
      linarith only [hgood, hbad']
  have hslab (i : ℕ) (hi : i ∈ Finset.range mainMassGridSize) :
      ((Q i).card : ℝ) ≤ pntFactor ^ 3 * r ^ 3 * ((H : ℝ) / ell) *
        ((ell⁻¹ / mainMassGrid (i + 1) + (Real.log (mainMassGrid (i + 1)) - Real.log (mainMassGrid i))) *
          (ell⁻¹ / (mainMassUpper i * (mainMassRemaining i - mainMassUpper i)) + gridKernel i)) := by
    obtain ⟨ha, hab, _, hc, hcd, hAd⟩ := grid_data (Finset.mem_range.mp hi)
    have hA : 1 - mainMassGrid (i + 1) = mainMassRemaining i := by
      rw [mainMassGrid_succ, mainMassRemaining]
      ring
    have hpnt' (x : ℝ) (hx : min ((H : ℝ) ^ mainMassGrid i)
        (min ((H : ℝ) ^ mainMassLower) ((H : ℝ) ^ (1 - mainMassGrid (i + 1) - mainMassUpper i))) ≤ x) := by
      apply hpnt x (le_trans ?_ hx)
      rw [hA]
      exact le_min (Real.rpow_le_rpow_of_exponent_le hH.le ha)
        (le_min (Real.rpow_le_rpow_of_exponent_le hH.le hc) (Real.rpow_le_rpow_of_exponent_le hH.le hAd))
    have hcnt := primeTripleSlab_card_le hH hr (show 0 < mainMassGrid i by linarith) hab
      (show 0 < mainMassLower by linarith) hcd (by rw [hA]; exact hlog.trans hAd)
      (show 0 ≤ pntFactor by norm_num [pntFactor]) hpnt' (Q i) (fun t ht => ?_)
    · rw [hA] at hcnt
      convert hcnt using 1
      dsimp only [gridKernel, ell]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · obtain ⟨ht, hq₁, hq₂⟩ := Finset.mem_filter.mp ht
      obtain ⟨htPr, _, _, hu, huv, hprod⟩ := Finset.mem_filter.mp ht
      obtain ⟨hqP₀, huvP₀⟩ := Finset.mem_product.mp htPr
      obtain ⟨huP₀, hvP₀⟩ := Finset.mem_product.mp huvP₀
      refine ⟨(Nat.mem_primesLE.mp hqP₀).2, (Nat.mem_primesLE.mp huP₀).2, (Nat.mem_primesLE.mp hvP₀).2,
        hq₁, hq₂, hcancel (hcover₂.trans_le (hs₁.trans hu)), ?_, hprod⟩
      have hq₀ := (Real.rpow_pos_of_pos hH₀ (mainMassGrid i)).trans hq₁
      have hu₀ : 0 ≤ (t.2.1 : ℝ) := Nat.cast_nonneg _
      have hsquare : ((t.2.1 : ℝ) ^ 2) ≤ r ^ 5 * H / (t.1 : ℝ) := by
        apply (le_div_iff₀ hq₀).mpr
        calc
          _ ≤ ((t.2.1 : ℝ) * (r ^ 2 * t.2.2)) * (t.1 : ℝ) := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hu₀) hq₀.le
          _ = r ^ 2 * ((t.1 : ℝ) * t.2.1 * t.2.2) := by ring
          _ ≤ _ := by simpa only [← mul_assoc, ← pow_add] using mul_le_mul_of_nonneg_left hprod (sq_nonneg r)
      apply (sq_le_sq₀ hu₀ (Real.rpow_nonneg hH₀.le _)).mp
      calc
        _ ≤ r ^ 5 * H / (t.1 : ℝ) := hsquare
        _ ≤ r ^ 5 * H / (H : ℝ) ^ mainMassGrid i :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hH₀ _) hq₁.le
        _ = r ^ 5 * (H : ℝ) ^ (1 - mainMassGrid i) := by
          rw [mul_div_assoc, Real.rpow_sub hH₀, Real.rpow_one]
        _ ≤ ((H : ℝ) ^ mainMassSlack) ^ 2 * (H : ℝ) ^ (1 - mainMassGrid i) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hH₀.le _)
          have h₁ : r ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hr'.le _
          exact h₁.trans (by nlinarith [sq_nonneg ((H : ℝ) ^ mainMassSlack - 32)])
        _ = ((H : ℝ) ^ mainMassUpper i) ^ 2 := by
          simp only [← Real.rpow_mul_natCast hH₀.le]
          rw [← Real.rpow_add hH₀]
          congr 1
          unfold mainMassUpper
          push_cast
          ring
  have hcard : (P.card : ℝ) ≤ ∑ i ∈ Finset.range mainMassGridSize, ((Q i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact hcard.trans (by unfold gridBound; rw [Finset.mul_sum]; exact Finset.sum_le_sum hslab)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem p3star_mainMass_eventually : ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2 ^ k
    let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
    let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
    (∑ i ∈ admissibleDyadicBoxes 16 k z₀ z₁,
      ((binPrimes 16 i.1).card : ℝ) * (binPrimes 16 i.2.1).card * (binPrimes 16 i.2.2).card) ≤
      (3592 / 10000 : ℝ) * ((H : ℝ) / Real.log H) := by
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have htau : 0 < mainMassSlack := by norm_num [mainMassSlack]
  have hpow : ∀ᶠ k : ℕ in atTop, 32 < H k ^ mainMassSlack :=
    ((tendsto_rpow_atTop htau).comp hH).eventually_gt_atTop 32
  have hlog := Real.tendsto_log_atTop.comp hH
  have hinv := tendsto_inv_atTop_zero.comp hlog
  have hlim := (gridBound_continuous.tendsto 0).comp hinv |>.const_mul (pntFactor ^ 3 * coverRatio ^ 3)
  have hmargin : pntFactor ^ 3 * coverRatio ^ 3 * gridBound 0 < (3592 / 10000 : ℝ) := by
    calc
      _ < pntFactor ^ 3 * coverRatio ^ 3 * (3591 / 10000 : ℝ) :=
        mul_lt_mul_of_pos_left gridBound_zero_lt (by norm_num [pntFactor, coverRatio])
      _ < _ := by norm_num [pntFactor, coverRatio]
  obtain ⟨X, hX⟩ := eventually_atTop.mp (primeCounting_eventually_le (1 / 50000) (by norm_num))
  have hpntbase : ∀ᶠ k : ℕ in atTop, X ≤ H k ^ (1 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hH).eventually_ge_atTop X
  filter_upwards [hH.eventually_gt_atTop 1, hpow, hlog.eventually_ge_atTop 10,
    hpntbase, hlim.eventually (eventually_lt_nhds hmargin)] with k hk₀ hk₁ hk₂ hk₃ hk₄
  have hinv₁ : (Real.log (H k))⁻¹ ≤ 1 / 10 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hk₂
  have hpnt x (hx : H k ^ (1 / 10 : ℝ) ≤ x) := hX x (hk₃.trans hx)
  have hmass := relaxed_card_le_gridBound (2 ^ k) hk₀ hk₁ hinv₁ hpnt
  have hfinite := sum_card_binPrimes_le_relaxed 16 k
    ⌈(H k) ^ (63 / 500 : ℝ)⌉₊ ⌈(H k) ^ (1 / 3 : ℝ)⌉₊
  have hfinite' : (∑ i ∈ admissibleDyadicBoxes 16 k ⌈(H k) ^ (63 / 500 : ℝ)⌉₊
      ⌈(H k) ^ (1 / 3 : ℝ)⌉₊,
      ((binPrimes 16 i.1).card : ℝ) * (binPrimes 16 i.2.1).card * (binPrimes 16 i.2.2).card) ≤
      ((relaxedPrimeTuples (2 ^ k) ⌈(H k) ^ (63 / 500 : ℝ)⌉₊
        ⌈(H k) ^ (1 / 3 : ℝ)⌉₊ coverRatio).card : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hfinite
    simpa only [Nat.cast_sum, Nat.cast_mul, coverRatio] using hc
  refine hfinite'.trans (hmass.trans ?_)
  change pntFactor ^ 3 * coverRatio ^ 3 * (H k / Real.log (H k)) * gridBound (Real.log (H k))⁻¹ ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hk₄.le (div_nonneg (by linarith) (Real.log_pos hk₀).le)

end Dyadic2k.P3star
end

section
/-! Assemble the frozen P3* estimate from the verified upper sieve. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

private theorem dyadic_cast_tendsto : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))

private theorem floor_rpow_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => ⌊x ^ β⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hβ)

private theorem log_floor_rpow_ratio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.log (⌊x ^ β⌋₊ : ℕ) / Real.log x) atTop (nhds β) := by
  have hlog := Real.tendsto_log_atTop
  have hp := tendsto_rpow_atTop hβ
  have hlow : Tendsto (fun x : ℝ => β - Real.log 2 / Real.log x) atTop (nhds β) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
  have hb : ∀ᶠ x : ℝ in atTop, β - Real.log 2 / Real.log x ≤
      Real.log (⌊x ^ β⌋₊ : ℕ) / Real.log x ∧ Real.log (⌊x ^ β⌋₊ : ℕ) / Real.log x ≤ β := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hp.eventually_ge_atTop 2] with x hx hx2
    have hx₀ : 0 < x := by linarith
    have hlogx := Real.log_pos hx
    have hpow := Real.rpow_pos_of_pos hx₀ β
    have hfloor₁ : x ^ β / 2 ≤ (⌊x ^ β⌋₊ : ℕ) := by
      linarith [Nat.sub_one_lt_floor (x ^ β)]
    have hfloor₂ : (⌊x ^ β⌋₊ : ℕ) ≤ x ^ β := Nat.floor_le hpow.le
    have hfloor₀ : (0 : ℝ) < (⌊x ^ β⌋₊ : ℕ) := (div_pos hpow (by norm_num)).trans_le hfloor₁
    have h₁ := Real.log_le_log (div_pos hpow (by norm_num)) hfloor₁
    have h₂ := Real.log_le_log hfloor₀ hfloor₂
    rw [Real.log_div hpow.ne' (by norm_num), Real.log_rpow hx₀] at h₁
    rw [Real.log_rpow hx₀] at h₂
    constructor
    · apply (le_div_iff₀ hlogx).mpr
      convert h₁ using 1
      field_simp [hlogx.ne']
    · exact (div_le_iff₀ hlogx).mpr (by simpa [mul_comm] using h₂)
  exact hlow.squeeze' tendsto_const_nhds (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

private theorem selbergDenominator_pos {R : ℕ} (hR : 1 ≤ R) : 0 < selbergDenominator R := by
  rw [selbergDenominator_eq_filter]
  let S := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ ¬2 ∣ n)
  have h₁ : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, by simp⟩
  have hnonneg (n : ℕ) (hn : n ∈ S) : 0 ≤ ∏ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnot := (Finset.mem_filter.mp hn).2.2
    have hp₂ : 2 < p := lt_of_le_of_ne hprime.two_le
      fun he => hnot (he ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
    exact div_nonneg zero_le_one (by linarith)
  have hsum := Finset.single_le_sum
    (f := fun n : ℕ => ∏ p ∈ n.primeFactors, (1 : ℝ) / (((p : ℕ) : ℝ) - 2)) hnonneg h₁
  exact (by norm_num : (0 : ℝ) < ∏ p ∈ Nat.primeFactors 1, (1 : ℝ) / (((p : ℕ) : ℝ) - 2)).trans_le hsum

private theorem dyadic_selberg_factor_eventually :
    ∀ᶠ k : ℕ in atTop,
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      let R : ℕ := ⌊H ^ (2499 / 10000 : ℝ)⌋₊
      2 ≤ R ∧ Real.log H / selbergDenominator R ≤ 661 / 125 := by
  let β : ℝ := 2499 / 10000
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  let R (k : ℕ) : ℕ := ⌊H k ^ β⌋₊
  have hβ : 0 < β := by norm_num [β]
  have hR : Tendsto R atTop atTop := (floor_rpow_tendsto hβ).comp dyadic_cast_tendsto
  have hlogR := (log_floor_rpow_ratio hβ).comp dyadic_cast_tendsto
  have hden := (selbergDenominator_reciprocal_tendsto.comp hR).div hlogR hβ.ne'
  have hlt : 2 * twinConstant / β < 661 / 125 := by
    apply (div_lt_iff₀ hβ).mpr
    dsimp [β]
    nlinarith [twinConstant_lt]
  filter_upwards [hR.eventually_ge_atTop 2, hden.eventually (eventually_lt_nhds hlt),
    dyadic_cast_tendsto.eventually_gt_atTop 1] with k hk hd hkH
  change 2 ≤ R k ∧ Real.log (H k) / selbergDenominator (R k) ≤ _
  refine ⟨hk, ?_⟩
  have hl₁ : 0 < Real.log (H k) := Real.log_pos hkH
  have hl₂ : 0 < Real.log (R k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R k by omega))
  have hG := selbergDenominator_pos (show 1 ≤ R k by omega)
  change (Real.log (R k : ℝ) / selbergDenominator (R k)) /
    (Real.log (R k : ℝ) / Real.log (H k)) < _ at hd
  have heq : (Real.log (R k : ℝ) / selbergDenominator (R k)) /
      (Real.log (R k : ℝ) / Real.log (H k)) = Real.log (H k) / selbergDenominator (R k) := by
    field_simp [hl₁.ne', hl₂.ne', hG.ne']
  rw [heq] at hd
  exact hd.le

theorem p3star_primeCount_eventually (hGRH : Goldbach.GRH) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (((tripleCarrier H z₀ z₁).filter Nat.Prime).card : ℝ) ≤
        (18997 / 10000 : ℝ) * ((H : ℝ) / Real.log H ^ 2) := by
  obtain ⟨C, hC, hc⟩ := grh_primeBoxGapCount_upper hGRH
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 63 / 500)).comp dyadic_cast_tendsto)
  have herr := dyadicBoxError_eventually_sum_le 16 hC.le (ε := 1 / 10000) (by norm_num)
  filter_upwards [dyadic_selberg_factor_eventually, p3star_mainMass_eventually, herr,
    hpow.eventually_ge_atTop (2 ^ (16 : ℕ)), dyadic_cast_tendsto.eventually_gt_atTop 1]
    with k hk hmass herror hpowk hH
  let H : ℕ := 2 ^ k
  let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
  let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let R : ℕ := ⌊(H : ℝ) ^ (2499 / 10000 : ℝ)⌋₊
  let I := admissibleDyadicBoxes 16 k z₀ z₁
  let m (i : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
    ((binPrimes 16 i.1).card : ℝ) * (binPrimes 16 i.2.1).card * (binPrimes 16 i.2.2).card
  let G := selbergDenominator R
  let B (i : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
    primeBoxGapCount H (binPrimes 16 i.1) (binPrimes 16 i.2.1) (binPrimes 16 i.2.2)
  obtain ⟨hR, hGbound⟩ := hk
  change 2 ≤ R at hR
  have hz₀ : 2 ^ (16 : ℕ) ≤ z₀ := by exact_mod_cast hpowk.trans (Nat.le_ceil ((H : ℝ) ^ (63 / 500 : ℝ)))
  have hG : 0 < G := selbergDenominator_pos (by omega)
  have hlogH : 0 < Real.log H := Real.log_pos hH
  have hbox (i) (hi : i ∈ I) : (B i : ℝ) ≤ m i / G + dyadicBoxError C 16 k R i := by
    have hparts := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    obtain ⟨ha, hb⟩ := hparts
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp hb
    obtain ⟨ha₀, ha₁, ha₂⟩ := bin_bounds ha
    obtain ⟨hb₀, hb₁, hb₂⟩ := bin_bounds hb
    obtain ⟨hd₀, hd₁, hd₂⟩ := bin_bounds hd
    have h := hc k R (binStart 16 i.1 - 1) (binEnd 16 i.1)
      (binStart 16 i.2.1 - 1) (binEnd 16 i.2.1)
      (binStart 16 i.2.2 - 1) (binEnd 16 i.2.2)
      hR (by omega) (by omega) ha₂.le (by omega) (by omega) hb₂.le (by omega) (by omega) hd₂.le
    simpa only [B, m, G, binPrimes, dyadicBoxError, add_assoc] using h
  have hsumBox : (((tripleCarrier H z₀ z₁).filter Nat.Prime).card : ℝ) ≤ ∑ i ∈ I, (B i : ℝ) := by
    exact_mod_cast prime_count_le_sum_dyadic_box_counts (s := 16) hz₀
  calc
    _ ≤ ∑ i ∈ I, (B i : ℝ) := hsumBox
    _ ≤ ∑ i ∈ I, (m i / G + dyadicBoxError C 16 k R i) := Finset.sum_le_sum hbox
    _ = (∑ i ∈ I, m i) / G + ∑ i ∈ I, dyadicBoxError C 16 k R i := by
      rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ((3592 / 10000 : ℝ) * ((H : ℝ) / Real.log H)) / G +
        (1 / 10000 : ℝ) * ((H : ℝ) / Real.log H ^ 2) :=
      (add_le_add) (div_le_div_of_nonneg_right hmass hG.le) (herror z₁)
    _ = (3592 / 10000 : ℝ) * (Real.log H / G) * ((H : ℝ) / Real.log H ^ 2) +
        (1 / 10000 : ℝ) * ((H : ℝ) / Real.log H ^ 2) := by
      field_simp [hlogH.ne', hG.ne']
    _ ≤ _ := by
      have hcoef : (3592 / 10000 : ℝ) * (Real.log H / G) + 1 / 10000 ≤ 18997 / 10000 := by
        linarith [mul_le_mul_of_nonneg_left hGbound (by norm_num : (0 : ℝ) ≤ 3592 / 10000)]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- The frozen upper bound on the dyadic exceptional `P₃*` contribution. -/
theorem frozen_p3star_upper_sieve_grh :
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let rough := fun m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p
      let band := fun m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
      let triple := fun m : ℕ => rough m ∧ m.primeFactorsList.length = 3 ∧ (band m).card = 1 ∧
        ∀ q ∈ band m, ¬ (q ^ 2 ∣ m)
      let square := fun m : ℕ => rough m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ m
      let ind := fun P : Prop => @ite ℝ P (Classical.propDecidable P) 1 0
      (Finset.Ico 1 H).sum (fun n => ArithmeticFunction.vonMangoldt n *
        (ind (triple (H - n)) + ind (square (H - n)))) ≤ 190 / 100 * ((H : ℝ) / Real.log H) := by
  intro hGRH
  exact frozen_p3star_of_primeCount (18997 / 10000) (by norm_num) (p3star_primeCount_eventually hGRH)

end Dyadic2k.P3star
end

