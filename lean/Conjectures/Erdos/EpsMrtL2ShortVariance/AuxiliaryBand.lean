import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def auxiliaryAlpha : ℝ := 9797 / 10000

def auxiliaryLower (L : ℝ) : ℝ := Real.exp (L ^ auxiliaryAlpha)

def auxiliaryUpper (L : ℝ) : ℝ := Real.exp (L / (1000 * Real.log L))

theorem auxiliary_bin_weight_bound {R U V : ℝ} (hR : 0 < R) (hU : 0 < U)
    (hRU : 4 ≤ R * U) :
    (∑ k ∈ Icc ⌊R * U⌋₊ ⌊R * V⌋₊, ((k : ℝ) / R)⁻¹ ^ 3) ≤ 4 * R / U ^ 2 := by
  let J := ⌊R * U⌋₊
  let M := J - 1
  let N := max M ⌊R * V⌋₊
  have hJ : 1 ≤ J := Nat.le_floor (by push_cast; linarith)
  have hM : (R * U) / 2 ≤ (M : ℝ) := by
    have hj := Nat.lt_floor_add_one (R * U)
    change R * U < (J : ℝ) + 1 at hj
    change _ ≤ (((J - 1 : ℕ) : ℝ))
    rw [Nat.cast_sub hJ, Nat.cast_one]
    linarith
  have hM0 : (0 : ℝ) < M := (by positivity : 0 < R * U / 2).trans_le hM
  have hMne : M ≠ 0 := (Nat.cast_pos.mp hM0).ne'
  have hsub : Icc J ⌊R * V⌋₊ ⊆ Ioc M N := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    exact mem_Ioc.mpr ⟨by unfold M; omega, hhi.trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ k ∈ Ioc M N, ((k : ℝ) / R)⁻¹ ^ 3 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ ≤ (R ^ 3 / (M : ℝ)) * ∑ k ∈ Ioc M N, ((k : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk0 : (0 : ℝ) < k := hM0.trans (by exact_mod_cast (mem_Ioc.mp hk).1)
      have hmle : (M : ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hk).1.le
      rw [inv_div, div_pow, ← div_eq_mul_inv, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        _ ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hmle (sq_nonneg _)
        _ = _ := by ring
    _ ≤ (R ^ 3 / (M : ℝ)) * ((M : ℝ)⁻¹ - (N : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hMne (le_max_left _ _)) (by positivity)
    _ ≤ (R ^ 3 / (M : ℝ)) * (M : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = R ^ 3 / (M : ℝ) ^ 2 := by field_simp
    _ ≤ R ^ 3 / (R * U / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hM 2)
    _ = _ := by field_simp; norm_num

theorem auxiliary_ranges :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ auxiliaryLower L ∧ auxiliaryLower L ≤ auxiliaryUpper L ∧
        auxiliaryUpper L ≤ Real.exp (L / 60) := by
  have hs := (log_power_div_power_tendsto_zero 1
    (show 0 < 1 - auxiliaryAlpha by norm_num [auxiliaryAlpha])).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop
      (show 0 < auxiliaryAlpha by norm_num [auxiliaryAlpha]))).eventually_ge_atTop 2]
    with L hs hl hL hP
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := by linarith
  refine ⟨hP, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · change (Real.log L) ^ (1 : ℝ) / L ^ (1 - auxiliaryAlpha) ≤ 1 / 1000 at hs
    rw [Real.rpow_one] at hs
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mp hs
    apply (le_div_iff₀ (by positivity : 0 < 1000 * Real.log L)).mpr
    calc
      _ ≤ L ^ auxiliaryAlpha * L ^ (1 - auxiliaryAlpha) := by
        have hh' := mul_le_mul_of_nonneg_left hh
          (show 0 ≤ 1000 * L ^ auxiliaryAlpha by positivity)
        nlinarith only [hh']
      _ = _ := by rw [← Real.rpow_add hL0, add_sub_cancel, Real.rpow_one]
  · apply div_le_div_of_nonneg_left hL0.le (by norm_num)
    linarith

private theorem auxiliary_sieve_remainder (M : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      let r := ⌈Real.log L⌉₊
      let R := L / (1000 * Real.log L) / L ^ auxiliaryAlpha
      Real.exp (2 * (Real.log R + M)) / (2 : ℝ) ^ (2 * r + 1) +
        ((2 * r + 1 : ℕ) : ℝ) * 2 ^ (2 * r) * (auxiliaryUpper L) ^ (4 * r) / Real.exp L
        ≤ (Real.exp (2 * M) + 1) / L ^ (1 / 50 : ℝ) := by
  have hsmall := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 : ℝ) (1 / 2 : ℝ)
    (by norm_num)).eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℝ)]
    with L hsmall hll hL
  intro r R
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog0 : 0 < Real.log L := by linarith
  have hR0 : 0 < R := by unfold R; positivity
  have hR : R ≤ L ^ (1 / 10 : ℝ) := by
    unfold R
    have hh : L / (1000 * Real.log L) ≤ L := div_le_self hL0.le (by linarith)
    apply (div_le_div_of_nonneg_right hh (by positivity)).trans
    calc
      L / L ^ auxiliaryAlpha = L ^ (1 - auxiliaryAlpha) := by
        rw [Real.rpow_sub hL0, Real.rpow_one]
      _ ≤ _ := by apply Real.rpow_le_rpow_of_exponent_le hL1; norm_num [auxiliaryAlpha]
  have hr₁ : Real.log L ≤ (r : ℝ) := Nat.le_ceil _
  have hr₂ : (r : ℝ) ≤ 2 * Real.log L := by
    have hh := Nat.ceil_lt_add_one (Real.log_nonneg hL1)
    change (r : ℝ) < Real.log L + 1 at hh
    linarith
  have htwo₁ : 1 / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have htwo₂ : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpowlo : L ≤ (2 : ℝ) ^ (2 * r + 1) := by
    apply (Real.log_le_log_iff hL0 (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    have hh := mul_le_mul_of_nonneg_left htwo₁ (show 0 ≤ 2 * (r : ℝ) + 1 by positivity)
    linarith
  have hpowhi : (2 : ℝ) ^ (2 * r) ≤ L ^ 4 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have hh := mul_le_mul_of_nonneg_left htwo₂ (show 0 ≤ 2 * (r : ℝ) by positivity)
    linarith
  have hcoef : ((2 * r + 1 : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    have hh := Real.log_le_sub_one_of_pos hL0
    have hx := mul_le_mul_of_nonneg_right hL hL0.le
    nlinarith
  have hQpow : auxiliaryUpper L ^ (4 * r) ≤ Real.exp (L / 2) := by
    unfold auxiliaryUpper
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 1000 * Real.log L)).mpr
    have hh := mul_le_mul_of_nonneg_right hr₂ hL0.le
    nlinarith only [hh, mul_nonneg hlog0.le hL0.le]
  have htail :
      ((2 * r + 1 : ℕ) : ℝ) * 2 ^ (2 * r) * (auxiliaryUpper L) ^ (4 * r) / Real.exp L ≤
        1 / L ^ (1 / 50 : ℝ) := by
    have hv : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤ 1 / L := by
      apply (le_div_iff₀ hL0).mpr
      have hh : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) * L =
        L ^ (7 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L) := by rw [Real.rpow_ofNat]; ring
      exact hh.trans_le hsmall
    calc
      _ ≤ L ^ 2 * L ^ 4 * Real.exp (L / 2) / Real.exp L := by
        have hQ0 : 0 ≤ auxiliaryUpper L ^ (4 * r) := by unfold auxiliaryUpper; positivity
        gcongr
      _ = L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) := by
        rw [← pow_add, show (2 : ℕ) + 4 = 6 by norm_num, mul_div_assoc, ← Real.exp_sub,
          show L / 2 - L = -(1 / 2 : ℝ) * L by ring]
      _ ≤ 1 / L := hv
      _ ≤ _ := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 _)
        (Real.rpow_le_self_of_one_le hL1 (by norm_num))
  have hmain : Real.exp (2 * (Real.log R + M)) / (2 : ℝ) ^ (2 * r + 1) ≤
      Real.exp (2 * M) / L ^ (1 / 50 : ℝ) := by
    rw [mul_add, Real.exp_add, two_mul (Real.log R), Real.exp_add, Real.exp_log hR0, ← sq]
    calc
      _ ≤ (L ^ (1 / 10 : ℝ)) ^ 2 * Real.exp (2 * M) / L := by gcongr
      _ = Real.exp (2 * M) / L ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_mul_natCast hL0.le]
        have he : L ^ ((1 / 10 : ℝ) * ↑(2 : ℕ)) * L ^ (4 / 5 : ℝ) = L := by
          rw [← Real.rpow_add hL0]
          norm_num
        apply (div_eq_div_iff hL0.ne' (Real.rpow_pos_of_pos hL0 _).ne').mpr
        calc
          _ = Real.exp (2 * M) * (L ^ ((1 / 10 : ℝ) * ↑(2 : ℕ)) * L ^ (4 / 5 : ℝ)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  exact (add_le_add hmain htail).trans_eq (by ring)

theorem auxiliary_missing_density :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ A : ℕ,
      (((Ioc A (A + N)).filter (mrtPrimeAvoids
          (mrtPrimeBand (auxiliaryLower (Real.log N)) (auxiliaryUpper (Real.log N))))).card : ℝ) / N
        ≤ C / (Real.log N) ^ (1 / 50 : ℝ) := by
  obtain ⟨D, M, hD, _, hsieve⟩ := auxiliary_band_missing_bound
  let C := D + Real.exp (2 * M) + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (log_power_div_power_tendsto_zero 1
    (show 0 < 1 - auxiliaryAlpha - 1 / 50 by norm_num [auxiliaryAlpha])).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  filter_upwards [hlog.eventually auxiliary_ranges, hlog.eventually (auxiliary_sieve_remainder M),
    hlog.eventually hsmall, hlog.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hlog.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with N hscale herr hsmall hll hL hN
  intro A
  let L := Real.log (N : ℝ)
  let P := auxiliaryLower L
  let Q := auxiliaryUpper L
  let R := L / (1000 * Real.log L) / L ^ auxiliaryAlpha
  let r := ⌈Real.log L⌉₊
  let _ : NeZero N := ⟨hN.ne'⟩
  have hL0 : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog0 : 0 < Real.log L := by linarith
  have hPlog : Real.log P = L ^ auxiliaryAlpha := Real.log_exp _
  have hQlog : Real.log Q = L / (1000 * Real.log L) := Real.log_exp _
  have hR : Real.log Q = R * Real.log P := by
    rw [hPlog, hQlog]
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL0 _).ne').symm
  have hR₁ : 1 ≤ R := by
    have hpq := Real.log_le_log (Real.exp_pos (L ^ auxiliaryAlpha)) hscale.2.1
    change Real.log P ≤ Real.log Q at hpq
    rw [hR] at hpq
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hpq)
      (by rw [hPlog]; positivity)
  have hRbig : L ^ (1 / 50 : ℝ) ≤ R := by
    change Real.log L ^ (1 : ℝ) / L ^ (1 - auxiliaryAlpha - 1 / 50) ≤ 1 / 1000 at hsmall
    rw [Real.rpow_one] at hsmall
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mp hsmall
    unfold R
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
    apply (le_div_iff₀ (show 0 < 1000 * Real.log L by positivity)).mpr
    have he : L ^ (1 / 50 : ℝ) * L ^ auxiliaryAlpha * L ^ (1 - auxiliaryAlpha - 1 / 50) = L := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0,
        show (1 / 50 : ℝ) + auxiliaryAlpha + (1 - auxiliaryAlpha - 1 / 50) = 1 by ring,
        Real.rpow_one]
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 1000 * (L ^ (1 / 50 : ℝ) * L ^ auxiliaryAlpha) by positivity)
    calc
      _ ≤ L ^ (1 / 50 : ℝ) * L ^ auxiliaryAlpha * L ^ (1 - auxiliaryAlpha - 1 / 50) := by
        nlinarith only [hh']
      _ = _ := he
  have h := hsieve P Q R hscale.1 hscale.2.1 hR₁ hR (A + 1) N r
  have hcount : (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + 1 + j.val)) =
      (((Ioc A (A + N)).filter (mrtPrimeAvoids (mrtPrimeBand P Q))).card : ℝ) / N := by
    have hcard : ((univ : Finset (Fin N)).filter
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + 1 + j.val))).card =
        ((Ioc A (A + N)).filter (mrtPrimeAvoids (mrtPrimeBand P Q))).card := by
      apply card_bij (fun j _ => A + 1 + j.val)
      · intro j hj
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, (mem_filter.mp hj).2⟩
      · intro i _ j _ he
        exact Fin.ext (by omega)
      · intro n hn
        obtain ⟨hnI, havoid⟩ := mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnI
        let j : Fin N := ⟨n - (A + 1), by omega⟩
        have hej : A + 1 + j.val = n := by change A + 1 + (n - (A + 1)) = n; omega
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rwa [hej]⟩, hej⟩
    unfold FiniteLaw.probability FiniteLaw.average
    simp only [uniformFiniteLaw, Fintype.card_fin, mul_ite, mul_one, mul_zero, ← sum_filter,
      sum_const, nsmul_eq_mul, hcard, mul_one_div]
  rw [hcount] at h
  apply h.trans
  have he := herr
  change Real.exp (2 * (Real.log R + M)) / (2 : ℝ) ^ (2 * r + 1) +
    ((2 * r + 1 : ℕ) : ℝ) * 2 ^ (2 * r) * Q ^ (4 * r) / Real.exp L ≤ _ at he
  have heN : Real.exp L = (N : ℝ) := Real.exp_log hN0
  rw [heN] at he
  have hD' := div_le_div_of_nonneg_left hD.le (Real.rpow_pos_of_pos hL0 _) hRbig
  simpa only [C, add_div, add_assoc] using
    (add_le_add hD' he : D / R + _ ≤ D / L ^ (1 / 50 : ℝ) + _)

end

end MrtShortVariance
