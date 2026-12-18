import Mathlib
import Main
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.Gegenbauer1885SquarefreeDensitySixOverPiSquared

private theorem band_parseval (n : ℕ) (weights : ℕ → ℝ) :
    (∫ ξ in (n : ℝ)..(2 * (n : ℝ)), ‖∑ q ∈ Finset.Icc n (16 * n),
      (weights q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (q : ℂ))‖ ^ 2) =
      (n : ℝ) * ∑ q ∈ Finset.Icc n (16 * n), (weights q)^2 := by
  let band := Finset.Icc n (16 * n)
  let coeff (q : ℕ) := if q ∈ band then weights q else 0
  let energy (ξ : ℝ) := ‖∑ q ∈ band, (weights q : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (q : ℂ))‖ ^ 2
  have hsub : band ⊆ Finset.range (16 * n + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2)
  have hunit : (∫ ξ in (0 : ℝ)..1, energy ξ) = ∑ q ∈ band, (weights q) ^ 2 := by
    refine Eq.trans ?_ ((Conjectures.Goldbach.ContinuousParseval (16 * n) coeff).trans ?_)
    · apply intervalIntegral.integral_congr
      intro ξ _
      refine congrArg (fun value : ℂ => ‖value‖ ^ 2) ?_
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro q hq
        simp only [coeff, ite_eq_right (Finset.mem_sdiff.mp hq).2, Complex.ofReal_zero, zero_mul]
      · intro q hq
        simp only [coeff, ite_eq_left hq, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
        congr 2
        ring
    · symm
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro q hq
        simp only [coeff, ite_eq_right (Finset.mem_sdiff.mp hq).2, pow_two, zero_mul]
      · intro q hq
        simp only [coeff, ite_eq_left hq]
  have hperiod : Function.Periodic energy 1 := by
    intro ξ
    refine congrArg (fun value : ℂ => ‖value‖ ^ 2) (Finset.sum_congr rfl ?_)
    intro q _
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, add_mul, Complex.exp_add,
      mul_comm (2 * (Real.pi : ℂ) * Complex.I) (q : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hcont : Continuous energy := by
    unfold energy
    fun_prop
  have hrepeat := hperiod.intervalIntegral_add_zsmul_eq (n : ℤ) (n : ℝ)
    (fun a b => hcont.intervalIntegrable a b)
  rw [hperiod.intervalIntegral_add_eq (n : ℝ) 0, zero_add, hunit] at hrepeat
  simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, ← two_mul] using hrepeat

private theorem band_density : ∀ᶠ n : ℕ in Filter.atTop, n ≤ ((Finset.Icc n (16*n)).filter (fun q => Squarefree q)).card ∧ n ≤ ((Finset.Icc n (16*n)).filter (fun q => ¬ Squarefree q)).card := by
  obtain ⟨C, _, hC⟩ := Conjectures.Goldbach.Gegenbauer1885SquarefreeDensitySixOverPiSquared
  have hlo : (3 : ℝ) / 8 ≤ 6 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]
  have hhi : (6 : ℝ) / Real.pi ^ 2 ≤ 2 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2]
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * C ^ 2)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hlarge : 16 * C ^ 2 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hlarge
  have herr : C * Real.sqrt (16 * (n : ℝ)) < n := by
    apply lt_of_pow_lt_pow_left₀ 2 hpos.le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hlarge hpos]
  have hcount := hC (16 * n) (by have := Nat.cast_pos.mp hpos; omega)
  rw [@Finset.filter_congr_decidable ℕ (Finset.Icc 1 (16 * n)) Squarefree
    (fun _ => Classical.propDecidable _) Nat.instDecidablePredSquarefree] at hcount
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hcount
  obtain ⟨hleft, hright⟩ := abs_lt.mp (hcount.trans_lt herr)
  have hlower : 2 * n ≤ ((Finset.Icc 1 (16 * n)).filter Squarefree).card := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hleft, mul_le_mul_of_nonneg_right hlo hpos.le, hpos]
  have hupper : ((Finset.Icc 1 (16 * n)).filter Squarefree).card ≤ 12 * n := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hright, mul_le_mul_of_nonneg_right hhi hpos.le, hpos]
  have drop_prefix (p : ℕ → Prop) [DecidablePred p]
      (h : 2 * n ≤ ((Finset.Icc 1 (16 * n)).filter p).card) :
      n ≤ ((Finset.Icc n (16 * n)).filter p).card := by
    have hsub : (Finset.Icc 1 (16 * n)).filter p ⊆
        Finset.range n ∪ (Finset.Icc n (16 * n)).filter p := by
      intro q hq
      obtain ⟨hqI, hp⟩ := Finset.mem_filter.mp hq
      rcases lt_or_ge q n with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hge, (Finset.mem_Icc.mp hqI).2⟩, hp⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hcard
    omega
  refine ⟨drop_prefix Squarefree hlower, drop_prefix (fun q => ¬ Squarefree q) ?_⟩
  have htotal := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (16 * n)) Squarefree
  rw [Nat.card_Icc] at htotal
  omega

private theorem band_variance (n : ℕ) (hn : 2 ≤ n) (center : ℝ)
    (hsq : n ≤ ((Finset.Icc n (16*n)).filter (fun q => Squarefree q)).card)
    (hnsq : n ≤ ((Finset.Icc n (16*n)).filter (fun q => ¬ Squarefree q)).card) :
    let va : ℕ → ℝ := fun q => if q = 0 then 0 else
      (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
        (if Nat.Coprime q 1 then 1 else 0)
    (n : ℝ)/4 ≤ ∑ q ∈ Finset.Icc n (16*n), (va q - center)^2 := by
  intro va
  have retain (band : Finset ℕ) (hcard : n ≤ band.card)
      (hsub : band ⊆ Finset.Icc n (16*n))
      (hterm : ∀ q ∈ band, (1 : ℝ)/4 ≤ (va q - center)^2) :
      (n : ℝ)/4 ≤ ∑ q ∈ Finset.Icc n (16*n), (va q - center)^2 := by
    calc
      (n : ℝ)/4 ≤ (band.card : ℝ)/4 := by gcongr
      _ = ∑ _q ∈ band, (1 : ℝ)/4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ q ∈ band, (va q - center)^2 := Finset.sum_le_sum hterm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  by_cases hc : center ≤ 1/2
  · refine retain _ hsq (Finset.filter_subset _ _) ?_
    intro q hq
    obtain ⟨hmem, hfree⟩ := Finset.mem_filter.mp hq
    have hpos : 0 < q := lt_of_lt_of_le (by omega : 0 < n) (Finset.mem_Icc.mp hmem).1
    have htot : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hpos
    have hratio : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
      rw [le_div_iff₀ htot, one_mul]
      exact_mod_cast Nat.totient_le q
    have hweight : 1 ≤ va q := by
      simp only [va, ite_eq_right hpos.ne', ite_eq_left hfree,
        ite_eq_left (Nat.coprime_one_right q), one_mul, mul_one]
      exact one_le_pow₀ hratio
    nlinarith [sq_nonneg (va q - center - 1/2)]
  · refine retain _ hnsq (Finset.filter_subset _ _) ?_
    intro q hq
    have hnot := (Finset.mem_filter.mp hq).2
    simp only [va, ite_eq_right hnot, zero_mul, ite_self, zero_sub, neg_sq]
    nlinarith [sq_nonneg (center - 1/2)]

open Filter

theorem Conjectures.Cuts.Refute932fed72b1d85d719bf1a187 : ¬ (RiemannHypothesis →
  ∀ (δ ε' : ℝ), 0 < δ → 0 < ε' → ε' < 1 / 4 →
  ∃ (C : ℝ) (ca : ℕ → ℝ), 0 < C ∧
    ∀ (Q s : ℝ) (a : ℕ), 2 ≤ Q → 1 ≤ s → s ≤ Q → 1 ≤ a →
      let va : ℕ → ℝ := fun q =>
        if q = 0 then 0
        else (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
          (if Nat.Coprime q a then 1 else 0)
      let bp : ℝ → ℂ := fun ξ =>
        ∑ q ∈ Finset.Icc ⌈Q⌉₊ ⌊(1 + δ) * Q⌋₊,
          ((va q - ca a : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (q : ℂ))
      (1 / (δ * Q)) * (∫ ξ in s..(2 * s), ‖bp ξ‖ ^ 2)
        ≤ C * Real.rpow s (-1 / 2 - ε') * Q) := by
  intro estimate
  obtain ⟨constant, center, _, bound⟩ :=
    estimate riemannHypothesis 15 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have decay : Tendsto (fun n : ℕ => constant * (n : ℝ) ^ (-1 / 2 - 1 / 8 : ℝ))
      atTop (nhds 0) := by
    rw [show (-1 / 2 - 1 / 8 : ℝ) = -(5 / 8 : ℝ) by norm_num]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 8 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul constant
  obtain ⟨n, hn, ⟨hsq, hnsq⟩, hsmall⟩ := ((eventually_ge_atTop 2).and
    (band_density.and (decay.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 60 by norm_num))))).exists
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  let va : ℕ → ℝ := fun q =>
    if q = 0 then 0
    else (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
      (if Nat.Coprime q 1 then 1 else 0)
  let weights : ℕ → ℝ := fun q => va q - center 1
  have lower : (n : ℝ) / 4 ≤ ∑ q ∈ Finset.Icc n (16 * n), (weights q)^2 :=
    band_variance n hn (center 1) hsq hnsq
  have upper := bound n n 1 hn' (by linarith) le_rfl le_rfl
  have hend : ⌊(1 + 15) * (n : ℝ)⌋₊ = 16 * n := by
    rw [show (1 + 15) * (n : ℝ) = ((16 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  dsimp only at upper
  rw [Nat.ceil_natCast, hend] at upper
  have energy := band_parseval n weights
  rw [energy] at upper
  have scale : 1 / (15 * (n : ℝ)) * (n : ℝ) = 1 / 15 := by field_simp
  rw [← mul_assoc, scale] at upper
  have small := mul_lt_mul_of_pos_right hsmall hpos
  change (1 : ℝ) / 15 * (∑ q ∈ Finset.Icc n (16 * n), (weights q)^2) ≤
    constant * (n : ℝ) ^ (-1 / 2 - 1 / 8 : ℝ) * n at upper
  linarith
