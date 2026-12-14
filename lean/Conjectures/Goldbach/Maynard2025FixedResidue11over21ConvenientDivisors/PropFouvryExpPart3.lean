import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryExpPart2
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropFouvryExp
private lemma correctedKSq_dyadic_bound {R N Q H₂ a_abs U V W : ℝ}
    (hR : 1 ≤ R) (hN : 16 ≤ N) (hQ : (1 : ℝ) / 2 ≤ Q) (_hH₂ : 1 ≤ H₂) (ha : 1 ≤ a_abs)
    (hU2 : 2 ≤ U) (hV1 : 1 ≤ V) (hW1 : 1 ≤ W)
    (hU : U ≤ 4 * N ^ 2) (hV : V ≤ 4 * N ^ 2)
    (hW : W ≤ 128 * a_abs * H₂ * (N / Q) * V) :
    Erdos287.ClassicalDI.CorrectedBound.correctedKSq U V W R R ≤
      20000 * a_abs *
        (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * H₂ * N ^ 7 / Q +
          R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hN0 : 0 < N := by linarith only [hN]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hU0 : 0 < U := by linarith only [hU2]
  have hV0 : 0 < V := zero_lt_one.trans_le hV1
  have hW_N : W ≤ 512 * a_abs * H₂ * N ^ 3 / Q := by
    have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 128 * a_abs * H₂ * (N / Q) by positivity)
    exact hW.trans (h1.trans_eq (by ring))
  have hRU : R + R * U ≤ 2 * R * U := by nlinarith only [hR0, hU2]

  have ht1a : R * V * (U * V) * (2 * R * U) ≤ 512 * a_abs * (R ^ 2 * N ^ 8) := by
    have hU2_le : U ^ 2 ≤ 16 * N ^ 4 := by
      have := pow_le_pow_left₀ hU0.le hU 2; linarith only [this, show (4 * N ^ 2) ^ 2 = 16 * N ^ 4 by ring]
    have hV2_le : V ^ 2 ≤ 16 * N ^ 4 := by
      have := pow_le_pow_left₀ hV0.le hV 2; linarith only [this, show (4 * N ^ 2) ^ 2 = 16 * N ^ 4 by ring]
    have hprod := mul_le_mul hU2_le hV2_le (sq_nonneg V) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * R ^ 2 by positivity)
    have h2 : 512 * (R ^ 2 * N ^ 8) ≤ 512 * a_abs * (R ^ 2 * N ^ 8) := by
      have := mul_le_mul_of_nonneg_right ha (show 0 ≤ 512 * (R ^ 2 * N ^ 8) by positivity)
      linarith only [this]
    have hre : R * V * (U * V) * (2 * R * U) = 2 * R ^ 2 * (U ^ 2 * V ^ 2) := by ring
    linarith only [h1, h2, hre, show 2 * R ^ 2 * (16 * N ^ 4 * (16 * N ^ 4)) = 512 * (R ^ 2 * N ^ 8) by ring]
  have ht1b : R * V * W * (2 * R * U) ≤ 16384 * a_abs * (R ^ 2 * H₂ * N ^ 7 / Q) := by
    have hUV : U * V ≤ 16 * N ^ 4 := by
      have := mul_le_mul hU hV hV0.le (by positivity)
      linarith only [this, show 4 * N ^ 2 * (4 * N ^ 2) = 16 * N ^ 4 by ring]
    have hUVW := mul_le_mul hUV hW_N (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hUVW (show 0 ≤ 2 * R ^ 2 by positivity)
    refine (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
  have ht1 : R * V * (U * V + W) * (R + R * U) ≤
      512 * a_abs * (R ^ 2 * N ^ 8) + 16384 * a_abs * (R ^ 2 * H₂ * N ^ 7 / Q) := by
    have h0 := mul_le_mul_of_nonneg_left hRU (show 0 ≤ R * V * (U * V + W) by positivity)
    linarith only [h0, ht1a, ht1b,
      show R * V * (U * V + W) * (2 * R * U) = R * V * (U * V) * (2 * R * U) + R * V * W * (2 * R * U) by ring]

  have ht2a : R ^ 2 * R * V * Real.sqrt (U * V * U) ≤ 32 * a_abs * (R ^ 3 * N ^ 5) := by
    have hrt : Real.sqrt (U * V * U) ≤ 8 * N ^ 3 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hU2_le : U ^ 2 ≤ 16 * N ^ 4 := by
        have := pow_le_pow_left₀ hU0.le hU 2; linarith only [this, show (4 * N ^ 2) ^ 2 = 16 * N ^ 4 by ring]
      have h1 := mul_le_mul hU2_le hV hV0.le (by positivity)
      linarith only [h1, show U * V * U = U ^ 2 * V by ring, show (8 * N ^ 3) ^ 2 = 16 * N ^ 4 * (4 * N ^ 2) by ring]
    have h1 := mul_le_mul hV hrt (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R ^ 2 * R by positivity)
    have h3 : 32 * (R ^ 3 * N ^ 5) ≤ 32 * a_abs * (R ^ 3 * N ^ 5) := by
      have := mul_le_mul_of_nonneg_right ha (show 0 ≤ 32 * (R ^ 3 * N ^ 5) by positivity)
      linarith only [this]
    have hre : R ^ 2 * R * (4 * N ^ 2 * (8 * N ^ 3)) = 32 * (R ^ 3 * N ^ 5) := by ring
    linarith only [h2, h3, hre, show R ^ 2 * R * V * Real.sqrt (U * V * U) = R ^ 2 * R * (V * Real.sqrt (U * V * U)) by ring]
  have ht2b : R ^ 2 * R * V * Real.sqrt (W * U) ≤ 184 * a_abs * (R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q)) := by
    have hWU : W * U ≤ (46 * a_abs * N) ^ 2 * (H₂ * N ^ 3 / Q) := by
      have h1 := mul_le_mul hW_N hU hU0.le (by positivity)
      have ha2 : a_abs ≤ a_abs ^ 2 := by nlinarith only [ha]
      have h2 : 2048 * a_abs * (H₂ * N ^ 5 / Q) ≤ 2116 * a_abs ^ 2 * (H₂ * N ^ 5 / Q) := by
        have hcoeff : 2048 * a_abs ≤ 2116 * a_abs ^ 2 := by nlinarith only [ha, ha2]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      refine h1.trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))
    have hrt : Real.sqrt (W * U) ≤ (46 * a_abs * N) * Real.sqrt (H₂ * N ^ 3 / Q) := by
      refine (Real.sqrt_le_sqrt hWU).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h1 := mul_le_mul hV hrt (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R ^ 2 * R by positivity)
    exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
  have ht2 : R ^ 2 * R * V * Real.sqrt ((U * V + W) * U) ≤
      32 * a_abs * (R ^ 3 * N ^ 5) + 184 * a_abs * (R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q)) := by
    have hsplit : Real.sqrt ((U * V + W) * U) ≤ Real.sqrt (U * V * U) + Real.sqrt (W * U) := by
      rw [add_mul]; exact h5PropFouvryExp_sqrt_add_le_f (by positivity) (by positivity)
    have h0 := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ R ^ 2 * R * V by positivity)
    linarith only [h0, ht2a, ht2b]

  have ht3 : R ^ 2 * W * U ≤ 2048 * a_abs * (R ^ 2 * H₂ * N ^ 7 / Q) := by
    have hWU := mul_le_mul hW_N hU hU0.le (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hWU (sq_nonneg R)
    have hN2 : 1 ≤ N ^ 2 := by nlinarith only [hN]
    have h2 := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 2048 * a_abs * (R ^ 2 * H₂ * N ^ 5 / Q) by positivity)
    have h1' : R ^ 2 * W * U ≤ 2048 * a_abs * (R ^ 2 * H₂ * N ^ 5 / Q) * 1 :=
      (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    exact h1'.trans (h2.trans_eq (by ring))
  unfold Erdos287.ClassicalDI.CorrectedBound.correctedKSq
  have hnn1 : 0 ≤ a_abs * (R ^ 2 * N ^ 8) := by positivity
  have hnn2 : 0 ≤ a_abs * (R ^ 3 * N ^ 5) := by positivity
  have hnn3 : 0 ≤ a_abs * (R ^ 2 * H₂ * N ^ 7 / Q) := by positivity
  have hnn4 : 0 ≤ a_abs * (R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q)) := by positivity
  linarith only [ht1, ht2, ht3, hnn1, hnn2, hnn3, hnn4]

private lemma sourceWindowY_dyadic_lb {x R N Q H₂ a_abs U V W : ℝ}
    (hx : max 16 ((100 * 704 * Real.exp 6) ^ (4 : ℕ)) ≤ x)
    (hR : 1 ≤ R) (hN : 16 ≤ N) (hQ : (1 : ℝ) / 2 ≤ Q) (_hH₂ : 1 ≤ H₂) (_ha : 1 ≤ a_abs)
    (hU_lo : N ^ 2 / 2 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hW_hi : W ≤ 128 * a_abs * H₂ * (N / Q) * V)
    (hY_cond : H₂ * a_abs * x ^ Erdos287.ClassicalDI.spectralLoss ≤ Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2))
    (j : ℕ)
    (hj : j ∈ Finset.range (Erdos287.PairPrimeMoment.secondHRoundIndex
      (Erdos287.ClassicalDI.CorrectedBound.completionHeight Erdos287.ClassicalDI.spectralLoss x V R R) + 1)) :
    100 * Real.exp 6 ≤
      Erdos287.ClassicalDI.CorrectedBound.sourceWindowY U V R
        (Erdos287.PairPrimeMoment.secondHWindowScale j) W := by
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hN0 : 0 < N := by linarith only [hN]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  set P := Erdos287.PairPrimeMoment.secondHWindowScale j
  have hP1 : 1 ≤ P := Erdos287.PairPrimeMoment.secondHWindowScale_one_le j
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hP_bd : P ≤ 15 * x ^ Erdos287.ClassicalDI.spectralLoss * V :=
    TwinSwitch.ETwo.window_bound hx1 hR hV j hj
  have hPW : P * W ≤ 1920 * V ^ 2 * R ^ 2 * N ^ 2 / x ^ ((1 : ℝ) / 2) := by
    have h1 := mul_le_mul hP_bd hW_hi hW0.le (by positivity)
    have h2 : (15 * x ^ Erdos287.ClassicalDI.spectralLoss * V) * (128 * a_abs * H₂ * (N / Q) * V) =
        (1920 * V ^ 2 * (N / Q)) * (H₂ * a_abs * x ^ Erdos287.ClassicalDI.spectralLoss) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hY_cond (show 0 ≤ 1920 * V ^ 2 * (N / Q) by positivity)
    refine (h1.trans h3).trans_eq ?_
    field_simp [hQ0.ne']
  have hrtPW : Real.sqrt (P * W) ≤ 44 * V * R * N / x ^ ((1 : ℝ) / 4) := by
    have hsq : 1920 * V ^ 2 * R ^ 2 * N ^ 2 / x ^ ((1 : ℝ) / 2) ≤ (44 * V * R * N / x ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hx0.le]
      have hexp : ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 / 2 := by push_cast; norm_num
      rw [hexp]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
      have : (44 * V * R * N) ^ 2 = 1936 * V ^ 2 * R ^ 2 * N ^ 2 := by ring
      rw [this]; nlinarith only [show 0 ≤ V ^ 2 * R ^ 2 * N ^ 2 by positivity]
    exact (Real.sqrt_le_sqrt (hPW.trans hsq)).trans_eq (Real.sqrt_sq (by positivity))
  have hrtU : N / 2 ≤ Real.sqrt U := by
    rw [Real.le_sqrt (by positivity) (by linarith only [hU_lo, sq_nonneg N])]
    have : (N / 2) ^ 2 = N ^ 2 / 4 := by ring
    linarith only [this, hU_lo, sq_nonneg N]
  have hden_le : 2 * Real.pi * Real.sqrt (P * W) ≤ 352 * V * R * N / x ^ ((1 : ℝ) / 4) := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    have h1 := mul_le_mul hpi hrtPW (Real.sqrt_nonneg _) (by norm_num)
    exact h1.trans_eq (by ring)
  have hnum_ge : V * R * (N / 2) ≤ V * R * Real.sqrt U :=
    mul_le_mul_of_nonneg_left hrtU (by positivity)
  have hx_q : 100 * 704 * Real.exp 6 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : (100 * 704 * Real.exp 6) ^ (4 : ℕ) ≤ x := (le_max_right _ _).trans hx
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (100 * 704 * Real.exp 6) 4, ← Real.rpow_mul (by positivity)] at h2
    have hexp : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by push_cast; norm_num
    rw [hexp, Real.rpow_one] at h2; exact h2
  unfold Erdos287.ClassicalDI.CorrectedBound.sourceWindowY
  rw [le_div_iff₀ (by positivity)]
  have hstep1 := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 100 * Real.exp 6 by positivity)
  have hstep2 : 100 * Real.exp 6 * (352 * V * R * N / x ^ ((1 : ℝ) / 4)) ≤ V * R * (N / 2) := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
    have hmul := mul_le_mul_of_nonneg_left hx_q (show 0 ≤ V * R * (N / 2) by positivity)
    linarith only [hmul, show 100 * Real.exp 6 * (352 * V * R * N) = V * R * (N / 2) * (100 * 704 * Real.exp 6) by ring]
  exact (hstep1.trans hstep2).trans hnum_ge

private lemma fouvry_part_energy_expand {a σ : ℤ} {Q R N Δ : ℝ} {H₂ : ℕ}
    {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)} {c_coeff : ℕ × ℕ → ℕ → ℂ}
    (hQ : (1 : ℝ) / 2 ≤ Q) (_hR : 1 ≤ R) (hN : 16 ≤ N) (_hΔ : 1 ≤ Δ) (hH₂ : 1 ≤ H₂)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ))
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2)
    (hP_cross : ∀ p ∈ Pset, ∀ p' ∈ Pset, Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2)
    (hσ : σ = 1 ∨ σ = -1) :
    let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
      Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q ∧ (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|)
    let Z_part : ℕ → ℕ → ℕ → ℂ := fun q r₁ r₂ =>
      ∑ p ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂,
        if Nat.Coprime p.1 r₁ ∧ Nat.Coprime p.2 r₂ then
          c_coeff p h * SwitchSqrt.eC (
            (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (h5PropFouvryExp_kQuot q p : ℝ)) *
              ((((p.2 * r₁ : ℕ) : ZMod (p.1 * r₂))⁻¹).val : ℝ)) / ((p.1 * r₂ : ℕ) : ℝ))
        else 0
    let Ubox : Finset ℕ := Finset.Icc 1 ⌊4 * N ^ 2⌋₊
    let Wmax : ℕ := ⌊128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2)⌋₊
    let Wbox : Finset ℤ := (Finset.Icc (-(Wmax : ℤ)) (Wmax : ℤ)).erase 0
    let B : ℕ → ℕ → ℤ → ℂ := fun u v w =>
      ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
        if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
          ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
            if h5PropFouvryExp_lFreq a σ q p p' h h' = w then c_coeff p h * starRingEnd ℂ (c_coeff p' h') else 0
        else 0
    (∑ q ∈ Qset, ∑ r₂ ∈ Finset.Icc 1 ⌈5 * R⌉₊, ∑ r₁ ∈ Finset.Icc 1 ⌈5 * R⌉₊,
      if Nat.Coprime r₁ r₂ then
        TwinSwitch.ETwo.spectralWeight R r₂ * TwinSwitch.ETwo.spectralWeight R r₁ * ‖Z_part q r₁ r₂‖ ^ 2
      else 0) =
    (∑ u ∈ Ubox, ∑ v ∈ Ubox, B u v 0 * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v 0).re +
    (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
      B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w).re := by
  intro P_q Z_part Ubox Wmax Wbox B
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  set Rbox := Finset.Icc 1 ⌈5 * R⌉₊

  have huv_mem : ∀ q ∈ Qset, ∀ p ∈ P_q q, ∀ p' ∈ P_q q, ∀ h ∈ Finset.Icc 1 H₂, ∀ h' ∈ Finset.Icc 1 H₂,
      p.2 * p'.2 ∈ Ubox ∧ Nat.lcm p.1 p'.1 ∈ Ubox ∧
      (h5PropFouvryExp_lFreq a σ q p p' h h').natAbs ≤ Wmax := by
    intro q hq p hp p' hp' h hh h' hh'
    obtain ⟨hq1, hq_lo⟩ := hQset q hq
    obtain ⟨hp_P, _, _, hqdvd, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp'_P, _, _, hqdvd', _⟩ := Finset.mem_filter.mp hp'
    obtain ⟨h1, h2, _⟩ := hP_sub p hp_P
    obtain ⟨h1', h2', _⟩ := hP_sub p' hp'_P
    have hle2N : ∀ n ∈ dyadicIoc N, (n : ℝ) ≤ 2 * N := fun n hn =>
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
    have hgtN : ∀ n ∈ dyadicIoc N, N < (n : ℝ) := fun n hn => by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
      linarith [Nat.lt_floor_add_one N]
    have hp1_pos : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp h1).1; omega
    have hp2_pos : 1 ≤ p.2 := by have := (Finset.mem_Ioc.mp h2).1; omega
    have hp1'_pos : 1 ≤ p'.1 := by have := (Finset.mem_Ioc.mp h1').1; omega
    have hp2'_pos : 1 ≤ p'.2 := by have := (Finset.mem_Ioc.mp h2').1; omega
    have hu_le : ((p.2 * p'.2 : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
      push_cast
      have := mul_le_mul (hle2N _ h2) (hle2N _ h2') (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 2 * N * (2 * N) = 4 * N ^ 2 by ring]
    have hv_le : ((Nat.lcm p.1 p'.1 : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
      have h1_le : Nat.lcm p.1 p'.1 ≤ p.1 * p'.1 := Nat.le_of_dvd (Nat.mul_pos hp1_pos hp1'_pos) (Nat.lcm_dvd_mul _ _)
      have h2_le := mul_le_mul (hle2N _ h1) (hle2N _ h1') (Nat.cast_nonneg _) (by positivity)
      exact (Nat.cast_le.mpr h1_le).trans (by push_cast; linarith only [h2_le, show 2 * N * (2 * N) = 4 * N ^ 2 by ring])
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp2_pos hp2'_pos, Nat.le_floor hu_le⟩,
      Finset.mem_Icc.mpr ⟨Nat.lcm_pos hp1_pos hp1'_pos, Nat.le_floor hv_le⟩, ?_⟩

    have hk_le : ∀ r : ℕ × ℕ, r ∈ P_q q → ((h5PropFouvryExp_kQuot q r).natAbs : ℝ) ≤ 4 * N / Q := by
      intro r hr
      obtain ⟨hr_P, _, _, hrdvd, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hr2, _⟩ := hP_sub r hr_P
      have hrdvd2 : (q : ℤ) ∣ ((r.2 : ℤ) - (r.1 : ℤ)) := by obtain ⟨s, hs⟩ := hrdvd; exact ⟨-s, by linarith⟩
      have heq := (Int.mul_ediv_cancel' hrdvd2).symm
      have habs : (q : ℝ) * ((h5PropFouvryExp_kQuot q r).natAbs : ℝ) ≤ 2 * N := by
        have h1r : ((q * (h5PropFouvryExp_kQuot q r).natAbs : ℕ) : ℝ) = (((r.2 : ℤ) - (r.1 : ℤ)).natAbs : ℝ) := by
          have := congrArg Int.natAbs heq; rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          dsimp only [h5PropFouvryExp_kQuot]; exact_mod_cast this.symm
        rw [Nat.cast_mul] at h1r
        rw [h1r, h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
        constructor <;> linarith only [hle2N _ hr1, hle2N _ hr2, hN_pos]
      rw [le_div_iff₀ hQ_pos]
      have := mul_le_mul_of_nonneg_right hq_lo.le (Nat.cast_nonneg (h5PropFouvryExp_kQuot q r).natAbs)
      linarith only [this, habs]
    have hu1'_n2' : (((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p'.2 : ℝ)) ≤ 2 * (Nat.lcm p.1 p'.1 : ℝ) := by
      have hv_eq : p.1 * (p'.1 / Nat.gcd p.1 p'.1) = Nat.lcm p.1 p'.1 := by
        have hg_pos : 1 ≤ Nat.gcd p.1 p'.1 := Nat.gcd_pos_of_pos_left p'.1 hp1_pos
        have h1 := Nat.gcd_mul_lcm p.1 p'.1
        have h2 : Nat.gcd p.1 p'.1 * (p.1 * (p'.1 / Nat.gcd p.1 p'.1)) = p.1 * p'.1 := by
          calc _ = p.1 * (Nat.gcd p.1 p'.1 * (p'.1 / Nat.gcd p.1 p'.1)) := by ring
            _ = p.1 * p'.1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        exact Nat.eq_of_mul_eq_mul_left hg_pos (h2.trans h1.symm)
      have h1r : (p.1 : ℝ) * ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) = (Nat.lcm p.1 p'.1 : ℝ) := by exact_mod_cast hv_eq
      have hle1 : ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) ≤ (Nat.lcm p.1 p'.1 : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]
        have := mul_le_mul_of_nonneg_right (hgtN _ h1).le (Nat.cast_nonneg (p'.1 / Nat.gcd p.1 p'.1))
        linarith only [this, h1r]
      have hmul := mul_le_mul hle1 (hle2N _ h2') (Nat.cast_nonneg _) (by positivity)
      refine hmul.trans_eq ?_; field_simp [hN_pos.ne']
    have hu1_n2 : (((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p.2 : ℝ)) ≤ 2 * (Nat.lcm p.1 p'.1 : ℝ) := by
      have hv_eq : p'.1 * (p.1 / Nat.gcd p.1 p'.1) = Nat.lcm p.1 p'.1 := by
        have hg_pos : 1 ≤ Nat.gcd p.1 p'.1 := Nat.gcd_pos_of_pos_left p'.1 hp1_pos
        have h1 := Nat.gcd_mul_lcm p.1 p'.1
        have h2 : Nat.gcd p.1 p'.1 * (p'.1 * (p.1 / Nat.gcd p.1 p'.1)) = p.1 * p'.1 := by
          calc _ = p'.1 * (Nat.gcd p.1 p'.1 * (p.1 / Nat.gcd p.1 p'.1)) := by ring
            _ = p'.1 * p.1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
            _ = p.1 * p'.1 := mul_comm _ _
        exact Nat.eq_of_mul_eq_mul_left hg_pos (h2.trans h1.symm)
      have h1r : (p'.1 : ℝ) * ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) = (Nat.lcm p.1 p'.1 : ℝ) := by exact_mod_cast hv_eq
      have hle1 : ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) ≤ (Nat.lcm p.1 p'.1 : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]
        have := mul_le_mul_of_nonneg_right (hgtN _ h1').le (Nat.cast_nonneg (p.1 / Nat.gcd p.1 p'.1))
        linarith only [this, h1r]
      have hmul := mul_le_mul hle1 (hle2N _ h2) (Nat.cast_nonneg _) (by positivity)
      refine hmul.trans_eq ?_; field_simp [hN_pos.ne']
    apply Nat.le_floor
    have hσ1 : σ.natAbs = 1 := by rcases hσ with rfl | rfl <;> rfl
    have hlf_abs : ((h5PropFouvryExp_lFreq a σ q p p' h h').natAbs : ℝ) ≤
        (a.natAbs : ℝ) * (((h : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) * (((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p'.2 : ℝ))) +
          ((h' : ℝ) * ((h5PropFouvryExp_kQuot q p').natAbs : ℝ) * (((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p.2 : ℝ)))) := by
      dsimp only [h5PropFouvryExp_lFreq, h5PropFouvryExp_aCoeff, h5PropFouvryExp_bCoeff]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, hσ1, mul_one, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      have htri := abs_sub
        (((h : ℤ) * (h5PropFouvryExp_kQuot q p * ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p'.2 : ℤ)) : ℤ) : ℝ)
        (((h' : ℤ) * (h5PropFouvryExp_kQuot q p' * ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p.2 : ℤ)) : ℤ) : ℝ)
      refine htri.trans_eq ?_
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
      ring
    have hh_le : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
    have hh'_le : (h' : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh').2
    have ht1 : (h : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) * (((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p'.2 : ℝ)) ≤
        (H₂ : ℝ) * (4 * N / Q) * (2 * (4 * N ^ 2)) :=
      mul_le_mul (mul_le_mul hh_le (hk_le p hp) (Nat.cast_nonneg _) (by positivity))
        (hu1'_n2'.trans (by linarith only [hv_le])) (by positivity) (by positivity)
    have ht2 : (h' : ℝ) * ((h5PropFouvryExp_kQuot q p').natAbs : ℝ) * (((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p.2 : ℝ)) ≤
        (H₂ : ℝ) * (4 * N / Q) * (2 * (4 * N ^ 2)) :=
      mul_le_mul (mul_le_mul hh'_le (hk_le p' hp') (Nat.cast_nonneg _) (by positivity))
        (hu1_n2.trans (by linarith only [hv_le])) (by positivity) (by positivity)
    refine hlf_abs.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (Nat.cast_nonneg _)).trans ?_)
    have hnn : 0 ≤ (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) := by positivity
    linarith only [hnn, show (a.natAbs : ℝ) * ((H₂ : ℝ) * (4 * N / Q) * (2 * (4 * N ^ 2)) +
      (H₂ : ℝ) * (4 * N / Q) * (2 * (4 * N ^ 2))) = 16 * ((a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2)) by ring]

  have hLHS_C : ((∑ q ∈ Qset, ∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox,
        if Nat.Coprime r₁ r₂ then
          TwinSwitch.ETwo.spectralWeight R r₂ * TwinSwitch.ETwo.spectralWeight R r₁ * ‖Z_part q r₁ r₂‖ ^ 2
        else 0 : ℝ) : ℂ) =
      ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
        (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
          TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R
            (p.2 * p'.2) (Nat.lcm p.1 p'.1) (h5PropFouvryExp_lFreq a σ q p p' h h') := by
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hper_r : ∀ r₂ ∈ Rbox, ∀ r₁ ∈ Rbox,
        (if Nat.Coprime r₁ r₂ then
          (TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
            ((‖Z_part q r₁ r₂‖ : ℂ) ^ 2)
        else 0) =
        ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if Nat.Coprime (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) then
            (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
              ((TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
                TwinSwitch.ETwo.phaseInv (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) (h5PropFouvryExp_lFreq a σ q p p' h h'))
          else 0 := by
      intro r₂ hr₂ r₁ hr₁
      have hr₁_pos : 1 ≤ r₁ := (Finset.mem_Icc.mp hr₁).1
      have hr₂_pos : 1 ≤ r₂ := (Finset.mem_Icc.mp hr₂).1
      have hsq : ((‖Z_part q r₁ r₂‖ : ℂ) ^ 2) = Z_part q r₁ r₂ * starRingEnd ℂ (Z_part q r₁ r₂) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hsq]
      dsimp only [Z_part]
      rw [map_sum, Finset.sum_mul]
      simp_rw [map_sum, Finset.mul_sum]
      split_ifs with hr12
      · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => ?_
        obtain ⟨hp_P, _, _, _, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp'_P, _, _, _, _⟩ := Finset.mem_filter.mp hp'
        obtain ⟨h1, h2, h12⟩ := hP_sub p hp_P
        obtain ⟨h1', h2', h1'2'⟩ := hP_sub p' hp'_P
        obtain ⟨h12', h1'2⟩ := hP_cross p hp_P p' hp'_P
        have hcop_iff := h5PropFouvryExp_fouvry_coprime_iff (r₁ := r₁) (r₂ := r₂) h12 h1'2' h12' h1'2
        by_cases hc1 : Nat.Coprime p.1 r₁ ∧ Nat.Coprime p.2 r₂
        · by_cases hc2 : Nat.Coprime p'.1 r₁ ∧ Nat.Coprime p'.2 r₂
          · have hcop_big : Nat.Coprime (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) :=
              hcop_iff.mp ⟨hr12, hc1.1, hc1.2, hc2.1, hc2.2⟩
            rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hcop_big, map_mul]
            have hpm := h5PropFouvryExp_fouvry_phase_merge hr₁_pos hr₂_pos
              (by have := (Finset.mem_Ioc.mp h1).1; omega) (by have := (Finset.mem_Ioc.mp h2).1; omega)
              (by have := (Finset.mem_Ioc.mp h1').1; omega) (by have := (Finset.mem_Ioc.mp h2').1; omega)
              hcop_big a σ (h5PropFouvryExp_kQuot q p) (h5PropFouvryExp_kQuot q p') h h'
            dsimp only [h5PropFouvryExp_lFreq, h5PropFouvryExp_aCoeff, h5PropFouvryExp_bCoeff]
            calc (TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
                  (c_coeff p h * SwitchSqrt.eC _ * (starRingEnd ℂ (c_coeff p' h') * starRingEnd ℂ (SwitchSqrt.eC _)))
                = (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
                  ((TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
                    (SwitchSqrt.eC _ * starRingEnd ℂ (SwitchSqrt.eC _))) := by ring
              _ = _ := by rw [hpm]; congr 3; ring
          · have hnot : ¬ Nat.Coprime (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) :=
              fun hc => hc2 ⟨(hcop_iff.mpr hc).2.2.2.1, (hcop_iff.mpr hc).2.2.2.2⟩
            simp only [ite_eq_right hc2, ite_eq_right hnot, map_zero, mul_zero]
        · have hnot : ¬ Nat.Coprime (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) :=
            fun hc => hc1 ⟨(hcop_iff.mpr hc).2.1, (hcop_iff.mpr hc).2.2.1⟩
          simp only [ite_eq_right hc1, ite_eq_right hnot, zero_mul, mul_zero]
      · symm
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' =>
          Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
        obtain ⟨hp_P, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp'_P, _⟩ := Finset.mem_filter.mp hp'
        have hcop_iff := h5PropFouvryExp_fouvry_coprime_iff (r₁ := r₁) (r₂ := r₂) (hP_sub p hp_P).2.2 (hP_sub p' hp'_P).2.2
          (hP_cross p hp_P p' hp'_P).1 (hP_cross p hp_P p' hp'_P).2
        split_ifs with hc
        · exact absurd (hcop_iff.mpr hc).1 hr12
        · rfl
    have hrewrite : (∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox,
          if Nat.Coprime r₁ r₂ then
            (TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
              ((‖Z_part q r₁ r₂‖ : ℂ) ^ 2)
          else 0) =
        ∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if Nat.Coprime (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) then
            (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
              ((TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
                TwinSwitch.ETwo.phaseInv (r₁ * (p.2 * p'.2)) (r₂ * Nat.lcm p.1 p'.1) (h5PropFouvryExp_lFreq a σ q p p' h h'))
          else 0 := by
      refine Finset.sum_congr rfl fun r₂ hr₂ => Finset.sum_congr rfl fun r₁ hr₁ => hper_r r₂ hr₂ r₁ hr₁
    simp_rw [apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero]
    rw [hrewrite]

    have hsw : ∀ (f : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ → ℂ),
        (∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, f r₂ r₁ p p' h h') =
        ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, ∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox, f r₂ r₁ p p' h h' := by
      intro f
      have h1 : ∀ r₂, (∑ r₁ ∈ Rbox, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, f r₂ r₁ p p' h h') =
          ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, ∑ r₁ ∈ Rbox, f r₂ r₁ p p' h h' := fun r₂ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    unfold TwinSwitch.ETwo.DIKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    split_ifs <;> simp

  have hgroup_C : (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
        (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
          TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R
            (p.2 * p'.2) (Nat.lcm p.1 p'.1) (h5PropFouvryExp_lFreq a σ q p p' h h')) =
      (∑ u ∈ Ubox, ∑ v ∈ Ubox, B u v 0 * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v 0) +
      (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w) := by
    set Wall := insert (0 : ℤ) Wbox
    have h0_not : (0 : ℤ) ∉ Wbox := Finset.notMem_erase 0 _
    have hWall_eq : (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wall,
          B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w) =
        (∑ u ∈ Ubox, ∑ v ∈ Ubox, B u v 0 * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v 0) +
        (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w) := by
      simp_rw [Wall, Finset.sum_insert h0_not, Finset.sum_add_distrib]
    rw [← hWall_eq]
    have hpt : ∀ q ∈ Qset, ∀ p ∈ P_q q, ∀ p' ∈ P_q q, ∀ h ∈ Finset.Icc 1 H₂, ∀ h' ∈ Finset.Icc 1 H₂,
        (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
          TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R
            (p.2 * p'.2) (Nat.lcm p.1 p'.1) (h5PropFouvryExp_lFreq a σ q p p' h h') =
        ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wall,
          if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v ∧ h5PropFouvryExp_lFreq a σ q p p' h h' = w then
            (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w
          else 0 := by
      intro q hq p hp p' hp' h hh h' hh'
      obtain ⟨hu_m, hv_m, hw_le⟩ := huv_mem q hq p hp p' hp' h hh h' hh'
      have hw_m : h5PropFouvryExp_lFreq a σ q p p' h h' ∈ Wall := by
        dsimp only [Wall, Wbox]
        by_cases h0 : h5PropFouvryExp_lFreq a σ q p p' h h' = 0
        · rw [h0]; exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨h0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      rw [Finset.sum_eq_single (p.2 * p'.2)
          (fun u _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
          (fun h => absurd hu_m h),
        Finset.sum_eq_single (Nat.lcm p.1 p'.1)
          (fun v _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
          (fun h => absurd hv_m h),
        Finset.sum_eq_single (h5PropFouvryExp_lFreq a σ q p p' h h')
          (fun w _ hne => by simp [Ne.symm hne])
          (fun h => absurd hw_m h)]
      simp
    rw [Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' =>
      Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => hpt q hq p hp p' hp' h hh h' hh']

    symm
    trans (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wall,
        ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v ∧ h5PropFouvryExp_lFreq a σ q p p' h h' = w then
            (c_coeff p h * starRingEnd ℂ (c_coeff p' h')) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w
          else 0)
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp only [B]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      by_cases huv : p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v
      · simp only [huv, true_and, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        split_ifs <;> simp
      · simp only [huv, ↓reduceIte, zero_mul]
        symm
        exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => by
          split_ifs with h
          · exact absurd ⟨h.1, h.2.1⟩ huv
          · rfl
    ·
      have hswap3 : ∀ {α : Type} (S : Finset α) (F : α → ℕ → ℕ → ℤ → ℂ),
          (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wall, ∑ x ∈ S, F x u v w) =
          ∑ x ∈ S, ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wall, F x u v w := by
        intro α S F
        have h1 : ∀ u v, (∑ w ∈ Wall, ∑ x ∈ S, F x u v w) = ∑ x ∈ S, ∑ w ∈ Wall, F x u v w :=
          fun _ _ => Finset.sum_comm
        simp_rw [h1]
        have h2 : ∀ u, (∑ v ∈ Ubox, ∑ x ∈ S, ∑ w ∈ Wall, F x u v w) =
            ∑ x ∈ S, ∑ v ∈ Ubox, ∑ w ∈ Wall, F x u v w := fun _ => Finset.sum_comm
        simp_rw [h2]
        exact Finset.sum_comm
      rw [hswap3 Qset]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hswap3 (P_q q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hswap3 (P_q q)]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [hswap3 (Finset.Icc 1 H₂)]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact hswap3 (Finset.Icc 1 H₂) _
  have hre := congrArg Complex.re (hLHS_C.trans hgroup_C)
  simpa only [Complex.ofReal_re, Complex.add_re] using hre

private lemma fouvry_offdiag_dyadic_bound {η_DI C_DI x R N Q H₂ a_abs : ℝ}
    (_hη_DI : 0 < η_DI) (hC_DI : 0 < C_DI)
    (hx : max 16 ((100 * 704 * Real.exp 6) ^ (4 : ℕ)) ≤ x)
    (hR : 1 ≤ R) (hN : 16 ≤ N) (hQ : (1 : ℝ) / 2 ≤ Q) (hQ2N : Q < 2 * N) (hH₂ : 1 ≤ H₂) (ha : 1 ≤ a_abs)
    (hRX : R ≤ x) (hNX : N ≤ x)
    (hW_cap : 128 * a_abs * H₂ * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ))
    (hY_cond : H₂ * a_abs * x ^ Erdos287.ClassicalDI.spectralLoss ≤ Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2))
    (hDI : ∀ (U V W : ℝ) (negative : Bool) (B' : ℕ → ℕ → ℤ → ℂ),
      2 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ R →
      R ≤ x ^ (3 : ℕ) → U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → W ≤ x ^ (3 : ℕ) →
      (∀ j ∈ Finset.range (Erdos287.PairPrimeMoment.secondHRoundIndex
          (Erdos287.ClassicalDI.CorrectedBound.completionHeight Erdos287.ClassicalDI.spectralLoss x V R R) + 1),
        100 * Real.exp 6 ≤ Erdos287.ClassicalDI.CorrectedBound.sourceWindowY U V R
          (Erdos287.PairPrimeMoment.secondHWindowScale j) W) →
      ‖∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow W,
        B' u v (TwinSwitch.ETwo.diSign negative k) *
          TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign negative k)‖ ^ 2 ≤
      C_DI * x ^ η_DI * Erdos287.ClassicalDI.CorrectedBound.correctedKSq U V W R R *
        ∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow W,
          ‖B' u v (TwinSwitch.ETwo.diSign negative k)‖ ^ 2)
    (B : ℕ → ℕ → ℤ → ℂ)
    (hB_supp : ∀ u v : ℕ, ∀ w : ℤ, B u v w ≠ 0 →
      N ^ 2 < (u : ℝ) ∧ (u : ℝ) ≤ 4 * N ^ 2 ∧
      N < (v : ℝ) ∧ (v : ℝ) ≤ 4 * N ^ 2 ∧
      (w.natAbs : ℝ) ≤ 64 * a_abs * H₂ * (N / Q) * (v : ℝ)) :
    let Ubox : Finset ℕ := Finset.Icc 1 ⌊4 * N ^ 2⌋₊
    let Wmax : ℕ := ⌊128 * a_abs * H₂ * (N / Q) * (4 * N ^ 2)⌋₊
    let Wbox : Finset ℤ := (Finset.Icc (-(Wmax : ℤ)) (Wmax : ℤ)).erase 0
    let E_tot : ℝ := ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, ‖B u v w‖ ^ 2
    ‖∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
      B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w‖ ≤
    432 * (Real.log x) ^ 3 *
      Real.sqrt (C_DI * x ^ η_DI *
        (20000 * a_abs * (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * H₂ * N ^ 7 / Q +
          R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q))) * E_tot) := by
  intro Ubox Wmax Wbox E_tot
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 : Real.exp 2 < 16 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [he, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (h1.trans_le hx16)
    rwa [Real.log_exp] at this
  have hN0 : 0 < N := by linarith only [hN]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have h4N2_le_x3 : 4 * N ^ 2 ≤ x ^ (3 : ℕ) := by
    have h1 : N ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hN0.le hNX 2
    nlinarith only [h1, hx16, show x ^ (3 : ℕ) = x * x ^ 2 by ring]
  have hR_x3 : R ≤ x ^ (3 : ℕ) := hRX.trans (by have := pow_le_pow_right₀ hx1 (show 1 ≤ 3 by norm_num); simpa using this)

  set A_u : Finset ℕ := (Finset.Icc 1 (Nat.log 2 ⌊4 * N ^ 2⌋₊)).filter
    (fun a => N ^ 2 / 2 < (2 : ℝ) ^ a ∧ (2 : ℝ) ^ a ≤ 4 * N ^ 2)
  set B_v : Finset ℕ := (Finset.Icc 1 (Nat.log 2 ⌊4 * N ^ 2⌋₊)).filter
    (fun b => N / 2 < (2 : ℝ) ^ b ∧ (2 : ℝ) ^ b ≤ 4 * N ^ 2)
  set C_w : ℕ → Finset ℕ := fun b =>
    Finset.range (Nat.log 2 ⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊ + 1)

  have hlog2_le : ∀ M : ℕ, (M : ℝ) ≤ x ^ (3 : ℕ) → ((Nat.log 2 M : ℕ) : ℝ) + 1 ≤ 6 * Real.log x := by
    intro M hM
    by_cases hM0 : M = 0
    · subst hM0; simp; linarith only [hlogx_gt2]
    · have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ x ^ (3 : ℕ) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hM0 : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ)).trans hM
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl
      have hl2' : (6 : ℝ) / 10 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h2 : ((Nat.log 2 M : ℕ) : ℝ) * (6 / 10) ≤ 3 * Real.log x := by
        have := mul_le_mul_of_nonneg_left hl2'.le (Nat.cast_nonneg (Nat.log 2 M))
        linarith only [this, hl]
      linarith only [h2, hlogx_gt2]

  let B_shell : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ := fun a b c u v w =>
    if u ∈ Ubox ∧ v ∈ Ubox ∧ w ∈ Wbox ∧ Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c
    then B u v w else 0
  have hdecomp : (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
        B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w) =
      ∑ a ∈ A_u, ∑ b ∈ B_v, ∑ c ∈ C_w b, ∑ neg : Bool,
        ∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
        ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
        ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
          B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
            TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k) := by

    have hmem_diW : ∀ m : ℕ, 1 ≤ m → m ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ (Nat.log 2 m)) := by
      intro m hm
      unfold TwinSwitch.ETwo.diWindow
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, Nat.le_floor ?_⟩, ?_⟩
      · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        have hle : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast hlt.le
        rw [pow_succ'] at hle; exact hle
      · exact_mod_cast Nat.pow_log_le_self 2 (by omega)

    have hshell_eq : ∀ a ∈ A_u, ∀ b ∈ B_v, ∀ c ∈ C_w b,
        (∑ neg : Bool, ∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
          ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
          ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
            B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)) =
        ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
          if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
            B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w
          else 0 := by
      intro a _ b _ c _

      have hre_uv : ∀ neg : Bool,
          (∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
            ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
            ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
              B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
                TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)) =
          ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
            B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k) := by
        intro neg
        have h1 : ∀ (d : ℕ) (F : ℕ → ℂ), (∀ m, F m ≠ 0 → m ∈ Ubox ∧ Nat.log 2 m = d) →
            (∑ m ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ d), F m) = ∑ m ∈ Ubox, F m := by
          intro d F hF
          apply Finset.sum_bij_ne_zero (fun m _ _ => m)
          · intro m _ hne; exact (hF m hne).1
          · intro _ _ _ _ _ _ h; exact h
          · intro m hm hne
            have hlog := (hF m hne).2
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            exact ⟨m, hlog ▸ hmem_diW m hm1, hne, rfl⟩
          · intro _ _ _; rfl
        rw [h1 a _ (fun u hne => by
          by_contra hc; apply hne
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun k _ => ?_
          have : B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) = 0 := by
            dsimp only [B_shell]
            split_ifs with h
            · exact absurd ⟨h.1, h.2.2.2.1⟩ hc
            · rfl
          rw [this, zero_mul])]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact h1 b _ (fun v hne => by
          by_contra hc; apply hne
          refine Finset.sum_eq_zero fun k _ => ?_
          have : B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) = 0 := by
            dsimp only [B_shell]
            split_ifs with h
            · exact absurd ⟨h.2.1, h.2.2.2.2.1⟩ hc
            · rfl
          rw [this, zero_mul])
      simp_rw [hre_uv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_

      have hbool : (∑ neg : Bool, ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
            B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)) =
          ∑ w ∈ Wbox,
            B_shell a b c u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w := by
        rw [Fintype.sum_bool]
        set posS := Wbox.filter (fun w : ℤ => 0 < w)
        set negS := Wbox.filter (fun w : ℤ => w < 0)
        have hdisj : Disjoint posS negS := by
          rw [Finset.disjoint_left]; intro w h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : Wbox = posS ∪ negS := by
          ext w; simp only [posS, negS, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hw; have hne := (Finset.mem_erase.mp hw).1; rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> exact ⟨hw, h⟩
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        rw [hunion, Finset.sum_union hdisj, add_comm]
        congr 1
        ·
          refine Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => (k : ℤ)) ?_ ?_ ?_ ?_
          · intro k hk hne
            have hBne : B_shell a b c u v (k : ℤ) ≠ 0 := fun h0 => hne (by simp [TwinSwitch.ETwo.diSign, h0])
            dsimp only [B_shell] at hBne; split_ifs at hBne with hc
            · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
              exact Finset.mem_filter.mpr ⟨hc.2.2.1, by omega⟩
            · exact absurd rfl hBne
          · intro _ _ _ _ _ _ h; exact_mod_cast h
          · intro w hw hne
            have hBne : B_shell a b c u v w ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
            dsimp only [B_shell] at hBne; split_ifs at hBne with hc
            · have hw_pos := (Finset.mem_filter.mp hw).2
              refine ⟨w.natAbs, hc.2.2.2.2.2 ▸ hmem_diW w.natAbs (by omega), ?_, by omega⟩
              have hsign : TwinSwitch.ETwo.diSign false w.natAbs = w := by
                simp only [TwinSwitch.ETwo.diSign, Bool.false_eq_true, ↓reduceIte]; omega
              rwa [hsign]
            · exact absurd rfl hBne
          · intro k _ _; simp [TwinSwitch.ETwo.diSign]
        ·
          refine Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => -(k : ℤ)) ?_ ?_ ?_ ?_
          · intro k hk hne
            have hBne : B_shell a b c u v (-(k : ℤ)) ≠ 0 := fun h0 => hne (by simp [TwinSwitch.ETwo.diSign, h0])
            dsimp only [B_shell] at hBne; split_ifs at hBne with hc
            · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
              exact Finset.mem_filter.mpr ⟨hc.2.2.1, by omega⟩
            · exact absurd rfl hBne
          · intro _ _ _ _ _ _ h; omega
          · intro w hw hne
            have hBne : B_shell a b c u v w ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
            dsimp only [B_shell] at hBne; split_ifs at hBne with hc
            · have hw_neg := (Finset.mem_filter.mp hw).2
              refine ⟨w.natAbs, hc.2.2.2.2.2 ▸ hmem_diW w.natAbs (by omega), ?_, by omega⟩
              have hsign : TwinSwitch.ETwo.diSign true w.natAbs = w := by
                simp only [TwinSwitch.ETwo.diSign, ↓reduceIte]; omega
              rwa [hsign]
            · exact absurd rfl hBne
          · intro k _ _; simp [TwinSwitch.ETwo.diSign]
      rw [hbool]
      refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [B_shell]; simp only [hu, hv, hw, true_and]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => hshell_eq a ha b hb c hc]

    have hsw_abc : (∑ a ∈ A_u, ∑ b ∈ B_v, ∑ c ∈ C_w b, ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
          if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
            B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w
          else 0) =
        ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
          ∑ a ∈ A_u, ∑ b ∈ B_v, ∑ c ∈ C_w b,
            if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
              B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w
            else 0 := by
      have h1 : ∀ a b, (∑ c ∈ C_w b, ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
            if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
              B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w else 0) =
          ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, ∑ c ∈ C_w b,
            if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
              B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w else 0 := fun a b => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ a, (∑ b ∈ B_v, ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, ∑ c ∈ C_w b,
            if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
              B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w else 0) =
          ∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox, ∑ b ∈ B_v, ∑ c ∈ C_w b,
            if Nat.log 2 u = a ∧ Nat.log 2 v = b ∧ Nat.log 2 w.natAbs = c then
              B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w else 0 := fun a => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
    rw [hsw_abc]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => ?_
    by_cases hB0 : B u v w = 0
    · simp [hB0]
    · obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi, hw_hi⟩ := hB_supp u v w hB0
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hw1 : 1 ≤ w.natAbs := Int.natAbs_pos.mpr (Finset.mem_erase.mp hw).1
      have ha_m : Nat.log 2 u ∈ A_u := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.log_mono_right (Nat.le_floor hu_hi)⟩, ?_, ?_⟩
        · have : 2 ≤ u := by
            have : (2 : ℝ) < (u : ℝ) := by nlinarith only [hN, hu_lo]
            exact_mod_cast this.le
          exact Nat.le_log_of_pow_le (by norm_num) (by simpa using this)
        · have hlt : (u : ℝ) < (2 : ℝ) ^ (Nat.log 2 u + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) u
          rw [pow_succ'] at hlt; linarith only [hu_lo, hlt]
        · exact (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 u) ≤ (u : ℝ)).trans hu_hi
      have hb_m : Nat.log 2 v ∈ B_v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.log_mono_right (Nat.le_floor hv_hi)⟩, ?_, ?_⟩
        · have : 2 ≤ v := by
            have : (2 : ℝ) < (v : ℝ) := by linarith only [hN, hv_lo]
            exact_mod_cast this.le
          exact Nat.le_log_of_pow_le (by norm_num) (by simpa using this)
        · have hlt : (v : ℝ) < (2 : ℝ) ^ (Nat.log 2 v + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) v
          rw [pow_succ'] at hlt; linarith only [hv_lo, hlt]
        · exact (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 v) ≤ (v : ℝ)).trans hv_hi
      have hc_m : Nat.log 2 w.natAbs ∈ C_w (Nat.log 2 v) := by
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor ?_)))
        have hv_lt : (v : ℝ) < 2 * (2 : ℝ) ^ (Nat.log 2 v) := by
          have hlt : (v : ℝ) < (2 : ℝ) ^ (Nat.log 2 v + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) v
          rwa [pow_succ'] at hlt
        have h1 := mul_le_mul_of_nonneg_left hv_lt.le (show 0 ≤ 64 * a_abs * H₂ * (N / Q) by positivity)
        exact hw_hi.trans (h1.trans_eq (by ring))
      symm
      rw [Finset.sum_eq_single (Nat.log 2 u)
          (fun a _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
          (fun h => absurd ha_m h),
        Finset.sum_eq_single (Nat.log 2 v)
          (fun b _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
          (fun h => absurd hb_m h),
        Finset.sum_eq_single (Nat.log 2 w.natAbs)
          (fun c _ hne => by simp [Ne.symm hne])
          (fun h => absurd hc_m h)]
      simp
  rw [hdecomp]

  have hper_shell : ∀ a ∈ A_u, ∀ b ∈ B_v, ∀ c ∈ C_w b, ∀ neg : Bool,
      ‖∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
        ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
        ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
          B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
            TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)‖ ≤
      Real.sqrt (C_DI * x ^ η_DI *
        (20000 * a_abs * (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * H₂ * N ^ 7 / Q +
          R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q))) * E_tot) := by
    intro a ha_m b hb_m c hc_m neg
    obtain ⟨ha_icc, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ha_m
    obtain ⟨hb_icc, hb_lo, hb_hi⟩ := Finset.mem_filter.mp hb_m
    have hU2 : (2 : ℝ) ≤ (2 : ℝ) ^ a := by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_icc).1
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha1
    have hV1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hW1 : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    have hW_hi_b : (2 : ℝ) ^ c ≤ 128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b := by
      have hc_le : c ≤ Nat.log 2 ⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_m)
      have h1 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (Nat.log 2 ⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊) :=
        pow_le_pow_right₀ (by norm_num) hc_le
      have hge1 : 1 ≤ 128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b := by
        have hNQ : (1 : ℝ) / 2 ≤ N / Q := by rw [le_div_iff₀ hQ0]; linarith only [hQ2N]
        have h12 : 64 ≤ 128 * (N / Q) := by linarith only [hNQ]
        have h3 := one_le_mul_of_one_le_of_one_le ha (one_le_mul_of_one_le_of_one_le hH₂ hV1)
        have h4 := mul_le_mul h12 h3 zero_le_one (by positivity)
        linarith only [h4, show 128 * (N / Q) * (a_abs * (H₂ * (2 : ℝ) ^ b)) = 128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b by ring]
      have hfl_ne : ⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊ := Nat.le_floor hge1
        omega
      exact h1.trans ((by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : _ ≤ (⌊128 * a_abs * H₂ * (N / Q) * (2 : ℝ) ^ b⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity)))
    have hW_x3 : (2 : ℝ) ^ c ≤ x ^ (3 : ℕ) :=
      hW_hi_b.trans ((mul_le_mul_of_nonneg_left hb_hi (by positivity)).trans hW_cap)
    have hdi := hDI ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) ((2 : ℝ) ^ c) neg (B_shell a b c)
      hU2 hV1 hW1 hR hR_x3 (ha_hi.trans h4N2_le_x3) (hb_hi.trans h4N2_le_x3) hW_x3
      (fun j hj => sourceWindowY_dyadic_lb hx hR hN hQ hH₂ ha ha_lo.le hV1 hW1 hW_hi_b hY_cond j hj)
    have hK := correctedKSq_dyadic_bound hR hN hQ hH₂ ha hU2 hV1 hW1 ha_hi hb_hi hW_hi_b
    have hE_le : (∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
        ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
        ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
          ‖B_shell a b c u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2) ≤ E_tot := by
      have h1 : ∀ u v k, ‖B_shell a b c u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2 ≤
          if u ∈ Ubox ∧ v ∈ Ubox ∧ TwinSwitch.ETwo.diSign neg k ∈ Wbox then
            ‖B u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2 else 0 := by
        intro u v k; dsimp only [B_shell]
        split_ifs with hA hB
        · exact le_rfl
        · exact absurd ⟨hA.1, hA.2.1, hA.2.2.1⟩ hB
        · simp
        · simp
      have hinj_w : ∀ u v, (∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
            if u ∈ Ubox ∧ v ∈ Ubox ∧ TwinSwitch.ETwo.diSign neg k ∈ Wbox then
              ‖B u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2 else 0) ≤
          if u ∈ Ubox ∧ v ∈ Ubox then ∑ w ∈ Wbox, ‖B u v w‖ ^ 2 else 0 := by
        intro u v
        by_cases huv : u ∈ Ubox ∧ v ∈ Ubox
        · simp only [huv, true_and, ↓reduceIte]
          have hinj : Set.InjOn (TwinSwitch.ETwo.diSign neg) (TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c) : Set ℕ) := by
            intro k₁ _ k₂ _ hk; cases neg <;> simp [TwinSwitch.ETwo.diSign] at hk <;> omega
          rw [← Finset.sum_filter]
          have hsub : ((TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c)).filter (fun k => TwinSwitch.ETwo.diSign neg k ∈ Wbox)).image
              (TwinSwitch.ETwo.diSign neg) ⊆ Wbox := by
            intro w hw; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hk).2
          calc _ = ∑ w ∈ ((TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c)).filter (fun k => TwinSwitch.ETwo.diSign neg k ∈ Wbox)).image
                (TwinSwitch.ETwo.diSign neg), ‖B u v w‖ ^ 2 :=
                (Finset.sum_image (hinj.mono (by intro k hk; exact (Finset.mem_filter.mp hk).1))).symm
            _ ≤ ∑ w ∈ Wbox, ‖B u v w‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        · have hzero : ∀ k, (if u ∈ Ubox ∧ v ∈ Ubox ∧ TwinSwitch.ETwo.diSign neg k ∈ Wbox then
              ‖B u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2 else 0) = 0 := fun k => by
            split_ifs with hk
            · exact absurd ⟨hk.1, hk.2.1⟩ huv
            · rfl
          simp_rw [hzero, Finset.sum_const_zero]
          simp only [huv, ↓reduceIte, le_rfl]
      refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        (Finset.sum_le_sum fun k _ => h1 u v k).trans (hinj_w u v)).trans ?_
      have hdrop : ∀ (S T : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
          (∑ x ∈ S, if x ∈ T then f x else 0) ≤ ∑ x ∈ T, f x := by
        intro S T f hf
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => hf x)
      have hstep1 : (∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
            ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
              if u ∈ Ubox ∧ v ∈ Ubox then ∑ w ∈ Wbox, ‖B u v w‖ ^ 2 else 0) ≤
          ∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
            if u ∈ Ubox then ∑ v ∈ Ubox, ∑ w ∈ Wbox, ‖B u v w‖ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ Ubox
        · simp only [hu, true_and, ↓reduceIte]
          exact hdrop _ Ubox _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      exact hstep1.trans (hdrop _ Ubox _ fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq_le : ‖∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
          ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
          ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
            B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
              TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)‖ ^ 2 ≤
        C_DI * x ^ η_DI *
          (20000 * a_abs * (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * H₂ * N ^ 7 / Q +
            R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q))) * E_tot :=
      hdi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hE_le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity))
    exact Real.le_sqrt_of_sq_le hsq_le

  have hA_card : (A_u.card : ℝ) ≤ 6 * Real.log x := by
    have h1 : A_u.card ≤ Nat.log 2 ⌊4 * N ^ 2⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have h2 : (A_u.card : ℝ) ≤ ((Nat.log 2 ⌊4 * N ^ 2⌋₊ : ℕ) : ℝ) + 1 := by
      have : (A_u.card : ℝ) ≤ (Nat.log 2 ⌊4 * N ^ 2⌋₊ : ℝ) := by exact_mod_cast h1
      linarith only [this]
    exact h2.trans (hlog2_le _ ((Nat.floor_le (by positivity)).trans h4N2_le_x3))
  have hB_card : (B_v.card : ℝ) ≤ 6 * Real.log x := by
    have h1 : B_v.card ≤ Nat.log 2 ⌊4 * N ^ 2⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have h2 : (B_v.card : ℝ) ≤ ((Nat.log 2 ⌊4 * N ^ 2⌋₊ : ℕ) : ℝ) + 1 := by
      have : (B_v.card : ℝ) ≤ (Nat.log 2 ⌊4 * N ^ 2⌋₊ : ℝ) := by exact_mod_cast h1
      linarith only [this]
    exact h2.trans (hlog2_le _ ((Nat.floor_le (by positivity)).trans h4N2_le_x3))
  have hC_card : ∀ b ∈ B_v, ((C_w b).card : ℝ) ≤ 6 * Real.log x := by
    intro b hb
    have hb_hi := (Finset.mem_filter.mp hb).2.2
    dsimp only [C_w]; rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact hlog2_le _ ((Nat.floor_le (by positivity)).trans ((mul_le_mul_of_nonneg_left hb_hi (by positivity)).trans hW_cap))
  set M_sh := Real.sqrt (C_DI * x ^ η_DI *
    (20000 * a_abs * (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * H₂ * N ^ 7 / Q +
      R ^ 3 * N ^ 3 * Real.sqrt (H₂ * N ^ 3 / Q))) * E_tot)
  have htri : ‖∑ a ∈ A_u, ∑ b ∈ B_v, ∑ c ∈ C_w b, ∑ neg : Bool,
        ∑ u ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ a),
        ∑ v ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ b),
        ∑ k ∈ TwinSwitch.ETwo.diWindow ((2 : ℝ) ^ c),
          B_shell a b c u v (TwinSwitch.ETwo.diSign neg k) *
            TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign neg k)‖ ≤
      ∑ a ∈ A_u, ∑ b ∈ B_v, ∑ c ∈ C_w b, ∑ _neg : Bool, M_sh :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun neg _ => hper_shell a ha b hb c hc neg))))
  refine htri.trans ?_
  have hinner : ∀ a ∈ A_u, ∀ b ∈ B_v, (∑ _c ∈ C_w b, ∑ _neg : Bool, M_sh) ≤ (12 * Real.log x) * M_sh := by
    intro a _ b hb
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_right (hC_card b hb) (show 0 ≤ 2 * M_sh by positivity)
    linarith only [h1]
  have hsum1 : (∑ a ∈ A_u, ∑ b ∈ B_v, ∑ _c ∈ C_w b, ∑ _neg : Bool, M_sh) ≤
      (A_u.card : ℝ) * (B_v.card : ℝ) * ((12 * Real.log x) * M_sh) :=
    (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hinner a ha b hb).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
  have hAB : (A_u.card : ℝ) * (B_v.card : ℝ) ≤ 36 * (Real.log x) ^ 2 := by
    have := mul_le_mul hA_card hB_card (Nat.cast_nonneg _) (by positivity)
    linarith only [this, show 6 * Real.log x * (6 * Real.log x) = 36 * (Real.log x) ^ 2 by ring]
  have hsum2 := mul_le_mul_of_nonneg_right hAB (show 0 ≤ (12 * Real.log x) * M_sh by positivity)
  exact hsum1.trans (hsum2.trans_eq (by ring))

private lemma fouvry_part_B_supp {a σ : ℤ} {Q N Δ : ℝ} {H₂ : ℕ}
    {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)} {c_coeff : ℕ × ℕ → ℕ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 16 ≤ N)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) ∧ q ≤ ⌊3 * Q⌋₊ + 1)
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2) :
    let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
      Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q ∧ (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|)
    let B : ℕ → ℕ → ℤ → ℂ := fun u v w =>
      ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
        if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
          ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
            if h5PropFouvryExp_lFreq a σ q p p' h h' = w then c_coeff p h * starRingEnd ℂ (c_coeff p' h') else 0
        else 0
    ∀ u v : ℕ, ∀ w : ℤ, B u v w ≠ 0 →
      N ^ 2 < (u : ℝ) ∧ (u : ℝ) ≤ 4 * N ^ 2 ∧ N < (v : ℝ) ∧ (v : ℝ) ≤ 4 * N ^ 2 ∧
      (w.natAbs : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (v : ℝ) := by
  intro P_q B u v w hne
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hN0 : 0 < N := by linarith only [hN]
  by_contra hbad
  apply hne
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' => ?_
  split_ifs with huv
  · refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun h' hh' => ?_
    split_ifs with hw
    · exfalso; apply hbad
      obtain ⟨hq1, hq_lo, _⟩ := hQset q hq
      obtain ⟨hp_P, _, _, hqdvd, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'_P, _, _, hqdvd', _⟩ := Finset.mem_filter.mp hp'
      obtain ⟨h1, h2, _⟩ := hP_sub p hp_P
      obtain ⟨h1', h2', _⟩ := hP_sub p' hp'_P
      have hle2N : ∀ n ∈ dyadicIoc N, (n : ℝ) ≤ 2 * N := fun n hn =>
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
      have hgtN : ∀ n ∈ dyadicIoc N, N < (n : ℝ) := fun n hn => by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        linarith [Nat.lt_floor_add_one N]
      have hp1_pos : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp h1).1; omega
      have hp1'_pos : 1 ≤ p'.1 := by have := (Finset.mem_Ioc.mp h1').1; omega
      have hu_gt : N ^ 2 < (u : ℝ) := by rw [← huv.1, Nat.cast_mul]; nlinarith only [hgtN _ h2, hgtN _ h2', hN0]
      have hu_le : (u : ℝ) ≤ 4 * N ^ 2 := by
        rw [← huv.1, Nat.cast_mul]
        have := mul_le_mul (hle2N _ h2) (hle2N _ h2') (Nat.cast_nonneg _) (by positivity)
        linarith only [this, show 2 * N * (2 * N) = 4 * N ^ 2 by ring]
      have hv_gt : N < (v : ℝ) := by
        have h1v : p.1 ≤ v := huv.2 ▸ Nat.le_of_dvd (Nat.lcm_pos hp1_pos hp1'_pos) (Nat.dvd_lcm_left _ _)
        exact (hgtN _ h1).trans_le (by exact_mod_cast h1v)
      have hv_le : (v : ℝ) ≤ 4 * N ^ 2 := by
        have h1v : v ≤ p.1 * p'.1 := huv.2 ▸ Nat.le_of_dvd (Nat.mul_pos hp1_pos hp1'_pos) (Nat.lcm_dvd_mul _ _)
        have := mul_le_mul (hle2N _ h1) (hle2N _ h1') (Nat.cast_nonneg _) (by positivity)
        exact (Nat.cast_le.mpr h1v).trans (by push_cast; linarith only [this, show 2 * N * (2 * N) = 4 * N ^ 2 by ring])
      have hk_le : ∀ r : ℕ × ℕ, r ∈ P_q q → ((h5PropFouvryExp_kQuot q r).natAbs : ℝ) ≤ 4 * N / Q := by
        intro r hr
        obtain ⟨hr_P, _, _, hrdvd, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr1, hr2, _⟩ := hP_sub r hr_P
        have hrdvd2 : (q : ℤ) ∣ ((r.2 : ℤ) - (r.1 : ℤ)) := by obtain ⟨s, hs⟩ := hrdvd; exact ⟨-s, by linarith⟩
        have habs : (q : ℝ) * ((h5PropFouvryExp_kQuot q r).natAbs : ℝ) ≤ 2 * N := by
          have h1r : ((q * (h5PropFouvryExp_kQuot q r).natAbs : ℕ) : ℝ) = (((r.2 : ℤ) - (r.1 : ℤ)).natAbs : ℝ) := by
            have := congrArg Int.natAbs (Int.mul_ediv_cancel' hrdvd2).symm
            rw [Int.natAbs_mul, Int.natAbs_natCast] at this
            dsimp only [h5PropFouvryExp_kQuot]; exact_mod_cast this.symm
          rw [Nat.cast_mul] at h1r
          rw [h1r, h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
          constructor <;> linarith only [hle2N _ hr1, hle2N _ hr2, hN0]
        rw [le_div_iff₀ hQ0]
        have := mul_le_mul_of_nonneg_right hq_lo.le (Nat.cast_nonneg (h5PropFouvryExp_kQuot q r).natAbs)
        linarith only [this, habs]
      have hu1'_n2' : (((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p'.2 : ℝ)) ≤ 2 * (v : ℝ) := by
        have hv_eq : p.1 * (p'.1 / Nat.gcd p.1 p'.1) = v := by
          rw [← huv.2]
          have hg_pos : 1 ≤ Nat.gcd p.1 p'.1 := Nat.gcd_pos_of_pos_left p'.1 hp1_pos
          have h1 := Nat.gcd_mul_lcm p.1 p'.1
          have h2 : Nat.gcd p.1 p'.1 * (p.1 * (p'.1 / Nat.gcd p.1 p'.1)) = p.1 * p'.1 := by
            calc _ = p.1 * (Nat.gcd p.1 p'.1 * (p'.1 / Nat.gcd p.1 p'.1)) := by ring
              _ = p.1 * p'.1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
          exact Nat.eq_of_mul_eq_mul_left hg_pos (h2.trans h1.symm)
        have h1r : (p.1 : ℝ) * ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast hv_eq
        have hle1 : ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) ≤ (v : ℝ) / N := by
          rw [le_div_iff₀ hN0]
          have := mul_le_mul_of_nonneg_right (hgtN _ h1).le (Nat.cast_nonneg (p'.1 / Nat.gcd p.1 p'.1))
          linarith only [this, h1r]
        exact (mul_le_mul hle1 (hle2N _ h2') (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp [hN0.ne'])
      have hu1_n2 : (((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p.2 : ℝ)) ≤ 2 * (v : ℝ) := by
        have hv_eq : p'.1 * (p.1 / Nat.gcd p.1 p'.1) = v := by
          rw [← huv.2]
          have hg_pos : 1 ≤ Nat.gcd p.1 p'.1 := Nat.gcd_pos_of_pos_left p'.1 hp1_pos
          have h1 := Nat.gcd_mul_lcm p.1 p'.1
          have h2 : Nat.gcd p.1 p'.1 * (p'.1 * (p.1 / Nat.gcd p.1 p'.1)) = p.1 * p'.1 := by
            calc _ = p'.1 * (Nat.gcd p.1 p'.1 * (p.1 / Nat.gcd p.1 p'.1)) := by ring
              _ = p'.1 * p.1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
              _ = p.1 * p'.1 := mul_comm _ _
          exact Nat.eq_of_mul_eq_mul_left hg_pos (h2.trans h1.symm)
        have h1r : (p'.1 : ℝ) * ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast hv_eq
        have hle1 : ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) ≤ (v : ℝ) / N := by
          rw [le_div_iff₀ hN0]
          have := mul_le_mul_of_nonneg_right (hgtN _ h1').le (Nat.cast_nonneg (p.1 / Nat.gcd p.1 p'.1))
          linarith only [this, h1r]
        exact (mul_le_mul hle1 (hle2N _ h2) (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp [hN0.ne'])
      have hσ1 : σ.natAbs = 1 := by rcases hσ with rfl | rfl <;> rfl
      have hlf_abs : (w.natAbs : ℝ) ≤
          (a.natAbs : ℝ) * (((h : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) * (((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p'.2 : ℝ))) +
            ((h' : ℝ) * ((h5PropFouvryExp_kQuot q p').natAbs : ℝ) * (((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℝ) * (p.2 : ℝ)))) := by
        rw [← hw]; dsimp only [h5PropFouvryExp_lFreq, h5PropFouvryExp_aCoeff, h5PropFouvryExp_bCoeff]
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, hσ1, mul_one, Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        have htri := abs_sub
          (((h : ℤ) * (h5PropFouvryExp_kQuot q p * ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p'.2 : ℤ)) : ℤ) : ℝ)
          (((h' : ℤ) * (h5PropFouvryExp_kQuot q p' * ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p.2 : ℤ)) : ℤ) : ℝ)
        refine htri.trans_eq ?_
        simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]; ring
      have hh_le : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
      have hh'_le : (h' : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh').2
      have ht1 := mul_le_mul (mul_le_mul hh_le (hk_le p hp) (Nat.cast_nonneg _) (by positivity)) hu1'_n2' (by positivity) (by positivity)
      have ht2 := mul_le_mul (mul_le_mul hh'_le (hk_le p' hp') (Nat.cast_nonneg _) (by positivity)) hu1_n2 (by positivity) (by positivity)
      have hw_le : (w.natAbs : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (v : ℝ) := by
        refine hlf_abs.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (Nat.cast_nonneg _)).trans ?_)
        have hnn : 0 ≤ (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (v : ℝ) := by positivity
        linarith only [hnn, show (a.natAbs : ℝ) * ((H₂ : ℝ) * (4 * N / Q) * (2 * (v : ℝ)) +
          (H₂ : ℝ) * (4 * N / Q) * (2 * (v : ℝ))) = 16 * ((a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (v : ℝ)) by ring]
      exact ⟨hu_gt, hu_le, hv_gt, hv_le, hw_le⟩
    · rfl
  · rfl

private lemma fouvry_part_offdiag_algebra
    {η C_DI K_τ K_log x Q R N Δ T_div a_abs OffSum E_tot : ℝ} {H₂ : ℕ}
    (hη : 0 < η) (hCDI : 0 < C_DI) (hKτ1 : 1 ≤ K_τ) (hKlog : 0 < K_log)
    (hx16 : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : 1 ≤ R) (hN : 16 ≤ N) (hNx : N ≤ x)
    (hΔ : 1 ≤ Δ) (hH₂ : 1 ≤ H₂) (_ha_nn : 0 ≤ a_abs) (ha_x : a_abs ≤ x ^ (η / 100))
    (hlogx_pow : 1 + Real.log x ≤ K_log * x ^ (η / 48))
    (hT_eq : T_div = K_τ * x ^ (5 * η / 24))
    (hE_nn : 0 ≤ E_tot)
    (hOff_di : OffSum ≤ 432 * (Real.log x) ^ 3 *
      Real.sqrt (C_DI * x ^ (η / 4) * (20000 * a_abs *
        (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * (H₂ : ℝ) * N ^ 7 / Q +
          R ^ 3 * N ^ 3 * Real.sqrt ((H₂ : ℝ) * N ^ 3 / Q))) * E_tot))
    (hE_bd : E_tot ≤ 102400 * T_div ^ 4 * (1 + Real.log (8 * N)) *
      ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * (1 + (H₂ : ℝ) * Q / (N * Δ))) :
    Real.sqrt (80 / (Q * R ^ 2)) * Real.sqrt OffSum ≤
      (Real.sqrt 80 * (Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4))) *
        x ^ (2 * η / 3) * (N ^ 2 / Q) *
        ((1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
          ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
           (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
           ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
           (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))) := by
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hN0 : 0 < N := by linarith only [hN]
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  set K4 : ℝ := R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * (H₂ : ℝ) * N ^ 7 / Q +
    R ^ 3 * N ^ 3 * Real.sqrt ((H₂ : ℝ) * N ^ 3 / Q)
  set M_E : ℝ := 1 + (H₂ : ℝ) * Q / (N * Δ)
  have hlog3 : (Real.log x) ^ 3 ≤ K_log ^ 3 * x ^ (3 * η / 48) := by
    have h1 : Real.log x ≤ K_log * x ^ (η / 48) := by linarith only [hlogx_pow]
    have h2 := pow_le_pow_left₀ hlogx_nn h1 3
    refine h2.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (x ^ (η / 48)) 3, ← Real.rpow_mul hx0.le]
    congr 2; push_cast; ring
  have hlog8N : 1 + Real.log (8 * N) ≤ (4 * K_log) * x ^ (η / 48) := by
    have h8x2 : 8 * N ≤ x ^ (2 : ℕ) := by nlinarith only [hNx, hx16, hN0]
    have hl := Real.log_le_log (by positivity) h8x2
    rw [Real.log_pow] at hl; push_cast at hl
    have h1 : 1 + Real.log (8 * N) ≤ 4 * (1 + Real.log x) := by linarith only [hl, hlogx_nn]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
  have hOff_plug : OffSum ≤
      (432 * K_log ^ 3 * x ^ (3 * η / 48)) *
        Real.sqrt ((C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
          x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E) := by
    have hT4 : T_div ^ 4 = K_τ ^ 4 * x ^ (5 * η / 6) := by
      rw [hT_eq, mul_pow, ← Real.rpow_natCast (x ^ (5 * η / 24)) 4, ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    have hE_plug : E_tot ≤
        (102400 * K_τ ^ 4 * (4 * K_log)) * x ^ (5 * η / 6 + η / 48) * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E := by
      refine hE_bd.trans ?_
      rw [hT4]
      have hm := mul_le_mul_of_nonneg_left hlog8N (show 0 ≤ 102400 * (K_τ ^ 4 * x ^ (5 * η / 6)) by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E by dsimp only [M_E]; positivity)
      refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_)
      rw [Real.rpow_add hx0]; ring
    have hinner_le : C_DI * x ^ (η / 4) * (20000 * a_abs * K4) * E_tot ≤
        (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
          x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_x (show 0 ≤ C_DI * x ^ (η / 4) * 20000 by positivity))
        (show 0 ≤ K4 by dsimp only [K4]; positivity)) hE_plug hE_nn (by dsimp only [K4]; positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      simp only [Real.rpow_add hx0]; ring
    exact hOff_di.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hlog3 (by norm_num)).trans_eq (by ring))
      (Real.sqrt_le_sqrt hinner_le) (Real.sqrt_nonneg _) (by positivity))
  have hrtOff := Real.sqrt_le_sqrt hOff_plug
  rw [Real.sqrt_mul (by positivity), ← h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt (by dsimp only [K4, M_E]; positivity)] at hrtOff
  have h80_split : Real.sqrt (80 / (Q * R ^ 2)) = Real.sqrt 80 * (N ^ 2 / Q) * (Q ^ 2 / (R ^ 4 * N ^ 8)) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_div (by norm_num), h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt (by positivity),
      Real.sqrt_div (sq_nonneg Q), Real.sqrt_sq hQ0.le,
      show R ^ 4 * N ^ 8 = (R ^ 2 * N ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.sqrt_div hQ0.le, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0.le,
      show N ^ 4 = (N ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg N), Real.sqrt_mul hQ0.le, Real.sqrt_sq hR0.le]
    have hrtQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ0).ne'
    have hQ_sq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0.le
    calc Real.sqrt 80 / (Real.sqrt Q * R)
        = Real.sqrt 80 * (N ^ 2 / (Real.sqrt Q * Real.sqrt Q)) * (Real.sqrt Q / (R * N ^ 2)) := by
          field_simp [hrtQ, hR0.ne', hN0.ne']
      _ = _ := by rw [hQ_sq]
  have hmul := mul_le_mul_of_nonneg_left hrtOff (Real.sqrt_nonneg (80 / (Q * R ^ 2)))
  rw [h80_split] at hmul
  have hcomb_q : (Q ^ 2 / (R ^ 4 * N ^ 8)) ^ ((1 : ℝ) / 4) *
        ((C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
          x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E) ^ ((1 : ℝ) / 4) =
      (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4) *
        x ^ ((η / 4 + η / 100 + 5 * η / 6 + η / 48) / 4) *
        M_E ^ ((1 : ℝ) / 4) *
        (K4 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.mul_rpow (by positivity) (by dsimp only [K4, M_E]; positivity)]
    have hinside : Q ^ 2 / (R ^ 4 * N ^ 8) *
          ((C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
            x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E) =
        (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
          x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * M_E * (K4 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4)) := by
      field_simp [hQ0.ne', hR0.ne', hN0.ne']
    rw [hinside, Real.mul_rpow (by dsimp only [M_E]; positivity) (by dsimp only [K4]; positivity),
      Real.mul_rpow (by positivity) (by dsimp only [M_E]; positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
    congr 3; ring
  have hrt432 : Real.sqrt (432 * K_log ^ 3 * x ^ (3 * η / 48)) =
      Real.sqrt (432 * K_log ^ 3) * x ^ (3 * η / 96) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (3 * η / 48)), ← Real.rpow_mul hx0.le]
    congr 2; ring
  have hx_exp : x ^ (3 * η / 96) * x ^ ((η / 4 + η / 100 + 5 * η / 6 + η / 48) / 4) ≤ x ^ (2 * η / 3) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
  have hK4_q : (K4 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4)) ^ ((1 : ℝ) / 4) ≤
      (Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
      (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
      ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
      (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4) := by
    have heq4 : K4 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) =
        Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2 +
        Q * (H₂ : ℝ) ^ 2 * N / R +
        (H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2 +
        Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R := by
      have h4th : R ^ 3 * N ^ 3 * Real.sqrt ((H₂ : ℝ) * N ^ 3 / Q) * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) =
          Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R := by
        have hrtN3 : Real.sqrt (N ^ 3) = N ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 3, ← Real.rpow_mul hN0.le]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hrtN3,
          Real.sqrt_eq_rpow (H₂ : ℝ), Real.sqrt_eq_rpow Q]
        have hQ_div : Q / Q ^ ((1 : ℝ) / 2) = Q ^ ((1 : ℝ) / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one Q]
          rw [← Real.rpow_sub hQ0]; congr 1; norm_num
        have hH_mul : (H₂ : ℝ) ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ 2 = (H₂ : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (H₂ : ℝ) 2, ← Real.rpow_add (by positivity)]; congr 1; push_cast; norm_num
        have hN_div : N ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 2)) / N = N ^ ((1 : ℝ) / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one N]
          rw [← Real.rpow_sub hN0]; congr 1; push_cast; norm_num
        calc R ^ 3 * N ^ 3 * ((H₂ : ℝ) ^ ((1 : ℝ) / 2) * N ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 2)) / Q ^ ((1 : ℝ) / 2)) *
              Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4)
            = (Q / Q ^ ((1 : ℝ) / 2)) * ((H₂ : ℝ) ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ 2) *
              (N ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 2)) / N) / R := by
              field_simp [hR0.ne', hN0.ne', (Real.rpow_pos_of_pos hQ0 _).ne']
          _ = _ := by rw [hQ_div, hH_mul, hN_div]
      dsimp only [K4]
      calc (R ^ 2 * N ^ 8 + R ^ 3 * N ^ 5 + R ^ 2 * (H₂ : ℝ) * N ^ 7 / Q +
            R ^ 3 * N ^ 3 * Real.sqrt ((H₂ : ℝ) * N ^ 3 / Q)) * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4)
          = R ^ 2 * N ^ 8 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) +
            R ^ 3 * N ^ 5 * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) +
            (R ^ 2 * (H₂ : ℝ) * N ^ 7 / Q) * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) +
            R ^ 3 * N ^ 3 * Real.sqrt ((H₂ : ℝ) * N ^ 3 / Q) * Q * (H₂ : ℝ) ^ 2 / (R ^ 4 * N ^ 4) := by ring
        _ = Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2 + Q * (H₂ : ℝ) ^ 2 * N / R + (H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2 +
            Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R := by
            rw [h4th]; congr 1; field_simp [hQ0.ne', hR0.ne', hN0.ne']
    rw [heq4]
    exact h5PropFouvryExp_quarter_add4_le (by positivity) (by positivity) (by positivity) (by positivity)
  rw [h80_split]
  refine hmul.trans ?_
  rw [hrt432]
  have hre1 : Real.sqrt 80 * (N ^ 2 / Q) * (Q ^ 2 / (R ^ 4 * N ^ 8)) ^ ((1 : ℝ) / 4) *
        (Real.sqrt (432 * K_log ^ 3) * x ^ (3 * η / 96) *
          ((C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
            x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E) ^ ((1 : ℝ) / 4)) =
      Real.sqrt 80 * Real.sqrt (432 * K_log ^ 3) * (N ^ 2 / Q) * x ^ (3 * η / 96) *
        ((Q ^ 2 / (R ^ 4 * N ^ 8)) ^ ((1 : ℝ) / 4) *
          ((C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) *
            x ^ (η / 4 + η / 100 + 5 * η / 6 + η / 48) * K4 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * M_E) ^ ((1 : ℝ) / 4)) := by ring
  rw [hre1, hcomb_q]
  have hstep := mul_le_mul hx_exp hK4_q (by dsimp only [K4]; positivity) (by positivity)
  have hfin := mul_le_mul_of_nonneg_left hstep
    (show 0 ≤ Real.sqrt 80 * Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4) *
      (N ^ 2 / Q) * M_E ^ ((1 : ℝ) / 4) by dsimp only [M_E]; positivity)
  exact (le_of_eq (by ring)).trans (hfin.trans_eq (by ring))

lemma h5PropFouvryExp_fouvry_single_part_bound
    {η C_DI K_τ K_log x Q R N Δ : ℝ} {a σ : ℤ} {H₂ : ℕ}
    {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)} {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ} {ξ : ℝ}
    (hη : 0 < η) (_hη_le : η ≤ 1 / 100) (hCDI : 0 < C_DI) (hKτ1 : 1 ≤ K_τ) (hKlog : 0 < K_log)
    (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hx : max 16 ((100 * 704 * Real.exp 6) ^ (4 : ℕ)) ≤ x)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : 1 ≤ R) (hN : 16 ≤ N) (hQ2N : Q < 2 * N)
    (hRx : R ≤ x) (hNx : N ≤ x) (hΔ : 1 ≤ Δ) (hH₂ : 1 ≤ H₂) (hH₂x : (H₂ : ℝ) ≤ x ^ (4 : ℕ))
    (ha_x : (a.natAbs : ℝ) ≤ x ^ (η / 100))
    (hY_cond : (H₂ : ℝ) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss ≤
      Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2))
    (hW_cap : 128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ))
    (hlogx_pow : 1 + Real.log x ≤ K_log * x ^ (η / 48))
    (hτ_box : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (4 * N ^ 2) ((H₂ : ℝ) * (4 * N)) →
      (m.divisors.card : ℝ) ≤ K_τ * x ^ (5 * η / 24))
    (hDI : ∀ (U V W : ℝ) (negative : Bool) (B' : ℕ → ℕ → ℤ → ℂ),
      2 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ R →
      R ≤ x ^ (3 : ℕ) → U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → W ≤ x ^ (3 : ℕ) →
      (∀ j ∈ Finset.range (Erdos287.PairPrimeMoment.secondHRoundIndex
          (Erdos287.ClassicalDI.CorrectedBound.completionHeight Erdos287.ClassicalDI.spectralLoss x V R R) + 1),
        100 * Real.exp 6 ≤ Erdos287.ClassicalDI.CorrectedBound.sourceWindowY U V R
          (Erdos287.PairPrimeMoment.secondHWindowScale j) W) →
      ‖∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow W,
        B' u v (TwinSwitch.ETwo.diSign negative k) *
          TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v (TwinSwitch.ETwo.diSign negative k)‖ ^ 2 ≤
      C_DI * x ^ (η / 4) * Erdos287.ClassicalDI.CorrectedBound.correctedKSq U V W R R *
        ∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow W,
          ‖B' u v (TwinSwitch.ETwo.diSign negative k)‖ ^ 2)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) ∧ q ≤ ⌊3 * Q⌋₊ + 1)
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2)
    (hP_cross : ∀ p ∈ Pset, ∀ p' ∈ Pset, Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2)
    (hlam : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1)
    (hα : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) :
    let Triples : Finset (ℕ × ℕ × ℕ) := (Qset ×ˢ (dyadicIoc R ×ˢ dyadicIoc R)).filter
      (fun t => Nat.Coprime t.2.1 a.natAbs ∧ Nat.Coprime t.2.2 a.natAbs ∧
        Nat.Coprime t.2.1 t.2.2 ∧ Nat.Coprime t.2.2 t.1)
    let coeffT : ℕ × ℕ × ℕ → ℂ := fun t =>
      ((SwitchSqrt.bumpFun ((t.1 : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (t.1 : ℝ))) *
      (lam t.1 t.2.1 * starRingEnd ℂ (lam t.1 t.2.2) *
        SwitchSqrt.eC (-(ξ * Real.log (t.2.1 : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (t.2.2 : ℝ))) /
        ((t.1 * t.2.1 * t.2.2 : ℕ) : ℂ))
    let c_coeff : ℕ × ℕ → ℕ → ℂ := fun p h =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then α p.1 * starRingEnd ℂ (α p.2) * SwitchSqrt.eC (ξ * Real.log (h : ℝ)) else 0
    let Z_part : ℕ × ℕ × ℕ → ℂ := fun t =>
      ∑ p ∈ Pset.filter (fun p =>
          Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|),
        ∑ h ∈ Finset.Icc 1 H₂,
          if Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2 then
            c_coeff p h * SwitchSqrt.eC (
              (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (h5PropFouvryExp_kQuot t.1 p : ℝ)) *
                ((((p.2 * t.2.1 : ℕ) : ZMod (p.1 * t.2.2))⁻¹).val : ℝ)) / ((p.1 * t.2.2 : ℕ) : ℝ))
          else 0
    ‖∑ t ∈ Triples, coeffT t * Z_part t‖ ≤
      (Real.sqrt 80 * (Real.sqrt (36 * 24) * K_τ ^ 2 * (5 * K_log) +
        Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4))) *
      x ^ (2 * η / 3) * (N ^ 2 / Q) *
        (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
         (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
           ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
            (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
            ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
            (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))) := by
  intro Triples coeffT c_coeff Z_part
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hN0 : 0 < N := by linarith only [hN]
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hH₂1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  set T_div : ℝ := K_τ * x ^ (5 * η / 24)
  have hT1 : 1 ≤ T_div := one_le_mul_of_one_le_of_one_le hKτ1 (Real.one_le_rpow hx1 (by positivity))

  have hcoeff_sq : (∑ t ∈ Triples, ‖coeffT t‖ ^ 2) ≤ 80 / (Q * R ^ 2) := by
    have hpt : ∀ t ∈ Triples, ‖coeffT t‖ ^ 2 ≤ 4 / (Q ^ 2 * R ^ 4) := by
      intro t ht
      have ht_prod := (Finset.mem_filter.mp ht).1
      have hq_m := (Finset.mem_product.mp ht_prod).1
      have hr1_m := (Finset.mem_product.mp (Finset.mem_product.mp ht_prod).2).1
      have hr2_m := (Finset.mem_product.mp (Finset.mem_product.mp ht_prod).2).2
      obtain ⟨hq1, hq_gt, _⟩ := hQset t.1 hq_m
      have hr1_gt : R < (t.2.1 : ℝ) := by
        have : (⌊R⌋₊ : ℝ) + 1 ≤ (t.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr1_m).1
        linarith [Nat.lt_floor_add_one R]
      have hr2_gt : R < (t.2.2 : ℝ) := by
        have : (⌊R⌋₊ : ℝ) + 1 ≤ (t.2.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr2_m).1
        linarith [Nat.lt_floor_add_one R]
      have hr11 : 1 ≤ t.2.1 := by have := (Finset.mem_Ioc.mp hr1_m).1; omega
      have hr21 : 1 ≤ t.2.2 := by have := (Finset.mem_Ioc.mp hr2_m).1; omega
      have hnorm : ‖coeffT t‖ ≤ 2 / (Q * R ^ 2) := by
        dsimp only [coeffT]
        rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _),
          h5PropFouvryExp_norm_eC_f, h5PropFouvryExp_norm_eC_f, h5PropFouvryExp_norm_eC_f, Complex.norm_conj, Complex.norm_natCast, mul_one, mul_one, mul_one]
        have hnum : SwitchSqrt.bumpFun ((t.1 : ℝ) / Q) * (‖lam t.1 t.2.1‖ * ‖lam t.1 t.2.2‖) ≤ 1 := by
          have h1 := mul_le_mul (hlam t.1 t.2.1 hq1 hr11) (hlam t.1 t.2.2 hq1 hr21) (norm_nonneg _) zero_le_one
          have h2 := mul_le_mul (SwitchSqrt.bumpFun_le_one ((t.1 : ℝ) / Q)) h1 (by positivity) zero_le_one
          linarith only [h2]
        have hden : Q * R ^ 2 / 2 ≤ ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
          push_cast
          have h1 := mul_le_mul hq_gt.le (mul_le_mul hr1_gt.le hr2_gt.le hR0.le (by positivity)) (by positivity) (by positivity)
          linarith only [h1, show Q / 2 * (R * R) = Q * R ^ 2 / 2 by ring]
        have hdiv := div_le_div₀ zero_le_one hnum (by positivity : 0 < Q * R ^ 2 / 2) hden
        refine (le_of_eq (by ring)).trans (hdiv.trans_eq ?_)
        field_simp [hQ0.ne', hR0.ne']
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
    have hTcard : (Triples.card : ℝ) ≤ 20 * Q * R ^ 2 := by
      have hsub : Triples ⊆ Qset ×ˢ (dyadicIoc R ×ˢ dyadicIoc R) := Finset.filter_subset _ _
      have hQcard : (Qset.card : ℝ) ≤ 5 * Q := by
        have hsubQ : Qset ⊆ Finset.Icc 1 (⌊3 * Q⌋₊ + 1) := fun q hq =>
          Finset.mem_Icc.mpr ⟨(hQset q hq).1, (hQset q hq).2.2⟩
        have hc : (Qset.card : ℝ) ≤ (⌊3 * Q⌋₊ : ℝ) + 1 := by
          exact_mod_cast (Finset.card_le_card hsubQ).trans (by simp : (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card ≤ ⌊3 * Q⌋₊ + 1)
        linarith only [hc, Nat.floor_le (show 0 ≤ 3 * Q by positivity), hQ]
      have hRcard : ((dyadicIoc R).card : ℝ) ≤ 2 * R := by
        have hsubR : dyadicIoc R ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun r hr =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hr).1; omega, (Finset.mem_Ioc.mp hr).2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hsubR).trans (by simp))).trans (Nat.floor_le (by positivity))
      have h1 : (Triples.card : ℝ) ≤ (Qset.card : ℝ) * (((dyadicIoc R).card : ℝ) * ((dyadicIoc R).card : ℝ)) := by
        have := Finset.card_le_card hsub; simp only [Finset.card_product] at this; exact_mod_cast this
      have h2 := mul_le_mul hQcard (mul_le_mul hRcard hRcard (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      exact h1.trans (h2.trans_eq (by ring))
    have hsum : (∑ t ∈ Triples, ‖coeffT t‖ ^ 2) ≤ (Triples.card : ℝ) * (4 / (Q ^ 2 * R ^ 4)) :=
      (Finset.sum_le_sum hpt).trans_eq (by simp [Finset.sum_const])
    have h2 := mul_le_mul_of_nonneg_right hTcard (show 0 ≤ 4 / (Q ^ 2 * R ^ 4) by positivity)
    refine hsum.trans (h2.trans_eq ?_)
    field_simp [hQ0.ne', hR0.ne']; ring
  have hCS : ‖∑ t ∈ Triples, coeffT t * Z_part t‖ ≤
      Real.sqrt (80 / (Q * R ^ 2)) * Real.sqrt (∑ t ∈ Triples, ‖Z_part t‖ ^ 2) := by
    have htri : ‖∑ t ∈ Triples, coeffT t * Z_part t‖ ≤ ∑ t ∈ Triples, ‖coeffT t‖ * ‖Z_part t‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun t _ => norm_mul (coeffT t) (Z_part t))
    have hcs := h5PropFouvryExp_sum_mul_le_sqrt_mul_sqrt_f Triples (fun t => ‖coeffT t‖) (fun t => ‖Z_part t‖)
    exact (htri.trans hcs).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcoeff_sq) (Real.sqrt_nonneg _))

  set Rbox := Finset.Icc 1 ⌈5 * R⌉₊
  have hdecouple : (∑ t ∈ Triples, ‖Z_part t‖ ^ 2) ≤
      ∑ q ∈ Qset, ∑ r₂ ∈ Rbox, ∑ r₁ ∈ Rbox,
        if Nat.Coprime r₁ r₂ then
          TwinSwitch.ETwo.spectralWeight R r₂ * TwinSwitch.ETwo.spectralWeight R r₁ * ‖Z_part (q, r₁, r₂)‖ ^ 2
        else 0 := by
    have hsubR : dyadicIoc R ⊆ Rbox := fun r hr => by
      refine Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hr).1; omega, ?_⟩
      have hle : (r : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr).2).trans (Nat.floor_le (by positivity))
      have : (r : ℝ) ≤ (⌈5 * R⌉₊ : ℝ) := hle.trans ((by linarith only [hR0] : 2 * R ≤ 5 * R).trans (Nat.le_ceil _))
      exact_mod_cast this
    have hsubT : Triples ⊆ Qset ×ˢ (Rbox ×ˢ Rbox) := fun t ht => by
      have ht_p := (Finset.mem_filter.mp ht).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp ht_p).1,
        Finset.mem_product.mpr ⟨hsubR (Finset.mem_product.mp (Finset.mem_product.mp ht_p).2).1,
          hsubR (Finset.mem_product.mp (Finset.mem_product.mp ht_p).2).2⟩⟩
    have hpt : ∀ t ∈ Triples, ‖Z_part t‖ ^ 2 =
        if Nat.Coprime t.2.1 t.2.2 then
          TwinSwitch.ETwo.spectralWeight R t.2.2 * TwinSwitch.ETwo.spectralWeight R t.2.1 * ‖Z_part t‖ ^ 2
        else 0 := by
      intro t ht
      obtain ⟨ht_p, _, _, hc12, _⟩ := Finset.mem_filter.mp ht
      have hr1_m := (Finset.mem_product.mp (Finset.mem_product.mp ht_p).2).1
      have hr2_m := (Finset.mem_product.mp (Finset.mem_product.mp ht_p).2).2
      have hw1 : TwinSwitch.ETwo.spectralWeight R t.2.1 = 1 :=
        TwinSwitch.ETwo.spectralWeight_full hR0 t.2.1
          (by have : (⌊R⌋₊ : ℝ) + 1 ≤ (t.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr1_m).1
              linarith [Nat.lt_floor_add_one R])
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hr1_m).2).trans (Nat.floor_le (by positivity)))
      have hw2 : TwinSwitch.ETwo.spectralWeight R t.2.2 = 1 :=
        TwinSwitch.ETwo.spectralWeight_full hR0 t.2.2
          (by have : (⌊R⌋₊ : ℝ) + 1 ≤ (t.2.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr2_m).1
              linarith [Nat.lt_floor_add_one R])
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hr2_m).2).trans (Nat.floor_le (by positivity)))
      simp [hc12, hw1, hw2]
    rw [Finset.sum_congr rfl hpt]
    have hle : (∑ t ∈ Triples, if Nat.Coprime t.2.1 t.2.2 then
          TwinSwitch.ETwo.spectralWeight R t.2.2 * TwinSwitch.ETwo.spectralWeight R t.2.1 * ‖Z_part t‖ ^ 2 else 0) ≤
        ∑ t ∈ Qset ×ˢ (Rbox ×ˢ Rbox), if Nat.Coprime t.2.1 t.2.2 then
          TwinSwitch.ETwo.spectralWeight R t.2.2 * TwinSwitch.ETwo.spectralWeight R t.2.1 * ‖Z_part t‖ ^ 2 else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubT fun t _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (TwinSwitch.ETwo.spectralWeight_bounds R t.2.2).1
            (TwinSwitch.ETwo.spectralWeight_bounds R t.2.1).1) (sq_nonneg _)
        · exact le_rfl
    refine hle.trans_eq ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_product, Finset.sum_comm]

  have hQ_props : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) := fun q hq => ⟨(hQset q hq).1, (hQset q hq).2.1⟩
  have hexp := fouvry_part_energy_expand (a := a) (σ := σ) (Q := Q) (R := R) (N := N) (Δ := Δ) (H₂ := H₂)
    (Qset := Qset) (Pset := Pset) (c_coeff := c_coeff) hQ hR hN hΔ hH₂ hQ_props hP_sub hP_cross hσ
  dsimp only at hexp
  set Ubox : Finset ℕ := Finset.Icc 1 ⌊4 * N ^ 2⌋₊
  set Wmax : ℕ := ⌊128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2)⌋₊
  set Wbox : Finset ℤ := (Finset.Icc (-(Wmax : ℤ)) (Wmax : ℤ)).erase 0
  let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
    Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q ∧ (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|)
  let B : ℕ → ℕ → ℤ → ℂ := fun u v w =>
    ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
      if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
        ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if h5PropFouvryExp_lFreq a σ q p p' h h' = w then c_coeff p h * starRingEnd ℂ (c_coeff p' h') else 0
      else 0
  have hc_bd : ∀ p h, ‖c_coeff p h‖ ≤ 1 := fun p h => by
    dsimp only [c_coeff]
    split_ifs with h12
    · rw [norm_mul, norm_mul, Complex.norm_conj, h5PropFouvryExp_norm_eC_f, mul_one]
      have := mul_le_mul (hα p.1 h12.1) (hα p.2 h12.2) (norm_nonneg _) zero_le_one
      linarith only [this]
    · simp

  set DiagSum : ℝ := ‖∑ u ∈ Ubox, ∑ v ∈ Ubox, B u v 0 * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v 0‖
  have hDiag_bd : DiagSum ≤ (36 * 24) * R ^ 2 * T_div ^ 4 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) := by
    have h1 : DiagSum ≤ (36 * R ^ 2) * ∑ u ∈ Ubox, ∑ v ∈ Ubox, ‖B u v 0‖ := by
      dsimp only [DiagSum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => norm_sum_le _ _).trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h5PropFouvryExp_norm_DIKernel_zero_le hR u v) (norm_nonneg _)
    have h2 : (∑ u ∈ Ubox, ∑ v ∈ Ubox, ‖B u v 0‖) ≤
        ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0 := by
      have hpt : ∀ u v : ℕ, ‖B u v 0‖ ≤
          ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
            if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
              ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0
            else 0 := by
        intro u v
        dsimp only [B]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' _ => ?_)))
        split_ifs
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun h' _ => ?_))
          split_ifs
          · rw [norm_mul, Complex.norm_conj]
            have := mul_le_mul (hc_bd p h) (hc_bd p' h') (norm_nonneg _) zero_le_one; linarith only [this]
          · simp
        · simp
      refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v).trans ?_

      have hsw : ∀ {α : Type} (S : Finset α) (F : α → ℕ → ℕ → ℝ),
          (∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ x ∈ S, F x u v) = ∑ x ∈ S, ∑ u ∈ Ubox, ∑ v ∈ Ubox, F x u v := by
        intro α S F
        have h1 : ∀ u, (∑ v ∈ Ubox, ∑ x ∈ S, F x u v) = ∑ x ∈ S, ∑ v ∈ Ubox, F x u v := fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      rw [hsw Qset]; refine Finset.sum_le_sum fun q _ => ?_
      rw [hsw (P_q q)]; refine Finset.sum_le_sum fun p _ => ?_
      rw [hsw (P_q q)]; refine Finset.sum_le_sum fun p' _ => ?_
      by_cases huv : p.2 * p'.2 ∈ Ubox ∧ Nat.lcm p.1 p'.1 ∈ Ubox
      · rw [Finset.sum_eq_single (p.2 * p'.2)
            (fun u _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]) (fun h => absurd huv.1 h),
          Finset.sum_eq_single (Nat.lcm p.1 p'.1)
            (fun v _ hne => by simp [Ne.symm hne]) (fun h => absurd huv.2 h)]
        simp
      · have hz : (∑ u ∈ Ubox, ∑ v ∈ Ubox,
            if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
              ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂, if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0
            else 0) = 0 :=
          Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            split_ifs with h
            · exact absurd ⟨h.1 ▸ hu, h.2 ▸ hv⟩ huv
            · rfl
        rw [hz]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hdiag := h5PropFouvryExp_fouvry_diag_count_le ha hσ hQ hN hΔ hH₂ hT1 hQ_props hP_sub hP_cross hτ_box
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hdiag) (by positivity))).trans_eq (by ring)

  set OffSum : ℝ := ‖∑ u ∈ Ubox, ∑ v ∈ Ubox, ∑ w ∈ Wbox,
    B u v w * TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v w‖
  have hB_supp : ∀ u v : ℕ, ∀ w : ℤ, B u v w ≠ 0 →
      N ^ 2 < (u : ℝ) ∧ (u : ℝ) ≤ 4 * N ^ 2 ∧ N < (v : ℝ) ∧ (v : ℝ) ≤ 4 * N ^ 2 ∧
      (w.natAbs : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (v : ℝ) :=
    fouvry_part_B_supp hσ hQ hN hQset hP_sub
  have hOff_di := fouvry_offdiag_dyadic_bound (η_DI := η / 4) (C_DI := C_DI) (by positivity) hCDI
    hx hR hN hQ hQ2N hH₂1 ha1 hRx hNx hW_cap hY_cond hDI B hB_supp
  dsimp only at hOff_di
  have hE_bd := h5PropFouvryExp_fouvry_offdiag_energy_le ha hσ hQ hN hQ2N hΔ hH₂ hT1 hQset hP_sub hP_cross hc_bd
    (fun m hm hle => hτ_box m hm (hle.trans (le_max_left _ _)))
    (Ubox := Ubox) (Vbox := Ubox) (Wbox := Wbox) (fun w hw => (Finset.mem_erase.mp hw).1)
  dsimp only at hE_bd

  have hRe_le : (∑ t ∈ Triples, ‖Z_part t‖ ^ 2) ≤ DiagSum + OffSum := by
    refine hdecouple.trans (hexp.trans_le ?_)
    exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
  have hstep_sq : ‖∑ t ∈ Triples, coeffT t * Z_part t‖ ≤
      Real.sqrt (80 / (Q * R ^ 2)) * (Real.sqrt DiagSum + Real.sqrt OffSum) :=
    hCS.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hRe_le).trans
      (h5PropFouvryExp_sqrt_add_le_f (norm_nonneg _) (norm_nonneg _))) (Real.sqrt_nonneg _))

  have hDiag_part : Real.sqrt (80 / (Q * R ^ 2)) * Real.sqrt DiagSum ≤
      (Real.sqrt 80 * (Real.sqrt (36 * 24) * K_τ ^ 2 * (5 * K_log))) *
        x ^ (2 * η / 3) * (N ^ 2 / Q) * Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) := by
    have hlogH : 1 + Real.log (H₂ : ℝ) ≤ (5 * K_log) * x ^ (η / 48) := by
      have h1 := Real.log_le_log (by positivity) hH₂x
      rw [Real.log_pow] at h1; push_cast at h1
      have h2 : 1 + Real.log (H₂ : ℝ) ≤ 5 * (1 + Real.log x) := by linarith only [h1, hlogx_nn]
      exact h2.trans ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
    have hrtD : Real.sqrt DiagSum ≤
        Real.sqrt (36 * 24) * R * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) * N * Real.sqrt (H₂ : ℝ) := by
      refine (Real.sqrt_le_sqrt hDiag_bd).trans_eq ?_
      have heq : (36 * 24) * R ^ 2 * T_div ^ 4 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) =
          (36 * 24) * (R * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) * N) ^ 2 * (H₂ : ℝ) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by have := Real.log_nonneg hH₂1; positivity)]
      ring
    have hT2_log : T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) ≤ K_τ ^ 2 * (5 * K_log) * x ^ (2 * η / 3) := by
      have hT2 : T_div ^ 2 = K_τ ^ 2 * x ^ (5 * η / 12) := by
        dsimp only [T_div]; rw [mul_pow, ← Real.rpow_natCast (x ^ (5 * η / 24)) 2, ← Real.rpow_mul hx0.le]
        congr 2; push_cast; ring
      rw [hT2]
      have hm := mul_le_mul_of_nonneg_left hlogH (show 0 ≤ K_τ ^ 2 * x ^ (5 * η / 12) by positivity)
      have hx_le : x ^ (5 * η / 12) * x ^ (η / 48) ≤ x ^ (2 * η / 3) := by
        rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
      have h2 := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ K_τ ^ 2 * (5 * K_log) by positivity)
      exact (hm.trans_eq (by ring)).trans h2
    have hmul := mul_le_mul_of_nonneg_left hrtD (Real.sqrt_nonneg (80 / (Q * R ^ 2)))
    have halg : Real.sqrt (80 / (Q * R ^ 2)) * (Real.sqrt (36 * 24) * R * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) * N * Real.sqrt (H₂ : ℝ)) =
        (Real.sqrt 80 * Real.sqrt (36 * 24) * (N ^ 2 / Q) * Real.sqrt (Q * (H₂ : ℝ) / N ^ 2)) *
          (T_div ^ 2 * (1 + Real.log (H₂ : ℝ))) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul hQ0.le, Real.sqrt_sq hR0.le,
        Real.sqrt_div (by positivity), Real.sqrt_mul hQ0.le, Real.sqrt_sq hN0.le]
      have hrtQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ0).ne'
      have hQ_sq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0.le
      calc Real.sqrt 80 / (Real.sqrt Q * R) * (Real.sqrt (36 * 24) * R * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) * N * Real.sqrt (H₂ : ℝ))
          = (Real.sqrt 80 * Real.sqrt (36 * 24) * (N ^ 2 / (Real.sqrt Q * Real.sqrt Q)) *
              (Real.sqrt Q * Real.sqrt (H₂ : ℝ) / N)) * (T_div ^ 2 * (1 + Real.log (H₂ : ℝ))) := by
            field_simp [hrtQ, hR0.ne', hN0.ne']
        _ = _ := by rw [hQ_sq]
    rw [halg] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_left hT2_log (by positivity)).trans_eq (by ring))

  have hOff_part := fouvry_part_offdiag_algebra hη hCDI hKτ1 hKlog hx16 hQ hR hN hNx hΔ hH₂
    (Nat.cast_nonneg a.natAbs) ha_x hlogx_pow rfl
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hOff_di hE_bd

  refine hstep_sq.trans ?_
  rw [mul_add]
  have hsum := add_le_add hDiag_part hOff_part
  set A1 : ℝ := Real.sqrt 80 * (Real.sqrt (36 * 24) * K_τ ^ 2 * (5 * K_log))
  set A2 : ℝ := Real.sqrt 80 * (Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4))
  have hnn1 : 0 ≤ A1 * x ^ (2 * η / 3) * (N ^ 2 / Q) *
      ((1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
        ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
         (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
         ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
         (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))) := by
    dsimp only [A1]; positivity
  have hnn2 : 0 ≤ A2 * x ^ (2 * η / 3) * (N ^ 2 / Q) * Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) := by
    dsimp only [A2]; positivity
  linarith only [hsum, hnn1, hnn2, show
    (Real.sqrt 80 * (Real.sqrt (36 * 24) * K_τ ^ 2 * (5 * K_log) +
      Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4))) *
      x ^ (2 * η / 3) * (N ^ 2 / Q) *
      (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
       (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
         ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
          (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
          ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
          (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))) =
    (A1 + A2) * x ^ (2 * η / 3) * (N ^ 2 / Q) *
      (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
       (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
         ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
          (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
          ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
          (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))) by
    dsimp only [A1, A2]; ring]







end PropFouvryExp
end Conjectures.Goldbach.Maynard11over21
