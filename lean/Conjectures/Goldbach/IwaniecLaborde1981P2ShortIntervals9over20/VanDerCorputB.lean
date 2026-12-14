import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorputA

open Finset BigOperators

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Derivatives and B-process estimates for `2 √(c k) - α k` -/

private lemma sqrt_phase_derivs (c α : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
    let f1 : ℝ → ℝ := fun x => Real.sqrt c * x ^ (-(1 : ℝ) / 2) - α
    let f2 : ℝ → ℝ := fun x => -(1 / 2) * Real.sqrt c * x ^ (-(3 : ℝ) / 2)
    let f3 : ℝ → ℝ := fun x => (3 / 4) * Real.sqrt c * x ^ (-(5 : ℝ) / 2)
    let f4 : ℝ → ℝ := fun x => -(15 / 8) * Real.sqrt c * x ^ (-(7 : ℝ) / 2)
    HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧
    HasDerivAt f2 (f3 t) t ∧ HasDerivAt f3 (f4 t) t := by
  intro f f1 f2 f3 f4
  have hfeq : ∀ᶠ x in nhds t, f x = 2 * Real.sqrt c * x ^ ((1 : ℝ) / 2) - α * x := by
    filter_upwards [eventually_gt_nhds ht] with x _
    simp only [f, Real.sqrt_mul hc.le, Real.sqrt_eq_rpow]; ring
  have hd1 : HasDerivAt f (f1 t) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfeq
    have hpow := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')
    have h1 := (hpow.const_mul (2 * Real.sqrt c)).sub ((hasDerivAt_id t).const_mul α)
    convert h1 using 1
    · ext x; simp
    · dsimp only [f1]; norm_num; ring
  have hd2 : HasDerivAt f1 (f2 t) t := by
    have hpow := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')
    have h1 := (hpow.const_mul (Real.sqrt c)).sub (hasDerivAt_const t α)
    convert h1 using 1
    dsimp only [f2]; norm_num; ring
  have hd3 : HasDerivAt f2 (f3 t) t := by
    have hpow := Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl ht.ne')
    have h1 := hpow.const_mul (-(1 / 2) * Real.sqrt c)
    convert h1 using 1
    dsimp only [f3]; norm_num; ring
  have hd4 : HasDerivAt f3 (f4 t) t := by
    have hpow := Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 2) (Or.inl ht.ne')
    have h1 := hpow.const_mul ((3 / 4) * Real.sqrt c)
    convert h1 using 1
    dsimp only [f4]; norm_num; ring
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma hasDerivAt_shift {g : ℝ → ℝ} {v t d : ℝ} (h : HasDerivAt g v (t + d)) :
    HasDerivAt (fun x => g (x + d)) v t := by
  have hc := h.comp t ((hasDerivAt_id t).add_const d)
  rw [mul_one] at hc
  exact hc

/-- `B`-process bound for `∑_{K < k ≤ K₁} e(2 √(c k) - α k)`. -/
private lemma sqrt_phase_B (c α F : ℝ) (K K₁ : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (hlt : K < K₁) (hle : K₁ ≤ 2 * K) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
      150 * (F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) +
        (K : ℝ) ^ ((1 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hFpos : 0 < F := by rw [hF]; positivity
  have hsqc : Real.sqrt c = F * Real.sqrt (K : ℝ) := by
    rw [hF]; field_simp [(Real.sqrt_pos.mpr hKpos).ne']
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
  let f1 : ℝ → ℝ := fun x => Real.sqrt c * x ^ (-(1 : ℝ) / 2) - α
  let f2 : ℝ → ℝ := fun x => -(1 / 2) * Real.sqrt c * x ^ (-(3 : ℝ) / 2)
  let lam₂ : ℝ := (1 / 6) * F / (K : ℝ)
  have hlam : 0 < lam₂ := by positivity
  have hcont2 : ContinuousOn f2 (Set.Icc (K : ℝ) (K₁ : ℝ)) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hKpos ht.1).ne')
  have hbd2 : ∀ t ∈ Set.Icc (K : ℝ) (K₁ : ℝ), lam₂ ≤ |f2 t| ∧ |f2 t| ≤ 3 * lam₂ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hKpos ht.1
    have ht2K : t ≤ 2 * (K : ℝ) := ht.2.trans (by exact_mod_cast hle)
    have habs : |f2 t| = (1 / 2) * (F * (K : ℝ) ^ ((1 : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2) := by
      dsimp only [f2]
      rw [hsqc, Real.sqrt_eq_rpow, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    rw [habs]
    have hlo_pow : (2 * (K : ℝ)) ^ (-(3 : ℝ) / 2) ≤ t ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos htpos ht2K (by norm_num)
    have hhi_pow : t ^ (-(3 : ℝ) / 2) ≤ (K : ℝ) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hKpos ht.1 (by norm_num)
    have h2pow : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 : ℝ) / 2)]
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by positivity) h1
    have hKmul : (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) = (K : ℝ)⁻¹ := by
      rw [← Real.rpow_add hKpos, show (1 : ℝ) / 2 + -(3 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
    constructor
    · dsimp only [lam₂]
      calc (1 / 6) * F / (K : ℝ) = (1 / 2) * F * (1 / 3) * (K : ℝ)⁻¹ := by ring
        _ ≤ (1 / 2) * F * ((2 : ℝ) ^ (-(3 : ℝ) / 2)) * (K : ℝ)⁻¹ := by gcongr
        _ = (1 / 2) * (F * (K : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (K : ℝ)) ^ (-(3 : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) hKpos.le, ← hKmul]; ring
        _ ≤ (1 / 2) * (F * (K : ℝ) ^ ((1 : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2) := by gcongr
    · dsimp only [lam₂]
      calc (1 / 2) * (F * (K : ℝ) ^ ((1 : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2)
          ≤ (1 / 2) * (F * (K : ℝ) ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ (-(3 : ℝ) / 2) := by gcongr
        _ = (1 / 2) * F * (K : ℝ)⁻¹ := by rw [mul_assoc, mul_assoc, hKmul]; ring
        _ = 3 * ((1 / 6) * F / (K : ℝ)) := by ring
  have hvdc := vdc_second_deriv f f1 f2 K K₁ hlt lam₂ 3 hlam (by norm_num)
    (fun t ht => (sqrt_phase_derivs c α hc (lt_of_lt_of_le hKpos ht.1)).1)
    (fun t ht => (sqrt_phase_derivs c α hc (lt_of_lt_of_le hKpos ht.1)).2.1)
    hcont2 (fun t ht => (hbd2 t ht).1) (fun t ht => (hbd2 t ht).2)
  have hdiff : (K₁ : ℝ) - (K : ℝ) ≤ (K : ℝ) := by
    have : (K₁ : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hle
    linarith
  have hsq_lam : Real.sqrt lam₂ ≤ F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp only [lam₂]
    have h1 : (1 / 6) * F / (K : ℝ) ≤ F / (K : ℝ) := by
      rw [mul_div_assoc]
      have : 0 ≤ F / (K : ℝ) := by positivity
      linarith
    calc Real.sqrt ((1 / 6) * F / (K : ℝ)) ≤ Real.sqrt (F / (K : ℝ)) := Real.sqrt_le_sqrt h1
      _ = F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_div hFpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, div_eq_mul_inv,
            ← Real.rpow_neg hKpos.le, neg_div]
  have hinv_lam : 1 / Real.sqrt lam₂ ≤ (5 / 2) * ((K : ℝ) ^ ((1 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2)) := by
    dsimp only [lam₂]
    have h1 : 1 / Real.sqrt ((1 / 6) * F / (K : ℝ)) =
        Real.sqrt 6 * ((K : ℝ) ^ ((1 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2)) := by
      rw [one_div, ← Real.sqrt_inv, show ((1 / 6) * F / (K : ℝ))⁻¹ = 6 * ((K : ℝ) / F) by
        field_simp [hFpos.ne', hKpos.ne'], Real.sqrt_mul (by norm_num),
        Real.sqrt_div hKpos.le]
      congr 1
      rw [Real.sqrt_eq_rpow (K : ℝ), Real.sqrt_eq_rpow F, div_eq_mul_inv,
        ← Real.rpow_neg hFpos.le, neg_div]
    rw [h1]
    have hsq6 : Real.sqrt 6 ≤ 5 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    gcongr
  have hterm1 : ((K₁ : ℝ) - (K : ℝ)) * Real.sqrt lam₂ ≤ F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
    calc ((K₁ : ℝ) - (K : ℝ)) * Real.sqrt lam₂
        ≤ (K : ℝ) * (F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul hdiff hsq_lam (Real.sqrt_nonneg _) hKpos.le
      _ = F ^ ((1 : ℝ) / 2) * ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hKpos]; norm_num
  have h1 : 0 ≤ F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have h2 : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) := by positivity
  change ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ≤ _
  linarith

/-- `B`-process bound on 1st-differenced sum `∑_{K < k ≤ K₁ - q₁} e(f(k + q₁) - f(k))`. -/
private lemma sqrt_phase_diff1_B (c α F : ℝ) (K K₁ q₁ : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (hle : K₁ ≤ 2 * K) (hq₁ : 1 ≤ q₁) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ)) :
    let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
    ‖∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ))‖ ≤
      360 * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
        (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2)) := by
  intro f
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hFpos : 0 < F := by rw [hF]; positivity
  have hqpos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  by_cases hlt : K < K₁ - q₁
  · have hsqc : Real.sqrt c = F * Real.sqrt (K : ℝ) := by
      rw [hF]; field_simp [(Real.sqrt_pos.mpr hKpos).ne']
    let f1 : ℝ → ℝ := fun x => Real.sqrt c * x ^ (-(1 : ℝ) / 2) - α
    let f2 : ℝ → ℝ := fun x => -(1 / 2) * Real.sqrt c * x ^ (-(3 : ℝ) / 2)
    let f3 : ℝ → ℝ := fun x => (3 / 4) * Real.sqrt c * x ^ (-(5 : ℝ) / 2)
    let g : ℝ → ℝ := fun x => f (x + (q₁ : ℝ)) - f x
    let g1 : ℝ → ℝ := fun x => f1 (x + (q₁ : ℝ)) - f1 x
    let g2 : ℝ → ℝ := fun x => f2 (x + (q₁ : ℝ)) - f2 x
    let lam₂ : ℝ := (1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2
    have hlam : 0 < lam₂ := by positivity
    have hshift : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ : ℕ) : ℝ), 0 < t ∧ t + (q₁ : ℝ) ≤ 2 * (K : ℝ) := by
      intro t ht
      have h1 : ((K₁ - q₁ : ℕ) : ℝ) + (q₁ : ℝ) ≤ 2 * (K : ℝ) := by
        exact_mod_cast (show K₁ - q₁ + q₁ ≤ 2 * K by omega)
      exact ⟨lt_of_lt_of_le hKpos ht.1, by linarith [ht.2]⟩
    have hg1 : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ : ℕ) : ℝ), HasDerivAt g (g1 t) t := by
      intro t ht
      have hpos := (hshift t ht).1
      exact (hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₁ : ℝ))).1).sub
        (sqrt_phase_derivs c α hc hpos).1
    have hg2 : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ : ℕ) : ℝ), HasDerivAt g1 (g2 t) t := by
      intro t ht
      have hpos := (hshift t ht).1
      exact (hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₁ : ℝ))).2.1).sub
        (sqrt_phase_derivs c α hc hpos).2.1
    have hcont2 : ContinuousOn g2 (Set.Icc (K : ℝ) ((K₁ - q₁ : ℕ) : ℝ)) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun t ht =>
            Or.inl (by linarith [(hshift t ht).1]))
      · exact ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hshift t ht).1.ne')
    have hbd2 : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ : ℕ) : ℝ), lam₂ ≤ |g2 t| ∧ |g2 t| ≤ 6 * lam₂ := by
      intro t ht
      have ⟨htpos, ht2K⟩ := hshift t ht
      have hf2_cont : ContinuousOn f2 (Set.Icc t (t + (q₁ : ℝ))) := fun s hs =>
        (sqrt_phase_derivs c α hc (lt_of_lt_of_le htpos hs.1)).2.2.1.continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f2 f3 (by linarith : t < t + (q₁ : ℝ))
        hf2_cont (fun s hs => (sqrt_phase_derivs c α hc (lt_of_lt_of_le htpos hs.1.le)).2.2.1)
      have hg2_eq : g2 t = (q₁ : ℝ) * f3 ξ := by
        have h1 : f3 ξ = (f2 (t + (q₁ : ℝ)) - f2 t) / (q₁ : ℝ) := by
          simpa [add_sub_cancel_left] using hslope
        change f2 (t + (q₁ : ℝ)) - f2 t = _
        rw [h1]; field_simp [hqpos.ne']
      rw [hg2_eq]
      have hξ_lo : (K : ℝ) ≤ ξ := le_trans ht.1 hξ.1.le
      have hξ_hi : ξ ≤ 2 * (K : ℝ) := le_trans hξ.2.le ht2K
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hKpos hξ_lo
      rw [abs_of_pos (by dsimp only [f3]; positivity : 0 < (q₁ : ℝ) * f3 ξ)]
      have hlo_pow : (2 * (K : ℝ)) ^ (-(5 : ℝ) / 2) ≤ ξ ^ (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ_hi (by norm_num)
      have hhi_pow : ξ ^ (-(5 : ℝ) / 2) ≤ (K : ℝ) ^ (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hKpos hξ_lo (by norm_num)
      have h2pow : (1 / 6 : ℝ) ≤ (2 : ℝ) ^ (-(5 : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 6 := by
          have hsq : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((5 : ℝ) / 2)]
        rw [show (-(5 : ℝ) / 2) = -((5 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (by positivity) h1
      have hKmul : (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(5 : ℝ) / 2) = ((K : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_add hKpos, show (1 : ℝ) / 2 + -(5 : ℝ) / 2 = -(2 : ℝ) by ring,
          Real.rpow_neg hKpos.le, Real.rpow_two]
      have hf3_eq : (q₁ : ℝ) * f3 ξ =
          (3 / 4) * (q₁ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ ^ (-(5 : ℝ) / 2) := by
        dsimp only [f3]; rw [hsqc, Real.sqrt_eq_rpow]; ring
      rw [hf3_eq]
      constructor
      · dsimp only [lam₂]
        calc (1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2
            = (3 / 4) * (q₁ : ℝ) * F * (1 / 6) * ((K : ℝ) ^ 2)⁻¹ := by ring
          _ ≤ (3 / 4) * (q₁ : ℝ) * F * ((2 : ℝ) ^ (-(5 : ℝ) / 2)) * ((K : ℝ) ^ 2)⁻¹ := by gcongr
          _ = (3 / 4) * (q₁ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * (2 * (K : ℝ)) ^ (-(5 : ℝ) / 2) := by
              rw [Real.mul_rpow (by norm_num) hKpos.le, ← hKmul]; ring
          _ ≤ (3 / 4) * (q₁ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ ^ (-(5 : ℝ) / 2) := by gcongr
      · dsimp only [lam₂]
        calc (3 / 4) * (q₁ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ ^ (-(5 : ℝ) / 2)
            ≤ (3 / 4) * (q₁ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(5 : ℝ) / 2) := by gcongr
          _ = (3 / 4) * (q₁ : ℝ) * F * ((K : ℝ) ^ 2)⁻¹ := by rw [mul_assoc, mul_assoc, hKmul]; ring
          _ = 6 * ((1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2) := by ring
    have hvdc := vdc_second_deriv g g1 g2 K (K₁ - q₁) hlt lam₂ 6 hlam (by norm_num)
      hg1 hg2 hcont2 (fun t ht => (hbd2 t ht).1) (fun t ht => (hbd2 t ht).2)
    have hsum_eq : ∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ)) =
        ∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (g (k : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by simp [g, Nat.cast_add]
    rw [hsum_eq]
    have hdiff : ((K₁ - q₁ : ℕ) : ℝ) - (K : ℝ) ≤ (K : ℝ) := by
      have h1 : ((K₁ - q₁ : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show K₁ - q₁ ≤ 2 * K by omega)
      linarith
    have hsq_lam : Real.sqrt lam₂ ≤ (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) / (K : ℝ) := by
      dsimp only [lam₂]
      have h1 : (1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2 ≤ (q₁ : ℝ) * F / (K : ℝ) ^ 2 := by
        rw [show (1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2 = (1 / 8) * ((q₁ : ℝ) * F / (K : ℝ) ^ 2) by ring]
        have : 0 ≤ (q₁ : ℝ) * F / (K : ℝ) ^ 2 := by positivity
        linarith
      calc Real.sqrt ((1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2)
          ≤ Real.sqrt ((q₁ : ℝ) * F / (K : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) / (K : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hqpos.le, Real.sqrt_sq hKpos.le,
              Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hinv_lam : 1 / Real.sqrt lam₂ ≤ 3 * ((K : ℝ) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2)) := by
      dsimp only [lam₂]
      have h1 : 1 / Real.sqrt ((1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2) =
          Real.sqrt 8 * ((K : ℝ) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [one_div, ← Real.sqrt_inv, show ((1 / 8) * (q₁ : ℝ) * F / (K : ℝ) ^ 2)⁻¹ =
          8 * ((K : ℝ) ^ 2 / (F * (q₁ : ℝ))) by field_simp [hFpos.ne', hKpos.ne', hqpos.ne'],
          Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity), Real.sqrt_sq hKpos.le,
          Real.sqrt_mul hFpos.le]
        congr 1
        rw [Real.sqrt_eq_rpow F, Real.sqrt_eq_rpow (q₁ : ℝ), div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg hFpos.le, ← Real.rpow_neg hqpos.le, neg_div]
        ring
      rw [h1]
      have hsq8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      gcongr
    have hterm1 : (((K₁ - q₁ : ℕ) : ℝ) - (K : ℝ)) * Real.sqrt lam₂ ≤
        (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) := by
      calc (((K₁ - q₁ : ℕ) : ℝ) - (K : ℝ)) * Real.sqrt lam₂
          ≤ (K : ℝ) * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) / (K : ℝ)) :=
            mul_le_mul hdiff hsq_lam (Real.sqrt_nonneg _) hKpos.le
        _ = (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) := by field_simp [hKpos.ne']
    have h1 : 0 ≤ (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) := by positivity
    have h2 : 0 ≤ (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity

private lemma sqrt_phase_diff2_g2_bd (c α F : ℝ) (K q₁ q₂ : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ))
    {t : ℝ} (ht1 : (K : ℝ) ≤ t) (ht2 : t + (q₂ : ℝ) + (q₁ : ℝ) ≤ 2 * (K : ℝ)) :
    let f2 : ℝ → ℝ := fun x => -(1 / 2) * Real.sqrt c * x ^ (-(3 : ℝ) / 2)
    let g2 : ℝ → ℝ := fun x => (f2 (x + (q₂ : ℝ) + (q₁ : ℝ)) - f2 (x + (q₂ : ℝ))) -
        (f2 (x + (q₁ : ℝ)) - f2 x)
    let lam₂ : ℝ := (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3
    lam₂ ≤ |g2 t| ∧ |g2 t| ≤ 14 * lam₂ := by
  intro f2 g2 lam₂
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hFpos : 0 < F := by rw [hF]; positivity
  have hq1pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq2pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have htpos : 0 < t := lt_of_lt_of_le hKpos ht1
  have hsqc : Real.sqrt c = F * Real.sqrt (K : ℝ) := by
    rw [hF]; field_simp [(Real.sqrt_pos.mpr hKpos).ne']
  let f3 : ℝ → ℝ := fun x => (3 / 4) * Real.sqrt c * x ^ (-(5 : ℝ) / 2)
  let f4 : ℝ → ℝ := fun x => -(15 / 8) * Real.sqrt c * x ^ (-(7 : ℝ) / 2)
  let hfn : ℝ → ℝ := fun x => f2 (x + (q₁ : ℝ)) - f2 x
  let hfn' : ℝ → ℝ := fun x => f3 (x + (q₁ : ℝ)) - f3 x
  have hh_deriv : ∀ s ∈ Set.Icc t (t + (q₂ : ℝ)), HasDerivAt hfn (hfn' s) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le htpos hs.1
    exact (hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < s + (q₁ : ℝ))).2.2.1).sub
      (sqrt_phase_derivs c α hc hspos).2.2.1
  have hh_cont : ContinuousOn hfn (Set.Icc t (t + (q₂ : ℝ))) :=
    fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope hfn hfn' (by linarith : t < t + (q₂ : ℝ))
    hh_cont (fun s hs => hh_deriv s ⟨hs.1.le, hs.2.le⟩)
  have hξ1_pos : 0 < ξ₁ := lt_of_lt_of_le htpos hξ₁.1.le
  have hf3_cont : ContinuousOn f3 (Set.Icc ξ₁ (ξ₁ + (q₁ : ℝ))) := fun s hs =>
    (sqrt_phase_derivs c α hc (lt_of_lt_of_le hξ1_pos hs.1)).2.2.2.continuousAt.continuousWithinAt
  obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope f3 f4 (by linarith : ξ₁ < ξ₁ + (q₁ : ℝ))
    hf3_cont (fun s hs => (sqrt_phase_derivs c α hc (lt_of_lt_of_le hξ1_pos hs.1.le)).2.2.2)
  have hg2_eq : g2 t = (q₁ : ℝ) * (q₂ : ℝ) * f4 ξ₂ := by
    have h1 : hfn' ξ₁ = (hfn (t + (q₂ : ℝ)) - hfn t) / (q₂ : ℝ) := by
      simpa [add_sub_cancel_left] using hslope1
    have h2 : f4 ξ₂ = (f3 (ξ₁ + (q₁ : ℝ)) - f3 ξ₁) / (q₁ : ℝ) := by
      simpa [add_sub_cancel_left] using hslope2
    have h3 : hfn (t + (q₂ : ℝ)) - hfn t = (q₂ : ℝ) * hfn' ξ₁ := by
      rw [h1]; field_simp [hq2pos.ne']
    have h4 : hfn' ξ₁ = (q₁ : ℝ) * f4 ξ₂ := by
      change f3 (ξ₁ + (q₁ : ℝ)) - f3 ξ₁ = _; rw [h2]; field_simp [hq1pos.ne']
    change hfn (t + (q₂ : ℝ)) - hfn t = _
    rw [h3, h4]; ring
  rw [hg2_eq]
  have hξ2_lo : (K : ℝ) ≤ ξ₂ := le_trans ht1 (le_trans hξ₁.1.le hξ₂.1.le)
  have hξ2_hi : ξ₂ ≤ 2 * (K : ℝ) := by linarith [hξ₁.2, hξ₂.2]
  have hξ2_pos : 0 < ξ₂ := lt_of_lt_of_le hKpos hξ2_lo
  have habs : |(q₁ : ℝ) * (q₂ : ℝ) * f4 ξ₂| =
      (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ₂ ^ (-(7 : ℝ) / 2) := by
    have hneg : (q₁ : ℝ) * (q₂ : ℝ) * f4 ξ₂ < 0 := by
      dsimp only [f4]
      have h1 : 0 < (15 / 8 : ℝ) * Real.sqrt c * ξ₂ ^ (-(7 : ℝ) / 2) := by positivity
      nlinarith [mul_pos hq1pos hq2pos]
    rw [abs_of_neg hneg]; dsimp only [f4]; rw [hsqc, Real.sqrt_eq_rpow]; ring
  rw [habs]
  have hlo_pow : (2 * (K : ℝ)) ^ (-(7 : ℝ) / 2) ≤ ξ₂ ^ (-(7 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hξ2_pos hξ2_hi (by norm_num)
  have hhi_pow : ξ₂ ^ (-(7 : ℝ) / 2) ≤ (K : ℝ) ^ (-(7 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hKpos hξ2_lo (by norm_num)
  have h2pow : (1 / 12 : ℝ) ≤ (2 : ℝ) ^ (-(7 : ℝ) / 2) := by
    have h1 : (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ 12 := by
      have hsq : ((2 : ℝ) ^ ((7 : ℝ) / 2)) ^ 2 = 128 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((7 : ℝ) / 2)]
    rw [show (-(7 : ℝ) / 2) = -((7 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by positivity) h1
  have hKmul : (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(7 : ℝ) / 2) = ((K : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_add hKpos, show (1 : ℝ) / 2 + -(7 : ℝ) / 2 = -(3 : ℝ) by ring,
      Real.rpow_neg hKpos.le, show (K : ℝ) ^ (3 : ℝ) = (K : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (K : ℝ) 3]
  constructor
  · dsimp only [lam₂]
    calc (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3
        ≤ (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (1 / 12) * ((K : ℝ) ^ 3)⁻¹ := by
          have hnn : 0 ≤ (q₁ : ℝ) * (q₂ : ℝ) * F * ((K : ℝ) ^ 3)⁻¹ := by positivity
          rw [show (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 =
            (1 / 7) * ((q₁ : ℝ) * (q₂ : ℝ) * F * ((K : ℝ) ^ 3)⁻¹) by ring,
            show (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (1 / 12) * ((K : ℝ) ^ 3)⁻¹ =
            (15 / 96) * ((q₁ : ℝ) * (q₂ : ℝ) * F * ((K : ℝ) ^ 3)⁻¹) by ring]
          linarith
      _ ≤ (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * ((2 : ℝ) ^ (-(7 : ℝ) / 2)) * ((K : ℝ) ^ 3)⁻¹ := by gcongr
      _ = (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) *
            (2 * (K : ℝ)) ^ (-(7 : ℝ) / 2) := by
          rw [Real.mul_rpow (by norm_num) hKpos.le, ← hKmul]; ring
      _ ≤ (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ₂ ^ (-(7 : ℝ) / 2) := by gcongr
  · dsimp only [lam₂]
    calc (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * ξ₂ ^ (-(7 : ℝ) / 2)
        ≤ (15 / 8) * (q₁ : ℝ) * (q₂ : ℝ) * F * (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(7 : ℝ) / 2) := by gcongr
      _ = (15 / 8) * ((q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) := by
          rw [mul_assoc, mul_assoc, hKmul]; ring
      _ ≤ 14 * ((1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) := by
          rw [show 14 * ((1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) =
            2 * ((q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) by ring]
          have : 0 ≤ (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 := by positivity
          linarith

/-- `B`-process bound on 2nd-differenced sum. -/
private lemma sqrt_phase_diff2_B (c α F : ℝ) (K K₁ q₁ q₂ : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (hle : K₁ ≤ 2 * K) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ)) :
    let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
    ‖∑ k ∈ Finset.Ioc K (K₁ - q₁ - q₂),
        eC ((f ((k + q₂ + q₁ : ℕ) : ℝ) - f ((k + q₂ : ℕ) : ℝ)) -
            (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ)))‖ ≤
      800 * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
          F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) +
        (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
          (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (q₂ : ℝ) ^ (-(1 : ℝ) / 2)) := by
  intro f
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hFpos : 0 < F := by rw [hF]; positivity
  have hq1pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq2pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  by_cases hlt : K < K₁ - q₁ - q₂
  · let f1 : ℝ → ℝ := fun x => Real.sqrt c * x ^ (-(1 : ℝ) / 2) - α
    let f2 : ℝ → ℝ := fun x => -(1 / 2) * Real.sqrt c * x ^ (-(3 : ℝ) / 2)
    let g : ℝ → ℝ := fun x => (f (x + (q₂ : ℝ) + (q₁ : ℝ)) - f (x + (q₂ : ℝ))) -
        (f (x + (q₁ : ℝ)) - f x)
    let g1 : ℝ → ℝ := fun x => (f1 (x + (q₂ : ℝ) + (q₁ : ℝ)) - f1 (x + (q₂ : ℝ))) -
        (f1 (x + (q₁ : ℝ)) - f1 x)
    let g2 : ℝ → ℝ := fun x => (f2 (x + (q₂ : ℝ) + (q₁ : ℝ)) - f2 (x + (q₂ : ℝ))) -
        (f2 (x + (q₁ : ℝ)) - f2 x)
    let lam₂ : ℝ := (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3
    have hlam : 0 < lam₂ := by positivity
    have hshift : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ),
        0 < t ∧ t + (q₂ : ℝ) + (q₁ : ℝ) ≤ 2 * (K : ℝ) := by
      intro t ht
      have h1 : ((K₁ - q₁ - q₂ : ℕ) : ℝ) + (q₂ : ℝ) + (q₁ : ℝ) ≤ 2 * (K : ℝ) := by
        exact_mod_cast (show K₁ - q₁ - q₂ + q₂ + q₁ ≤ 2 * K by omega)
      exact ⟨lt_of_lt_of_le hKpos ht.1, by linarith [ht.2]⟩
    have hg1 : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ), HasDerivAt g (g1 t) t := by
      intro t ht
      have hpos := (hshift t ht).1
      have hd12 : HasDerivAt (fun x => f (x + (q₂ : ℝ) + (q₁ : ℝ))) (f1 (t + (q₂ : ℝ) + (q₁ : ℝ))) t := by
        have h := hasDerivAt_shift (d := (q₂ : ℝ) + (q₁ : ℝ))
          (sqrt_phase_derivs c α hc (by linarith : 0 < t + ((q₂ : ℝ) + (q₁ : ℝ)))).1
        simpa only [add_assoc] using h
      exact (hd12.sub (hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₂ : ℝ))).1)).sub
        ((hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₁ : ℝ))).1).sub
          (sqrt_phase_derivs c α hc hpos).1)
    have hg2 : ∀ t ∈ Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ), HasDerivAt g1 (g2 t) t := by
      intro t ht
      have hpos := (hshift t ht).1
      have hd12 : HasDerivAt (fun x => f1 (x + (q₂ : ℝ) + (q₁ : ℝ))) (f2 (t + (q₂ : ℝ) + (q₁ : ℝ))) t := by
        have h := hasDerivAt_shift (d := (q₂ : ℝ) + (q₁ : ℝ))
          (sqrt_phase_derivs c α hc (by linarith : 0 < t + ((q₂ : ℝ) + (q₁ : ℝ)))).2.1
        simpa only [add_assoc] using h
      exact (hd12.sub (hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₂ : ℝ))).2.1)).sub
        ((hasDerivAt_shift (sqrt_phase_derivs c α hc (by linarith : 0 < t + (q₁ : ℝ))).2.1).sub
          (sqrt_phase_derivs c α hc hpos).2.1)
    have hcont2 : ContinuousOn g2 (Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ)) := by
      have hf2c : ∀ d : ℝ, 0 ≤ d →
          ContinuousOn (fun x => f2 (x + d)) (Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ)) :=
        fun d hd => ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun t ht =>
            Or.inl (by linarith [(hshift t ht).1]))
      have h0 : ContinuousOn f2 (Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ)) := by
        simpa using hf2c 0 le_rfl
      have h12 : ContinuousOn (fun x => f2 (x + (q₂ : ℝ) + (q₁ : ℝ)))
          (Set.Icc (K : ℝ) ((K₁ - q₁ - q₂ : ℕ) : ℝ)) := by
        simpa [add_assoc] using hf2c ((q₂ : ℝ) + (q₁ : ℝ)) (by positivity)
      exact (h12.sub (hf2c (q₂ : ℝ) hq2pos.le)).sub ((hf2c (q₁ : ℝ) hq1pos.le).sub h0)
    have hvdc := vdc_second_deriv g g1 g2 K (K₁ - q₁ - q₂) hlt lam₂ 14 hlam (by norm_num)
      hg1 hg2 hcont2
      (fun t ht => (sqrt_phase_diff2_g2_bd c α F K q₁ q₂ hc hK hq₁ hq₂ hF ht.1 (hshift t ht).2).1)
      (fun t ht => (sqrt_phase_diff2_g2_bd c α F K q₁ q₂ hc hK hq₁ hq₂ hF ht.1 (hshift t ht).2).2)
    have hsum_eq :
        ∑ k ∈ Finset.Ioc K (K₁ - q₁ - q₂),
          eC ((f ((k + q₂ + q₁ : ℕ) : ℝ) - f ((k + q₂ : ℕ) : ℝ)) -
              (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ))) =
        ∑ k ∈ Finset.Ioc K (K₁ - q₁ - q₂), eC (g (k : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by simp [g, Nat.cast_add]
    rw [hsum_eq]
    have hdiff : ((K₁ - q₁ - q₂ : ℕ) : ℝ) - (K : ℝ) ≤ (K : ℝ) := by
      have h1 : ((K₁ - q₁ - q₂ : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
        exact_mod_cast (show K₁ - q₁ - q₂ ≤ 2 * K by omega)
      linarith
    have hsq_lam : Real.sqrt lam₂ ≤
        (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
          F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) := by
      dsimp only [lam₂]
      have h1 : (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 ≤
          (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 := by
        rw [show (1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 =
          (1 / 7) * ((q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) by ring]
        have : 0 ≤ (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3 := by positivity
        linarith
      calc Real.sqrt ((1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3)
          ≤ Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) := Real.sqrt_le_sqrt h1
        _ = (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
              F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul hq1pos.le, Real.sqrt_eq_rpow (q₁ : ℝ), Real.sqrt_eq_rpow (q₂ : ℝ),
              Real.sqrt_eq_rpow F, Real.sqrt_eq_rpow ((K : ℝ) ^ 3),
              ← Real.rpow_natCast (K : ℝ) 3, ← Real.rpow_mul hKpos.le,
              show ((3 : ℕ) : ℝ) * (1 / 2) = (3 : ℝ) / 2 by norm_num,
              div_eq_mul_inv, ← Real.rpow_neg hKpos.le, neg_div]
    have hinv_lam : 1 / Real.sqrt lam₂ ≤
        (14 / 5) * ((K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
          (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (q₂ : ℝ) ^ (-(1 : ℝ) / 2)) := by
      dsimp only [lam₂]
      have h1 : 1 / Real.sqrt ((1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3) =
          Real.sqrt 7 * ((K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
            (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (q₂ : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [one_div, ← Real.sqrt_inv, show ((1 / 7) * (q₁ : ℝ) * (q₂ : ℝ) * F / (K : ℝ) ^ 3)⁻¹ =
          7 * ((K : ℝ) ^ 3 / (F * (q₁ : ℝ) * (q₂ : ℝ))) by
            field_simp [hFpos.ne', hKpos.ne', hq1pos.ne', hq2pos.ne'],
          Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul hFpos.le]
        congr 1
        rw [Real.sqrt_eq_rpow ((K : ℝ) ^ 3), Real.sqrt_eq_rpow F,
          Real.sqrt_eq_rpow (q₁ : ℝ), Real.sqrt_eq_rpow (q₂ : ℝ),
          ← Real.rpow_natCast (K : ℝ) 3, ← Real.rpow_mul hKpos.le,
          show ((3 : ℕ) : ℝ) * (1 / 2) = (3 : ℝ) / 2 by norm_num,
          div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hFpos.le,
          ← Real.rpow_neg hq1pos.le, ← Real.rpow_neg hq2pos.le, neg_div]
        ring
      rw [h1]
      have hsq7 : Real.sqrt 7 ≤ 14 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      gcongr
    have hterm1 : (((K₁ - q₁ - q₂ : ℕ) : ℝ) - (K : ℝ)) * Real.sqrt lam₂ ≤
        (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
          F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc (((K₁ - q₁ - q₂ : ℕ) : ℝ) - (K : ℝ)) * Real.sqrt lam₂
          ≤ (K : ℝ) * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
              F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul hdiff hsq_lam (Real.sqrt_nonneg _) hKpos.le
        _ = (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) *
              ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-(3 : ℝ) / 2)) := by
            rw [Real.rpow_one]; ring
        _ = (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
              F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hKpos]; norm_num
    have h1 : 0 ≤ (q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
      F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    have h2 : 0 ≤ (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
      (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (q₂ : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity

/-! ### 2. Factored regimes for `vdc_fourth_deriv_sqrt` -/

private lemma sqrt_add_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
  have h1 : Real.sqrt (x + y + z) ≤ Real.sqrt (x + y) + Real.sqrt z := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 0 ≤ 2 * Real.sqrt (x + y) * Real.sqrt z := by positivity
    nlinarith [Real.sq_sqrt (add_nonneg hx hy), Real.sq_sqrt hz]
  have h2 : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

private lemma div_two_rpow_neg {x p : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ (-p) = x ^ (-p) * (2 : ℝ) ^ p := by
  rw [Real.div_rpow hx (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]

/-- Regime 2 (`AB`-process): `K^(2/3) < F ≤ K^(5/4)` and `100 ≤ K`. -/
private lemma vdc_fourth_regime2 (c α F : ℝ) (K K₁ : ℕ) (hc : 0 < c) (hK : 100 ≤ K)
    (hlt : K < K₁) (hle : K₁ ≤ 2 * K) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ))
    (hFlo : (K : ℝ) ^ ((2 : ℝ) / 3) < F) (hFhi : F ≤ (K : ℝ) ^ ((5 : ℝ) / 4)) :
    ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
      80 * (F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hFpos : 0 < F := lt_trans (by positivity) hFlo
  have hF1 : 1 < F := lt_of_le_of_lt (Real.one_le_rpow hKge1 (by norm_num)) hFlo
  let Qreal : ℝ := (K : ℝ) ^ ((2 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3)
  have hQreal_ge : 2 ≤ Qreal := by
    have hFpow : ((K : ℝ) ^ ((5 : ℝ) / 4)) ^ (-(1 : ℝ) / 3) ≤ F ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hFpos hFhi (by norm_num)
    have hK4 : (2 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (K : ℝ) := by norm_num; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (K : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    calc (2 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 4) := hK4
      _ = (K : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) ^ ((5 : ℝ) / 4)) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_mul hKpos.le, ← Real.rpow_add hKpos]; norm_num
      _ ≤ Qreal := mul_le_mul_of_nonneg_left hFpow (by positivity)
  let Q : ℕ := ⌊Qreal⌋₊
  have hQge2 : 2 ≤ Q := Nat.le_floor hQreal_ge
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_hi : (Q : ℝ) ≤ Qreal := Nat.floor_le (by linarith)
  have hQ_lo : Qreal / 2 ≤ (Q : ℝ) := by
    have h1 := Nat.lt_floor_add_one Qreal; have h2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQge2
    linarith
  have hQ_le_K : (Q : ℝ) ≤ (K : ℝ) := by
    have hFneg : F ^ (-(1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hF1.le (by norm_num)
    have hK23 : (K : ℝ) ^ ((2 : ℝ) / 3) ≤ (K : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
    calc (Q : ℝ) ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3) := hQ_hi
      _ ≤ (K : ℝ) * 1 := mul_le_mul hK23 hFneg (by positivity) hKpos.le
      _ = (K : ℝ) := mul_one _
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
  have hwd := weyl_diff (fun k => f (k : ℝ)) K K₁ Q hlt.le (by omega)
  have hNle : ((K₁ - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show K₁ - K ≤ K by omega)
  have hsum_q : ∑ q ∈ Finset.Ioc 0 (Q - 1),
      ‖∑ k ∈ Finset.Ioc K (K₁ - q), eC (f ((k + q : ℕ) : ℝ) - f (k : ℝ))‖ ≤
      360 * ((Q : ℝ) ^ ((3 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
        2 * (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 2)) := by
    calc _ ≤ ∑ q ∈ Finset.Ioc 0 (Q - 1),
            360 * ((q : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
              (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (q : ℝ) ^ (-(1 : ℝ) / 2)) :=
          Finset.sum_le_sum fun q hq =>
            sqrt_phase_diff1_B c α F K K₁ q hc (by omega) hle
              (by simp only [Finset.mem_Ioc] at hq; omega) hF
      _ = 360 * ((∑ q ∈ Finset.Ioc 0 (Q - 1), (q : ℝ) ^ ((1 : ℝ) / 2)) * F ^ ((1 : ℝ) / 2) +
            (K : ℝ) * F ^ (-(1 : ℝ) / 2) * ∑ q ∈ Finset.Ioc 0 (Q - 1), (q : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 360 * ((Q : ℝ) ^ ((3 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
            2 * (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 2)) := by
          have h1 : ∑ q ∈ Finset.Ioc 0 (Q - 1), (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q : ℝ) ^ ((3 : ℝ) / 2) := by
            calc _ ≤ ∑ _q ∈ Finset.Ioc 0 (Q - 1), (Q : ℝ) ^ ((1 : ℝ) / 2) :=
                  Finset.sum_le_sum fun q hq => Real.rpow_le_rpow (by positivity)
                    (by exact_mod_cast (show q ≤ Q by simp only [Finset.mem_Ioc] at hq; omega))
                    (by norm_num)
              _ = ((Q - 1 : ℕ) : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
              _ ≤ (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [Real.rpow_one]; gcongr; exact_mod_cast Nat.sub_le Q 1
              _ = (Q : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hQpos]; norm_num
          have h2 : ∑ q ∈ Finset.Ioc 0 (Q - 1), (q : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Q : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsub : Finset.Ioc 0 (Q - 1) ⊆ Finset.Ioc 0 Q := Finset.Ioc_subset_Ioc_right (Nat.sub_le Q 1)
            calc _ ≤ ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) ^ (-(1 : ℝ) / 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ ≤ (1 / (1 - (1 / 2 : ℝ))) * (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
                  simpa [neg_div] using sum_Ioc_rpow_neg_le (α := (1 : ℝ) / 2) (by norm_num) (by norm_num) Q
              _ = 2 * (Q : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
          have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ F ^ ((1 : ℝ) / 2) by positivity)
          have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (K : ℝ) * F ^ (-(1 : ℝ) / 2) by positivity)
          linarith
  let T : ℝ := (K : ℝ) ^ ((4 : ℝ) / 3) * F ^ ((1 : ℝ) / 3)
  have hS2 : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ^ 2 ≤ 6000 * T := by
    have hfac : (((K₁ - K : ℕ) : ℝ) + (Q : ℝ)) / (Q : ℝ) ≤ 2 * (K : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hQpos.le
    have hstep : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ^ 2 ≤
        2 * ((K : ℝ) ^ 2 / (Q : ℝ)) +
        1440 * ((K : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2)) +
        2880 * ((K : ℝ) ^ 2 * F ^ (-(1 : ℝ) / 2) * (Q : ℝ) ^ (-(1 : ℝ) / 2)) := by
      have hq1 : (Q : ℝ) ^ ((3 : ℝ) / 2) / (Q : ℝ) = (Q : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQpos]; norm_num
      have hq2 : (Q : ℝ) ^ ((1 : ℝ) / 2) / (Q : ℝ) = (Q : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQpos]; norm_num
      calc _ ≤ (2 * (K : ℝ) / (Q : ℝ)) * ((K : ℝ) + 2 * (360 * ((Q : ℝ) ^ ((3 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
              2 * (K : ℝ) * F ^ (-(1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 2)))) :=
            hwd.trans (mul_le_mul hfac (by linarith) (by positivity) (by positivity))
        _ = 2 * ((K : ℝ) ^ 2 / (Q : ℝ)) +
            1440 * ((K : ℝ) * ((Q : ℝ) ^ ((3 : ℝ) / 2) / (Q : ℝ)) * F ^ ((1 : ℝ) / 2)) +
            2880 * ((K : ℝ) ^ 2 * F ^ (-(1 : ℝ) / 2) * ((Q : ℝ) ^ ((1 : ℝ) / 2) / (Q : ℝ))) := by ring
        _ = _ := by rw [hq1, hq2]
    have ht1 : (K : ℝ) ^ 2 / (Q : ℝ) ≤ 2 * T := by
      calc (K : ℝ) ^ 2 / (Q : ℝ) ≤ (K : ℝ) ^ 2 / (Qreal / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo
        _ = 2 * T := by
            dsimp only [Qreal, T]
            rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv,
              ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_neg hKpos.le, ← Real.rpow_neg hFpos.le]
            have h1 : (K : ℝ) ^ (2 : ℝ) * (K : ℝ) ^ (-((2 : ℝ) / 3)) = (K : ℝ) ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_add hKpos]; norm_num
            have h2 : F ^ (-(-(1 : ℝ) / 3)) = F ^ ((1 : ℝ) / 3) := by norm_num
            rw [h2]; linear_combination 2 * F ^ ((1 : ℝ) / 3) * h1
    have ht2 : (K : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) ≤ T := by
      have hQ12 := Real.rpow_le_rpow hQpos.le hQ_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc _ ≤ (K : ℝ) * Qreal ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) := by gcongr
        _ = T := by
            dsimp only [Qreal, T]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le]
            have h1 : (K : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3 * (1 / 2)) = (K : ℝ) ^ ((4 : ℝ) / 3) := by
              conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
              rw [← Real.rpow_add hKpos]; norm_num
            have h2 : F ^ (-(1 : ℝ) / 3 * (1 / 2)) * F ^ ((1 : ℝ) / 2) = F ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_add hFpos]; norm_num
            calc (K : ℝ) * ((K : ℝ) ^ ((2 : ℝ) / 3 * (1 / 2)) * F ^ (-(1 : ℝ) / 3 * (1 / 2))) *
                  F ^ ((1 : ℝ) / 2)
                = ((K : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3 * (1 / 2))) *
                  (F ^ (-(1 : ℝ) / 3 * (1 / 2)) * F ^ ((1 : ℝ) / 2)) := by ring
              _ = _ := by rw [h1, h2]
    have ht3 : (K : ℝ) ^ 2 * F ^ (-(1 : ℝ) / 2) * (Q : ℝ) ^ (-(1 : ℝ) / 2) ≤ (3 / 2) * T := by
      have hQ12 := Real.rpow_le_rpow_of_nonpos (by positivity) hQ_lo (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      have hK13_le : (K : ℝ) ^ ((1 : ℝ) / 3) ≤ F ^ ((2 : ℝ) / 3) := by
        have hK12 : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ F :=
          le_trans (Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num)) hFlo.le
        calc (K : ℝ) ^ ((1 : ℝ) / 3) = ((K : ℝ) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_mul hKpos.le]; norm_num
          _ ≤ F ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hK12 (by norm_num)
      calc _ ≤ (K : ℝ) ^ 2 * F ^ (-(1 : ℝ) / 2) * (Qreal / 2) ^ (-(1 : ℝ) / 2) := by gcongr
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((K : ℝ) ^ ((5 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3)) := by
            rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
              div_two_rpow_neg (by dsimp only [Qreal]; positivity)]
            dsimp only [Qreal]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le, ← Real.rpow_natCast (K : ℝ) 2]
            have h1 : (K : ℝ) ^ ((2 : ℕ) : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3 * -((1 : ℝ) / 2)) =
                (K : ℝ) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_add hKpos]; norm_num
            have h2 : F ^ (-((1 : ℝ) / 2)) * F ^ (-(1 : ℝ) / 3 * -((1 : ℝ) / 2)) =
                F ^ (-(1 : ℝ) / 3) := by rw [← Real.rpow_add hFpos]; norm_num
            calc (K : ℝ) ^ ((2 : ℕ) : ℝ) * F ^ (-((1 : ℝ) / 2)) *
                  ((K : ℝ) ^ ((2 : ℝ) / 3 * -((1 : ℝ) / 2)) * F ^ (-(1 : ℝ) / 3 * -((1 : ℝ) / 2)) *
                    (2 : ℝ) ^ ((1 : ℝ) / 2))
                = (2 : ℝ) ^ ((1 : ℝ) / 2) *
                  (((K : ℝ) ^ ((2 : ℕ) : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3 * -((1 : ℝ) / 2))) *
                    (F ^ (-((1 : ℝ) / 2)) * F ^ (-(1 : ℝ) / 3 * -((1 : ℝ) / 2)))) := by ring
              _ = _ := by rw [h1, h2]
        _ ≤ (3 / 2) * T := by
            have hKT : (K : ℝ) ^ ((5 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3) ≤ T := by
              dsimp only [T]
              calc (K : ℝ) ^ ((5 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3)
                  = (K : ℝ) ^ ((4 : ℝ) / 3) * ((K : ℝ) ^ ((1 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3)) := by
                    rw [← mul_assoc, ← Real.rpow_add hKpos]; norm_num
                _ ≤ (K : ℝ) ^ ((4 : ℝ) / 3) * (F ^ ((2 : ℝ) / 3) * F ^ (-(1 : ℝ) / 3)) := by gcongr
                _ = (K : ℝ) ^ ((4 : ℝ) / 3) * F ^ ((1 : ℝ) / 3) := by
                    rw [← Real.rpow_add hFpos]; norm_num
            exact mul_le_mul h2pow hKT (by positivity) (by norm_num)
    have hTpos : 0 ≤ T := by positivity
    linarith
  have hsqrtT : Real.sqrt T ≤ F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
    have hTeq : Real.sqrt T = F ^ ((1 : ℝ) / 6) * (K : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [T]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le]; norm_num; ring
    rw [hTeq]
    have hFpow : F ^ ((2 : ℝ) / 21) ≤ (K : ℝ) ^ ((5 : ℝ) / 42) := by
      calc F ^ ((2 : ℝ) / 21) ≤ ((K : ℝ) ^ ((5 : ℝ) / 4)) ^ ((2 : ℝ) / 21) :=
            Real.rpow_le_rpow hFpos.le hFhi (by norm_num)
        _ = (K : ℝ) ^ ((5 : ℝ) / 42) := by rw [← Real.rpow_mul hKpos.le]; norm_num
    calc F ^ ((1 : ℝ) / 6) * (K : ℝ) ^ ((2 : ℝ) / 3)
        = F ^ ((1 : ℝ) / 14) * (F ^ ((2 : ℝ) / 21) * (K : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [← mul_assoc, ← Real.rpow_add hFpos]; norm_num
      _ ≤ F ^ ((1 : ℝ) / 14) * ((K : ℝ) ^ ((5 : ℝ) / 42) * (K : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
      _ = F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
          rw [← Real.rpow_add hKpos]; norm_num
  have hsq_final : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ≤ 80 * Real.sqrt T := by
    have h1 := Real.sqrt_le_sqrt hS2
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num)] at h1
    have hsq6000 : Real.sqrt 6000 ≤ 80 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right hsq6000 (Real.sqrt_nonneg _))
  change ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ≤ _
  linarith

/-- Inner `Q₂`-differencing step for Regime 3 (`A^2 B`). -/
private lemma vdc_fourth_regime3_inner (c α F : ℝ) (K K₁ q₁ Q₂ : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (hle : K₁ ≤ 2 * K) (hq₁ : 1 ≤ q₁) (hQ₂ : 1 ≤ Q₂) (hQ₂K : (Q₂ : ℝ) ≤ (K : ℝ))
    (hF : F = Real.sqrt c / Real.sqrt (K : ℝ)) :
    let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
    ‖∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ))‖ ≤
      2 * (K : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) +
      60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (q₁ : ℝ) ^ ((1 : ℝ) / 4) *
        (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) +
      80 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
        (q₁ : ℝ) ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4) := by
  intro f
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hFpos : 0 < F := by rw [hF]; positivity
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hQ₂pos : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast hQ₂
  by_cases hlt1 : K < K₁ - q₁
  · have hwd2 := weyl_diff (fun k => f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ)) K (K₁ - q₁) Q₂ hlt1.le hQ₂
    have hN1le : ((K₁ - q₁ - K : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show K₁ - q₁ - K ≤ K by omega)
    have hsum_q2 : ∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1),
        ‖∑ k ∈ Finset.Ioc K (K₁ - q₁ - q₂),
          eC ((f ((k + q₂ + q₁ : ℕ) : ℝ) - f ((k + q₂ : ℕ) : ℝ)) -
              (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ)))‖ ≤
        800 * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * (Q₂ : ℝ) ^ ((3 : ℝ) / 2) *
            F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) +
          2 * (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
            (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (Q₂ : ℝ) ^ ((1 : ℝ) / 2)) := by
      calc _ ≤ ∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1),
              800 * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * (q₂ : ℝ) ^ ((1 : ℝ) / 2) *
                  F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) +
                (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
                  (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (q₂ : ℝ) ^ (-(1 : ℝ) / 2)) :=
            Finset.sum_le_sum fun q₂ hq₂ =>
              sqrt_phase_diff2_B c α F K K₁ q₁ q₂ hc hK hle hq₁
                (by simp only [Finset.mem_Ioc] at hq₂; omega) hF
        _ = 800 * (((q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2)) *
              (∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1), (q₂ : ℝ) ^ ((1 : ℝ) / 2)) +
              ((K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2)) *
              (∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1), (q₂ : ℝ) ^ (-(1 : ℝ) / 2))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; congr 1
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · rw [Finset.mul_sum]
        _ ≤ _ := by
            have h1 : ∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1), (q₂ : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q₂ : ℝ) ^ ((3 : ℝ) / 2) := by
              calc _ ≤ ∑ _q₂ ∈ Finset.Ioc 0 (Q₂ - 1), (Q₂ : ℝ) ^ ((1 : ℝ) / 2) :=
                    Finset.sum_le_sum fun q₂ hq₂ => Real.rpow_le_rpow (by positivity)
                      (by exact_mod_cast (show q₂ ≤ Q₂ by simp only [Finset.mem_Ioc] at hq₂; omega))
                      (by norm_num)
                _ = ((Q₂ - 1 : ℕ) : ℝ) * (Q₂ : ℝ) ^ ((1 : ℝ) / 2) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
                _ ≤ (Q₂ : ℝ) ^ (1 : ℝ) * (Q₂ : ℝ) ^ ((1 : ℝ) / 2) := by
                    rw [Real.rpow_one]; gcongr; exact_mod_cast Nat.sub_le Q₂ 1
                _ = (Q₂ : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hQ₂pos]; norm_num
            have h2 : ∑ q₂ ∈ Finset.Ioc 0 (Q₂ - 1), (q₂ : ℝ) ^ (-(1 : ℝ) / 2) ≤
                2 * (Q₂ : ℝ) ^ ((1 : ℝ) / 2) := by
              have hsub : Finset.Ioc 0 (Q₂ - 1) ⊆ Finset.Ioc 0 Q₂ :=
                Finset.Ioc_subset_Ioc_right (Nat.sub_le Q₂ 1)
              calc _ ≤ ∑ q₂ ∈ Finset.Ioc 0 Q₂, (q₂ : ℝ) ^ (-(1 : ℝ) / 2) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ ≤ (1 / (1 - (1 / 2 : ℝ))) * (Q₂ : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
                    simpa [neg_div] using sum_Ioc_rpow_neg_le (α := (1 : ℝ) / 2) (by norm_num) (by norm_num) Q₂
                _ = 2 * (Q₂ : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
            have ha1 := mul_le_mul_of_nonneg_left h1
              (show 0 ≤ (q₁ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) by positivity)
            have ha2 := mul_le_mul_of_nonneg_left h2
              (show 0 ≤ (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) * (q₁ : ℝ) ^ (-(1 : ℝ) / 2) by positivity)
            linarith
    have hsq2 : ‖∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ))‖ ^ 2 ≤
        2 * (K : ℝ) ^ 2 * (Q₂ : ℝ) ^ (-1 : ℝ) +
        3200 * (K : ℝ) ^ ((1 : ℝ) / 2) * (q₁ : ℝ) ^ ((1 : ℝ) / 2) *
          (Q₂ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2) +
        6400 * (K : ℝ) ^ ((5 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
          (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hfac2 : (((K₁ - q₁ - K : ℕ) : ℝ) + (Q₂ : ℝ)) / (Q₂ : ℝ) ≤ 2 * (K : ℝ) / (Q₂ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hQ₂pos.le
      have hq2a : (Q₂ : ℝ) ^ ((3 : ℝ) / 2) / (Q₂ : ℝ) = (Q₂ : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQ₂pos]; norm_num
      have hq2b : (Q₂ : ℝ) ^ ((1 : ℝ) / 2) / (Q₂ : ℝ) = (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQ₂pos]; norm_num
      have hKa : (K : ℝ) * (K : ℝ) ^ (-(1 : ℝ) / 2) = (K : ℝ) ^ ((1 : ℝ) / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
        rw [← Real.rpow_add hKpos]; norm_num
      have hKb : (K : ℝ) * (K : ℝ) ^ ((3 : ℝ) / 2) = (K : ℝ) ^ ((5 : ℝ) / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
        rw [← Real.rpow_add hKpos]; norm_num
      have hQinv : (Q₂ : ℝ)⁻¹ = (Q₂ : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (Q₂ : ℝ)).symm
      calc _ ≤ (2 * (K : ℝ) / (Q₂ : ℝ)) * ((K : ℝ) + 2 * (800 * ((q₁ : ℝ) ^ ((1 : ℝ) / 2) * (Q₂ : ℝ) ^ ((3 : ℝ) / 2) *
              F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) +
            2 * (K : ℝ) ^ ((3 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
              (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (Q₂ : ℝ) ^ ((1 : ℝ) / 2)))) :=
            hwd2.trans (mul_le_mul hfac2 (by linarith) (by positivity) (by positivity))
        _ = 2 * (K : ℝ) ^ 2 * (Q₂ : ℝ)⁻¹ +
            3200 * ((K : ℝ) * (K : ℝ) ^ (-(1 : ℝ) / 2)) * (q₁ : ℝ) ^ ((1 : ℝ) / 2) *
              ((Q₂ : ℝ) ^ ((3 : ℝ) / 2) / (Q₂ : ℝ)) * F ^ ((1 : ℝ) / 2) +
            6400 * ((K : ℝ) * (K : ℝ) ^ ((3 : ℝ) / 2)) * F ^ (-(1 : ℝ) / 2) *
              (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * ((Q₂ : ℝ) ^ ((1 : ℝ) / 2) / (Q₂ : ℝ)) := by ring
        _ = _ := by rw [hQinv, hKa, hKb, hq2a, hq2b]
    have htake := (Real.sqrt_le_sqrt hsq2).trans
      (sqrt_add_three_le (by positivity) (by positivity) (by positivity))
    rw [Real.sqrt_sq (norm_nonneg _)] at htake
    have hs1 : Real.sqrt (2 * (K : ℝ) ^ 2 * (Q₂ : ℝ) ^ (-1 : ℝ)) ≤
        2 * (K : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hKpos.le, Real.sqrt_eq_rpow ((Q₂ : ℝ) ^ _), ← Real.rpow_mul hQ₂pos.le]
      have hsq2' : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      norm_num; gcongr
    have hs2 : Real.sqrt (3200 * (K : ℝ) ^ ((1 : ℝ) / 2) * (q₁ : ℝ) ^ ((1 : ℝ) / 2) *
          (Q₂ : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 2)) ≤
        60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (q₁ : ℝ) ^ ((1 : ℝ) / 4) *
          (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_eq_rpow ((K : ℝ) ^ _), Real.sqrt_eq_rpow ((q₁ : ℝ) ^ _),
        Real.sqrt_eq_rpow ((Q₂ : ℝ) ^ _), Real.sqrt_eq_rpow (F ^ _),
        ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hq₁pos.le,
        ← Real.rpow_mul hQ₂pos.le, ← Real.rpow_mul hFpos.le]
      have hsq3200 : Real.sqrt 3200 ≤ 60 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      norm_num; gcongr
    have hs3 : Real.sqrt (6400 * (K : ℝ) ^ ((5 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) *
          (q₁ : ℝ) ^ (-(1 : ℝ) / 2) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2)) =
        80 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
          (q₁ : ℝ) ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 6400 = 80 by rw [show (6400 : ℝ) = 80 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow ((K : ℝ) ^ _), Real.sqrt_eq_rpow (F ^ _),
        Real.sqrt_eq_rpow ((q₁ : ℝ) ^ _), Real.sqrt_eq_rpow ((Q₂ : ℝ) ^ _),
        ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le,
        ← Real.rpow_mul hq₁pos.le, ← Real.rpow_mul hQ₂pos.le]
      norm_num
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity

/-- Regime 3 (`A^2 B`-process): `K^(5/4) < F < K^3 / 128` and `100 ≤ K`. -/
private lemma vdc_fourth_regime3 (c α F : ℝ) (K K₁ : ℕ) (hc : 0 < c) (hK : 100 ≤ K)
    (hlt : K < K₁) (hle : K₁ ≤ 2 * K) (hF : F = Real.sqrt c / Real.sqrt (K : ℝ))
    (hFlo : (K : ℝ) ^ ((5 : ℝ) / 4) < F) (hFhi : F < (K : ℝ) ^ 3 / 128) :
    ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
      50 * (F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hFpos : 0 < F := lt_trans (by positivity) hFlo
  have hF1 : 1 < F := lt_of_le_of_lt (Real.one_le_rpow hKge1 (by norm_num)) hFlo
  let Q₁r : ℝ := (K : ℝ) ^ ((3 : ℝ) / 7) * F ^ (-(1 : ℝ) / 7)
  let Q₂r : ℝ := (K : ℝ) ^ ((6 : ℝ) / 7) * F ^ (-(2 : ℝ) / 7)
  have hQ₁r_ge : 2 ≤ Q₁r := by
    have h1 := Real.rpow_le_rpow_of_nonpos hFpos hFhi.le (by norm_num : -(1 : ℝ) / 7 ≤ 0)
    have h2 : (K : ℝ) ^ ((3 : ℝ) / 7) * ((K : ℝ) ^ 3 / 128) ^ (-(1 : ℝ) / 7) = 2 := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (K : ℝ) 3,
        ← Real.rpow_mul hKpos.le, mul_div_assoc', ← Real.rpow_add hKpos]
      have h128 : (128 : ℝ) ^ (-(1 : ℝ) / 7) = 1 / 2 := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      norm_num [h128]
    calc (2 : ℝ) = (K : ℝ) ^ ((3 : ℝ) / 7) * ((K : ℝ) ^ 3 / 128) ^ (-(1 : ℝ) / 7) := h2.symm
      _ ≤ Q₁r := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hQ₂r_eq : Q₂r = Q₁r ^ 2 := by
    dsimp only [Q₁r, Q₂r]
    rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ _), ← Real.rpow_natCast (F ^ _),
      ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le]; norm_num
  have hQ₂r_ge : 4 ≤ Q₂r := by rw [hQ₂r_eq]; nlinarith
  let Q₁ : ℕ := ⌊Q₁r⌋₊
  let Q₂ : ℕ := ⌊Q₂r⌋₊
  have hQ₁ge2 : 2 ≤ Q₁ := Nat.le_floor hQ₁r_ge
  have hQ₂ge4 : 4 ≤ Q₂ := Nat.le_floor hQ₂r_ge
  have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (show 0 < Q₁ by omega)
  have hQ₂pos : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast (show 0 < Q₂ by omega)
  have hQ₁_hi : (Q₁ : ℝ) ≤ Q₁r := Nat.floor_le (by linarith)
  have hQ₂_hi : (Q₂ : ℝ) ≤ Q₂r := Nat.floor_le (by linarith)
  have hQ₁_lo : Q₁r / 2 ≤ (Q₁ : ℝ) := by
    have h1 := Nat.lt_floor_add_one Q₁r; have h2 : (2 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁ge2
    linarith
  have hQ₂_lo : Q₂r / 2 ≤ (Q₂ : ℝ) := by
    have h1 := Nat.lt_floor_add_one Q₂r; have h2 : (4 : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hQ₂ge4
    linarith
  have hQ₁_le_K : (Q₁ : ℝ) ≤ (K : ℝ) := by
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hF1.le (by norm_num : -(1 : ℝ) / 7 ≤ 0)
    have h2 : (K : ℝ) ^ ((3 : ℝ) / 7) ≤ (K : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num : (3 : ℝ) / 7 ≤ 1)
    calc (Q₁ : ℝ) ≤ Q₁r := hQ₁_hi
      _ ≤ (K : ℝ) * 1 := mul_le_mul h2 h1 (by positivity) hKpos.le
      _ = (K : ℝ) := mul_one _
  have hQ₂_le_K : (Q₂ : ℝ) ≤ (K : ℝ) := by
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hF1.le (by norm_num : -(2 : ℝ) / 7 ≤ 0)
    have h2 : (K : ℝ) ^ ((6 : ℝ) / 7) ≤ (K : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num : (6 : ℝ) / 7 ≤ 1)
    calc (Q₂ : ℝ) ≤ Q₂r := hQ₂_hi
      _ ≤ (K : ℝ) * 1 := mul_le_mul h2 h1 (by positivity) hKpos.le
      _ = (K : ℝ) := mul_one _
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt (c * x) - α * x
  have hwd1 := weyl_diff (fun k => f (k : ℝ)) K K₁ Q₁ hlt.le (by omega)
  have hNle : ((K₁ - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show K₁ - K ≤ K by omega)
  have hsum_q1 : ∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1),
      ‖∑ k ∈ Finset.Ioc K (K₁ - q₁), eC (f ((k + q₁ : ℕ) : ℝ) - f (k : ℝ))‖ ≤
      2 * (K : ℝ) * (Q₁ : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) +
      60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (Q₁ : ℝ) ^ ((5 : ℝ) / 4) *
        (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) +
      160 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
        (Q₁ : ℝ) ^ ((3 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4) := by
    calc _ ≤ ∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1),
            (2 * (K : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) +
            60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (q₁ : ℝ) ^ ((1 : ℝ) / 4) *
              (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) +
            80 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
              (q₁ : ℝ) ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4)) :=
          Finset.sum_le_sum fun q₁ hq₁ =>
            vdc_fourth_regime3_inner c α F K K₁ q₁ Q₂ hc (by omega) hle
              (by simp only [Finset.mem_Ioc] at hq₁; omega) (by omega) hQ₂_le_K hF
      _ = ((Q₁ - 1 : ℕ) : ℝ) * (2 * (K : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2)) +
          (60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4)) *
            (∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1), (q₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          (80 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4)) *
            (∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1), (q₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
            nsmul_eq_mul]
          simp only [Nat.sub_zero]
          congr 1; congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          have hc0 : ((Q₁ - 1 : ℕ) : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.sub_le Q₁ 1
          have hc1 : ∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1), (q₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ (Q₁ : ℝ) ^ ((5 : ℝ) / 4) := by
            calc _ ≤ ∑ _q₁ ∈ Finset.Ioc 0 (Q₁ - 1), (Q₁ : ℝ) ^ ((1 : ℝ) / 4) :=
                  Finset.sum_le_sum fun q₁ hq₁ => Real.rpow_le_rpow (by positivity)
                    (by exact_mod_cast (show q₁ ≤ Q₁ by simp only [Finset.mem_Ioc] at hq₁; omega))
                    (by norm_num)
              _ = ((Q₁ - 1 : ℕ) : ℝ) * (Q₁ : ℝ) ^ ((1 : ℝ) / 4) := by
                  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
              _ ≤ (Q₁ : ℝ) ^ (1 : ℝ) * (Q₁ : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]; gcongr
              _ = (Q₁ : ℝ) ^ ((5 : ℝ) / 4) := by rw [← Real.rpow_add hQ₁pos]; norm_num
          have hc2 : ∑ q₁ ∈ Finset.Ioc 0 (Q₁ - 1), (q₁ : ℝ) ^ (-(1 : ℝ) / 4) ≤
              2 * (Q₁ : ℝ) ^ ((3 : ℝ) / 4) := by
            have hsub : Finset.Ioc 0 (Q₁ - 1) ⊆ Finset.Ioc 0 Q₁ :=
              Finset.Ioc_subset_Ioc_right (Nat.sub_le Q₁ 1)
            calc _ ≤ ∑ q₁ ∈ Finset.Ioc 0 Q₁, (q₁ : ℝ) ^ (-(1 : ℝ) / 4) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ ≤ (1 / (1 - (1 / 4 : ℝ))) * (Q₁ : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
                  simpa [neg_div] using sum_Ioc_rpow_neg_le (α := (1 : ℝ) / 4) (by norm_num) (by norm_num) Q₁
              _ ≤ 2 * (Q₁ : ℝ) ^ ((3 : ℝ) / 4) := by
                  have : 0 ≤ (Q₁ : ℝ) ^ ((3 : ℝ) / 4) := by positivity
                  norm_num; linarith
          have ha0 := mul_le_mul_of_nonneg_right hc0
            (show 0 ≤ 2 * (K : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) by positivity)
          have ha1 := mul_le_mul_of_nonneg_left hc1
            (show 0 ≤ 60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) by positivity)
          have ha2 := mul_le_mul_of_nonneg_left hc2
            (show 0 ≤ 80 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4) by positivity)
          linarith
  let T₂ : ℝ := F ^ ((1 : ℝ) / 7) * (K : ℝ) ^ ((11 : ℝ) / 7)
  have hS2 : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ^ 2 ≤ 2000 * T₂ := by
    have hfac1 : (((K₁ - K : ℕ) : ℝ) + (Q₁ : ℝ)) / (Q₁ : ℝ) ≤ 2 * (K : ℝ) / (Q₁ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hQ₁pos.le
    have hstep : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ^ 2 ≤
        2 * ((K : ℝ) ^ 2 / (Q₁ : ℝ)) +
        8 * ((K : ℝ) ^ 2 * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2)) +
        240 * ((K : ℝ) ^ ((5 : ℝ) / 4) * (Q₁ : ℝ) ^ ((1 : ℝ) / 4) *
          (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4)) +
        640 * ((K : ℝ) ^ ((9 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
          (Q₁ : ℝ) ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4)) := by
      have hq1a : (Q₁ : ℝ) ^ ((5 : ℝ) / 4) / (Q₁ : ℝ) = (Q₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQ₁pos]; norm_num
      have hq1b : (Q₁ : ℝ) ^ ((3 : ℝ) / 4) / (Q₁ : ℝ) = (Q₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQ₁pos]; norm_num
      have hKa : (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 4) = (K : ℝ) ^ ((5 : ℝ) / 4) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
        rw [← Real.rpow_add hKpos]; norm_num
      have hKb : (K : ℝ) * (K : ℝ) ^ ((5 : ℝ) / 4) = (K : ℝ) ^ ((9 : ℝ) / 4) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
        rw [← Real.rpow_add hKpos]; norm_num
      have hQ1c : (Q₁ : ℝ) / (Q₁ : ℝ) = 1 := div_self hQ₁pos.ne'
      calc _ ≤ (2 * (K : ℝ) / (Q₁ : ℝ)) * ((K : ℝ) + 2 * (2 * (K : ℝ) * (Q₁ : ℝ) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) +
            60 * (K : ℝ) ^ ((1 : ℝ) / 4) * (Q₁ : ℝ) ^ ((5 : ℝ) / 4) *
              (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) +
            160 * (K : ℝ) ^ ((5 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
              (Q₁ : ℝ) ^ ((3 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4))) :=
            hwd1.trans (mul_le_mul hfac1 (by linarith) (by positivity) (by positivity))
        _ = 2 * ((K : ℝ) ^ 2 / (Q₁ : ℝ)) +
            8 * ((K : ℝ) ^ 2 * ((Q₁ : ℝ) / (Q₁ : ℝ)) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2)) +
            240 * (((K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 4)) * ((Q₁ : ℝ) ^ ((5 : ℝ) / 4) / (Q₁ : ℝ)) *
              (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4)) +
            640 * (((K : ℝ) * (K : ℝ) ^ ((5 : ℝ) / 4)) * F ^ (-(1 : ℝ) / 4) *
              ((Q₁ : ℝ) ^ ((3 : ℝ) / 4) / (Q₁ : ℝ)) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
        _ = _ := by rw [hQ1c, mul_one, hKa, hKb, hq1a, hq1b]
    have ht1 : (K : ℝ) ^ 2 / (Q₁ : ℝ) ≤ 2 * T₂ := by
      calc (K : ℝ) ^ 2 / (Q₁ : ℝ) ≤ (K : ℝ) ^ 2 / (Q₁r / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ₁_lo
        _ = 2 * T₂ := by
            dsimp only [Q₁r, T₂]
            rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv,
              ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_neg hKpos.le, ← Real.rpow_neg hFpos.le]
            have h1 : (K : ℝ) ^ (2 : ℝ) * (K : ℝ) ^ (-((3 : ℝ) / 7)) = (K : ℝ) ^ ((11 : ℝ) / 7) := by
              rw [← Real.rpow_add hKpos]; norm_num
            have h2 : F ^ (-(-(1 : ℝ) / 7)) = F ^ ((1 : ℝ) / 7) := by norm_num
            rw [h2]; linear_combination 2 * F ^ ((1 : ℝ) / 7) * h1
    have ht2 : (K : ℝ) ^ 2 * (Q₂ : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * T₂ := by
      have hQ2m := Real.rpow_le_rpow_of_nonpos (by positivity) hQ₂_lo (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      calc _ ≤ (K : ℝ) ^ 2 * (Q₂r / 2) ^ (-(1 : ℝ) / 2) := by gcongr
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * T₂ := by
            rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
              div_two_rpow_neg (by dsimp only [Q₂r]; positivity)]
            dsimp only [Q₂r, T₂]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le, ← Real.rpow_natCast (K : ℝ) 2]
            have h1 : (K : ℝ) ^ ((2 : ℕ) : ℝ) * (K : ℝ) ^ ((6 : ℝ) / 7 * -((1 : ℝ) / 2)) =
                (K : ℝ) ^ ((11 : ℝ) / 7) := by rw [← Real.rpow_add hKpos]; norm_num
            have h2 : F ^ (-(2 : ℝ) / 7 * -((1 : ℝ) / 2)) = F ^ ((1 : ℝ) / 7) := by norm_num
            rw [h2]; linear_combination (2 : ℝ) ^ ((1 : ℝ) / 2) * F ^ ((1 : ℝ) / 7) * h1
        _ ≤ 2 * T₂ := mul_le_mul_of_nonneg_right h2pow (by positivity)
    have ht3 : (K : ℝ) ^ ((5 : ℝ) / 4) * (Q₁ : ℝ) ^ ((1 : ℝ) / 4) *
        (Q₂ : ℝ) ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) ≤ T₂ := by
      have h1 := Real.rpow_le_rpow hQ₁pos.le hQ₁_hi (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 := Real.rpow_le_rpow hQ₂pos.le hQ₂_hi (by norm_num : (0 : ℝ) ≤ 1 / 4)
      calc _ ≤ (K : ℝ) ^ ((5 : ℝ) / 4) * Q₁r ^ ((1 : ℝ) / 4) * Q₂r ^ ((1 : ℝ) / 4) * F ^ ((1 : ℝ) / 4) := by
            gcongr
        _ = T₂ := by
            dsimp only [Q₁r, Q₂r, T₂]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le,
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le]
            have hKs : (K : ℝ) ^ ((5 : ℝ) / 4) * (K : ℝ) ^ ((3 : ℝ) / 7 * (1 / 4)) *
                (K : ℝ) ^ ((6 : ℝ) / 7 * (1 / 4)) = (K : ℝ) ^ ((11 : ℝ) / 7) := by
              rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]; norm_num
            have hFs : F ^ (-(1 : ℝ) / 7 * (1 / 4)) * F ^ (-(2 : ℝ) / 7 * (1 / 4)) *
                F ^ ((1 : ℝ) / 4) = F ^ ((1 : ℝ) / 7) := by
              rw [← Real.rpow_add hFpos, ← Real.rpow_add hFpos]; norm_num
            calc (K : ℝ) ^ ((5 : ℝ) / 4) *
                  ((K : ℝ) ^ ((3 : ℝ) / 7 * (1 / 4)) * F ^ (-(1 : ℝ) / 7 * (1 / 4))) *
                  ((K : ℝ) ^ ((6 : ℝ) / 7 * (1 / 4)) * F ^ (-(2 : ℝ) / 7 * (1 / 4))) *
                  F ^ ((1 : ℝ) / 4)
                = (F ^ (-(1 : ℝ) / 7 * (1 / 4)) * F ^ (-(2 : ℝ) / 7 * (1 / 4)) * F ^ ((1 : ℝ) / 4)) *
                  ((K : ℝ) ^ ((5 : ℝ) / 4) * (K : ℝ) ^ ((3 : ℝ) / 7 * (1 / 4)) *
                    (K : ℝ) ^ ((6 : ℝ) / 7 * (1 / 4))) := by ring
              _ = _ := by rw [hFs, hKs]
    have ht4 : (K : ℝ) ^ ((9 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
        (Q₁ : ℝ) ^ (-(1 : ℝ) / 4) * (Q₂ : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * T₂ := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hQ₁_lo (by norm_num : -(1 : ℝ) / 4 ≤ 0)
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hQ₂_lo (by norm_num : -(1 : ℝ) / 4 ≤ 0)
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 + 1 / 4 ≤ 1)
      have hKF : (K : ℝ) ^ ((5 : ℝ) / 14) ≤ F ^ ((2 : ℝ) / 7) := by
        calc (K : ℝ) ^ ((5 : ℝ) / 14) = ((K : ℝ) ^ ((5 : ℝ) / 4)) ^ ((2 : ℝ) / 7) := by
              rw [← Real.rpow_mul hKpos.le]; norm_num
          _ ≤ F ^ ((2 : ℝ) / 7) := Real.rpow_le_rpow (by positivity) hFlo.le (by norm_num)
      calc _ ≤ (K : ℝ) ^ ((9 : ℝ) / 4) * F ^ (-(1 : ℝ) / 4) *
              (Q₁r / 2) ^ (-(1 : ℝ) / 4) * (Q₂r / 2) ^ (-(1 : ℝ) / 4) := by gcongr
        _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
              (F ^ (-(1 : ℝ) / 7) * (K : ℝ) ^ ((27 : ℝ) / 14)) := by
            rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring,
              div_two_rpow_neg (by dsimp only [Q₁r]; positivity),
              div_two_rpow_neg (by dsimp only [Q₂r]; positivity)]
            dsimp only [Q₁r, Q₂r]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le,
              ← Real.rpow_mul hKpos.le, ← Real.rpow_mul hFpos.le]
            have hKs : (K : ℝ) ^ ((9 : ℝ) / 4) * (K : ℝ) ^ ((3 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                (K : ℝ) ^ ((6 : ℝ) / 7 * -((1 : ℝ) / 4)) = (K : ℝ) ^ ((27 : ℝ) / 14) := by
              rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]; norm_num
            have hFs : F ^ (-((1 : ℝ) / 4)) * F ^ (-(1 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                F ^ (-(2 : ℝ) / 7 * -((1 : ℝ) / 4)) = F ^ (-(1 : ℝ) / 7) := by
              rw [← Real.rpow_add hFpos, ← Real.rpow_add hFpos]; norm_num
            calc (K : ℝ) ^ ((9 : ℝ) / 4) * F ^ (-((1 : ℝ) / 4)) *
                  ((K : ℝ) ^ ((3 : ℝ) / 7 * -((1 : ℝ) / 4)) * F ^ (-(1 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                    (2 : ℝ) ^ ((1 : ℝ) / 4)) *
                  ((K : ℝ) ^ ((6 : ℝ) / 7 * -((1 : ℝ) / 4)) * F ^ (-(2 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                    (2 : ℝ) ^ ((1 : ℝ) / 4))
                = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
                  ((F ^ (-((1 : ℝ) / 4)) * F ^ (-(1 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                    F ^ (-(2 : ℝ) / 7 * -((1 : ℝ) / 4))) *
                   ((K : ℝ) ^ ((9 : ℝ) / 4) * (K : ℝ) ^ ((3 : ℝ) / 7 * -((1 : ℝ) / 4)) *
                    (K : ℝ) ^ ((6 : ℝ) / 7 * -((1 : ℝ) / 4)))) := by ring
              _ = _ := by rw [hFs, hKs]
        _ ≤ 2 * T₂ := by
            have hKT : F ^ (-(1 : ℝ) / 7) * (K : ℝ) ^ ((27 : ℝ) / 14) ≤ T₂ := by
              dsimp only [T₂]
              calc F ^ (-(1 : ℝ) / 7) * (K : ℝ) ^ ((27 : ℝ) / 14)
                  = (F ^ (-(1 : ℝ) / 7) * (K : ℝ) ^ ((5 : ℝ) / 14)) * (K : ℝ) ^ ((11 : ℝ) / 7) := by
                    rw [mul_assoc, ← Real.rpow_add hKpos]; norm_num
                _ ≤ (F ^ (-(1 : ℝ) / 7) * F ^ ((2 : ℝ) / 7)) * (K : ℝ) ^ ((11 : ℝ) / 7) := by gcongr
                _ = F ^ ((1 : ℝ) / 7) * (K : ℝ) ^ ((11 : ℝ) / 7) := by
                    rw [← Real.rpow_add hFpos]; norm_num
            exact mul_le_mul h2pow hKT (by positivity) (by norm_num)
    have hT2nn : 0 ≤ T₂ := by positivity
    linarith
  have hsqrtT2 : Real.sqrt T₂ = F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
    dsimp only [T₂]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hFpos.le, ← Real.rpow_mul hKpos.le]; norm_num
  have hfinal : ‖∑ k ∈ Finset.Ioc K K₁, eC (f (k : ℝ))‖ ≤ 50 * Real.sqrt T₂ := by
    have h1 := Real.sqrt_le_sqrt hS2
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num)] at h1
    have hsq2000 : Real.sqrt 2000 ≤ 50 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right hsq2000 (Real.sqrt_nonneg _))
  rw [hsqrtT2] at hfinal
  exact hfinal

/-- Exponent pair `A^2 B = (1/14, 11/14)` bound for `∑_{K < k ≤ K₁} e(2 √(c k) - α k)`. -/
theorem vdc_fourth_deriv_sqrt :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c α : ℝ) (K K₁ : ℕ), 0 < c → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
        ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
          C * (((Real.sqrt c / Real.sqrt (K : ℝ)) ^ ((1 : ℝ) / 14)) * ((K : ℝ) ^ ((11 : ℝ) / 14)) +
               (K : ℝ) * ((Real.sqrt c / Real.sqrt (K : ℝ)) ^ (-(1 : ℝ) / 2))) := by
  refine ⟨150, by norm_num, fun c α K K₁ hc hK hlt hle => ?_⟩
  set F : ℝ := Real.sqrt c / Real.sqrt (K : ℝ) with hF_def
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hFpos : 0 < F := by rw [hF_def]; positivity
  have htriv : ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤ (K : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ioc K K₁, ‖eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ := norm_sum_le _ _
      _ = ((K₁ - K : ℕ) : ℝ) := by simp [norm_eC, Nat.card_Ioc]
      _ ≤ (K : ℝ) := by exact_mod_cast (show K₁ - K ≤ K by omega)
  have hB1_pos : 0 < F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by positivity
  have hB2_pos : 0 < (K : ℝ) * F ^ (-(1 : ℝ) / 2) := by positivity
  by_cases hF1 : F ≤ 1
  · have hFneg : 1 ≤ F ^ (-(1 : ℝ) / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hFpos hF1 (by norm_num)
    have hKle : (K : ℝ) ≤ (K : ℝ) * F ^ (-(1 : ℝ) / 2) := by
      simpa using mul_le_mul_of_nonneg_left hFneg hKpos.le
    linarith
  push Not at hF1
  by_cases hKsmall : K < 100
  · have hKlt : (K : ℝ) ≤ 100 := by exact_mod_cast hKsmall.le
    have h1 : 1 ≤ F ^ ((1 : ℝ) / 14) := Real.one_le_rpow hF1.le (by norm_num)
    have h2 : 1 ≤ (K : ℝ) ^ ((11 : ℝ) / 14) := Real.one_le_rpow hKge1 (by norm_num)
    have h3 : 1 ≤ F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by nlinarith
    linarith
  push Not at hKsmall
  by_cases hFbig : (K : ℝ) ^ 3 / 128 ≤ F
  · have h1 := Real.rpow_le_rpow (by positivity) hFbig (by norm_num : (0 : ℝ) ≤ 1 / 14)
    have h128 : (128 : ℝ) ^ ((1 : ℝ) / 14) ≤ 2 := by
      have hpow : ((128 : ℝ) ^ ((1 : ℝ) / 14)) ^ (14 : ℕ) ≤ 2 ^ (14 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 14 ≠ 0) (by norm_num) hpow
    have hKle : (K : ℝ) / 2 ≤ F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
      have hdiv : ((K : ℝ) ^ 3 / 128) ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) =
          (K : ℝ) / (128 : ℝ) ^ ((1 : ℝ) / 14) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (K : ℝ) 3,
          ← Real.rpow_mul hKpos.le, div_mul_eq_mul_div, ← Real.rpow_add hKpos]; norm_num
      calc (K : ℝ) / 2 ≤ (K : ℝ) / (128 : ℝ) ^ ((1 : ℝ) / 14) :=
            div_le_div_of_nonneg_left hKpos.le (by positivity) h128
        _ = ((K : ℝ) ^ 3 / 128) ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := hdiv.symm
        _ ≤ F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by gcongr
    linarith
  push Not at hFbig
  by_cases hReg1 : F ≤ (K : ℝ) ^ ((2 : ℝ) / 3)
  · have hBproc := sqrt_phase_B c α F K K₁ hc hK hlt hle hF_def
    have hterm1 : F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) ≤
        F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
      have hFpow : F ^ ((3 : ℝ) / 7) ≤ (K : ℝ) ^ ((2 : ℝ) / 7) := by
        calc F ^ ((3 : ℝ) / 7) ≤ ((K : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 7) :=
              Real.rpow_le_rpow hFpos.le hReg1 (by norm_num)
          _ = (K : ℝ) ^ ((2 : ℝ) / 7) := by rw [← Real.rpow_mul hKpos.le]; norm_num
      calc F ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2)
          = F ^ ((1 : ℝ) / 14) * (F ^ ((3 : ℝ) / 7) * (K : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [← mul_assoc, ← Real.rpow_add hFpos]; norm_num
        _ ≤ F ^ ((1 : ℝ) / 14) * ((K : ℝ) ^ ((2 : ℝ) / 7) * (K : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
        _ = F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
            rw [← Real.rpow_add hKpos]; norm_num
    have hterm2 : (K : ℝ) ^ ((1 : ℝ) / 2) * F ^ (-(1 : ℝ) / 2) ≤ (K : ℝ) * F ^ (-(1 : ℝ) / 2) := by
      have h1 : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  push Not at hReg1
  by_cases hReg2 : F ≤ (K : ℝ) ^ ((5 : ℝ) / 4)
  · have hAB := vdc_fourth_regime2 c α F K K₁ hc hKsmall hlt hle hF_def hReg1 hReg2
    linarith
  push Not at hReg2
  have hA2B := vdc_fourth_regime3 c α F K K₁ hc hKsmall hlt hle hF_def hReg2 hFbig
  linarith

end

end IwaniecLaborde
