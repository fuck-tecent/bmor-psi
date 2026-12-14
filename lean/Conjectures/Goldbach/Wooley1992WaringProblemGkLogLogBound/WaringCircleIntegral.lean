import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore

/-!
# Oscillatory Integral Decay and Singular Integral Positivity for Wooley (1992)

Proves Section 4:
- Scaling identity `oscIntegral_scaling`: `v(β; P) = P * v(β * P^k; 1)`
- Oscillatory decay `norm_oscIntegral_unit_le`: `‖v(β; 1)‖ ≤ 4 / (1 + |β|)^(1/k)`
- Scaled decay `norm_oscIntegral_le`: `‖v(β; P)‖ ≤ 4 * P / (1 + P^k * |β|)^(1/k)`
- Singular integral `singularIntegral k m ξ := ∫ β : ℝ, oscIntegral k 1 β ^ m * eAdd (-β * ξ)`
- Tail bound `exists_singularIntegral_tail_bound` for `m = 4 * k`
- Uniform positivity and reality `exists_singularIntegral_re_pos` for `ξ ∈ [1, 3]` and `m = 4 * k`
  via Gaussian mollification, Fubini, and Dominated Convergence.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 4: Oscillatory Integral Decay and Singular Integral Positivity -/

/-- Scaling identity for the oscillatory integral: `v(β; P) = P * v(β * P^k; 1)`. -/
theorem oscIntegral_scaling {k P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    oscIntegral k P β = (P : ℂ) * oscIntegral k 1 (β * (P : ℝ) ^ k) := by
  unfold oscIntegral
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
  have hsub := (intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => eAdd (β * t ^ k)) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (P : ℝ))) hP_ne
  simp only [mul_zero, mul_one] at hsub
  have hfn : (fun x : ℝ => eAdd (β * ((P : ℝ) * x) ^ k)) =
      fun x : ℝ => eAdd (β * (P : ℝ) ^ k * x ^ k) := by
    funext x
    congr 1
    rw [mul_pow]; ring
  rw [hfn] at hsub
  have hsmul : ((P : ℝ)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..(P : ℝ), eAdd (β * t ^ k) =
      (((P : ℝ)⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(P : ℝ), eAdd (β * t ^ k) :=
    Complex.real_smul
  rw [hsmul] at hsub
  have hP_neC : (P : ℂ) ≠ 0 := by exact_mod_cast hP_ne
  calc
    ∫ t in (0 : ℝ)..(P : ℝ), eAdd (β * t ^ k)
        = (P : ℂ) * ((((P : ℝ)⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(P : ℝ), eAdd (β * t ^ k)) := by
          rw [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hP_neC, one_mul]
    _ = (P : ℂ) * ∫ x in (0 : ℝ)..(1 : ℝ), eAdd (β * (P : ℝ) ^ k * x ^ k) := by
          rw [hsub]

/-- Continuity of `β ↦ oscIntegral k 1 β`. -/
theorem continuous_oscIntegral_unit (k : ℕ) : Continuous (fun β : ℝ => oscIntegral k 1 β) := by
  unfold oscIntegral
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 * p.2 ^ k) :=
    continuous_fst.mul (continuous_snd.pow k)
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hcont))

/-- Unit oscillatory integral decay: `‖v(β; 1)‖ ≤ 4 / (1 + |β|)^(1/k)` for `k ≥ 2`. -/
theorem norm_oscIntegral_unit_le {k : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    ‖oscIntegral k 1 β‖ ≤ 4 / (1 + |β|) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have h1k_le1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
  -- Trivial bound: ‖v(β; 1)‖ ≤ 1
  have htriv : ‖oscIntegral k 1 β‖ ≤ 1 := by
    unfold oscIntegral
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (C := (1 : ℝ))
      (f := fun t : ℝ => eAdd (β * t ^ k)) (fun t _ => by rw [norm_eAdd])
    simpa using h1
  by_cases hβ : |β| ≤ 1
  · -- Case |β| ≤ 1: (1 + |β|)^(1/k) ≤ 2 ≤ 4
    have hpow_le : (1 + |β|) ^ (1 / (k : ℝ)) ≤ 2 := by
      have hbase : 1 + |β| ≤ 2 := by linarith
      have hpos : 0 ≤ 1 + |β| := by positivity
      calc
        (1 + |β|) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow hpos hbase h1k_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1k_le1
        _ = 2 := Real.rpow_one 2
    have hden_pos : (0 : ℝ) < (1 + |β|) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h1_le : (1 : ℝ) ≤ 4 / (1 + |β|) ^ (1 / (k : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    exact le_trans htriv h1_le
  · -- Case |β| > 1: split at δ = |β|^(-1/k) ∈ (0, 1) and integrate by parts on [δ, 1]
    push Not at hβ
    have hβ_pos : 0 < |β| := by linarith
    have hβ_ne : β ≠ 0 := abs_pos.mp hβ_pos
    set δ : ℝ := |β| ^ (-(1 / (k : ℝ)))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hβ_pos _
    have hδ_lt1 : δ < 1 := by
      dsimp only [δ]
      rw [Real.rpow_neg hβ_pos.le]
      have hgt1 : 1 < |β| ^ (1 / (k : ℝ)) := Real.one_lt_rpow hβ h1k_pos
      exact inv_lt_one_of_one_lt₀ hgt1
    have hδ_pow_k : δ ^ k = |β|⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
      have hexp : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_neg_one]
    -- Split ∫_0^1 = ∫_0^δ + ∫_δ^1
    have hcont : Continuous (fun t : ℝ => eAdd (β * t ^ k)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_pow k))))
    have hsplit : oscIntegral k 1 β =
        (∫ t in (0 : ℝ)..δ, eAdd (β * t ^ k)) + (∫ t in δ..(1 : ℝ), eAdd (β * t ^ k)) := by
      unfold oscIntegral
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ 1)).symm
    -- Part 1: ‖∫_0^δ‖ ≤ δ
    have hpart1 : ‖∫ t in (0 : ℝ)..δ, eAdd (β * t ^ k)‖ ≤ δ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := δ) (C := (1 : ℝ))
        (f := fun t : ℝ => eAdd (β * t ^ k)) (fun t _ => by rw [norm_eAdd])
      simpa [abs_of_pos hδ_pos] using h1
    -- Part 2: Integration by parts on [δ, 1]
    have hpart2 : ‖∫ t in δ..(1 : ℝ), eAdd (β * t ^ k)‖ ≤ δ := by
      set c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_ne
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hβC) hkC
      have hc_norm : ‖c‖ = 2 * Real.pi * |β| * (k : ℝ) := by
        dsimp only [c]
        simp [Complex.norm_real, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
      -- Let u(t) = (t : ℂ)^(1 - k) = ((t ^ (k - 1) : ℝ) : ℂ)⁻¹ and v(t) = eAdd (β * t ^ k)
      let u : ℝ → ℂ := fun t => (((t ^ (k - 1))⁻¹ : ℝ) : ℂ)
      let u' : ℝ → ℂ := fun t => ((-((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹ : ℝ) : ℂ)
      let v : ℝ → ℂ := fun t => eAdd (β * t ^ k)
      let v' : ℝ → ℂ := fun t => c * ((t ^ (k - 1) : ℝ) : ℂ) * eAdd (β * t ^ k)
      have hu_deriv : ∀ t ∈ Set.uIcc δ (1 : ℝ), HasDerivAt u (u' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hδ_lt1.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hdR : HasDerivAt (fun x : ℝ => (x ^ (k - 1))⁻¹) (-((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹) t := by
          have hpow : HasDerivAt (fun x : ℝ => x ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * t ^ (k - 1 - 1)) t :=
            hasDerivAt_pow (k - 1) t
          have hinv := hpow.inv (pow_ne_zero (k - 1) ht_ne)
          convert hinv using 1
          have hpow_eq : (t ^ (k - 1)) ^ 2 = t ^ (k - 1 - 1) * t ^ k := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [hpow_eq]
          field_simp [pow_ne_zero (k - 1 - 1) ht_ne, pow_ne_zero k ht_ne]
        exact hdR.ofReal_comp
      have hv_deriv : ∀ t ∈ Set.uIcc δ (1 : ℝ), HasDerivAt v (v' t) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => β * x ^ k) (β * ((k : ℝ) * t ^ (k - 1))) t :=
          (hasDerivAt_pow k t).const_mul β
        have h2 : HasDerivAt (fun x : ℝ => ((β * x ^ k : ℝ) : ℂ)) (((β * ((k : ℝ) * t ^ (k - 1)) : ℝ) : ℂ)) t :=
          h1.ofReal_comp
        have h3 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * ((β * x ^ k : ℝ) : ℂ))
            (2 * Real.pi * Complex.I * (((β * ((k : ℝ) * t ^ (k - 1)) : ℝ) : ℂ))) t :=
          h2.const_mul (2 * Real.pi * Complex.I)
        have h4 := h3.cexp
        convert h4 using 1
        · dsimp only [v, eAdd]
        · dsimp only [v', eAdd]; push_cast; ring
      have hu'_cont : ContinuousOn u' (Set.uIcc δ (1 : ℝ)) := by
        rw [Set.uIcc_of_le hδ_lt1.le]
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine continuousOn_const.mul ?_
        refine (continuousOn_pow k).inv₀ (fun t ht => pow_ne_zero k (lt_of_lt_of_le hδ_pos ht.1).ne')
      have hv'_cont : ContinuousOn v' (Set.uIcc δ (1 : ℝ)) := by
        refine (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_pow (k - 1)))).mul
          hcont.continuousOn
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
        (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
      -- Notice u t * v' t = c * eAdd (β * t ^ k) for t ∈ [δ, 1]
      have huv' : ∫ t in δ..(1 : ℝ), u t * v' t = c * ∫ t in δ..(1 : ℝ), eAdd (β * t ^ k) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le hδ_lt1.le] at ht
        have ht_ne : t ≠ 0 := (lt_of_lt_of_le hδ_pos ht.1).ne'
        have hpow_ne : ((t ^ (k - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero (k - 1) ht_ne)
        dsimp only [u, v']
        rw [Complex.ofReal_inv]
        calc
          ((t ^ (k - 1) : ℝ) : ℂ)⁻¹ * (c * ((t ^ (k - 1) : ℝ) : ℂ) * eAdd (β * t ^ k))
              = c * (((t ^ (k - 1) : ℝ) : ℂ)⁻¹ * ((t ^ (k - 1) : ℝ) : ℂ)) * eAdd (β * t ^ k) := by ring
          _ = c * eAdd (β * t ^ k) := by rw [inv_mul_cancel₀ hpow_ne, mul_one]
      rw [huv'] at hibp
      -- Bound ‖c * ∫_δ^1 eAdd‖ ≤ 3 * (δ^(k-1))⁻¹
      have hnorm_rhs : ‖u 1 * v 1 - u δ * v δ - ∫ t in δ..(1 : ℝ), u' t * v t‖ ≤
          3 * (δ ^ (k - 1))⁻¹ := by
        have h1 : ‖u 1 * v 1‖ = 1 := by
          dsimp only [u, v]; rw [norm_mul, norm_eAdd, mul_one, one_pow, inv_one, Complex.ofReal_one, norm_one]
        have h2 : ‖u δ * v δ‖ = (δ ^ (k - 1))⁻¹ := by
          dsimp only [u, v]
          rw [norm_mul, norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1_le_inv : (1 : ℝ) ≤ (δ ^ (k - 1))⁻¹ := by
          rw [one_le_inv₀ (pow_pos hδ_pos (k - 1))]
          exact pow_le_one₀ hδ_pos.le hδ_lt1.le
        have h3 : ‖∫ t in δ..(1 : ℝ), u' t * v t‖ ≤ (δ ^ (k - 1))⁻¹ := by
          have hnorm_int : ‖∫ t in δ..(1 : ℝ), u' t * v t‖ ≤
              ∫ t in δ..(1 : ℝ), ‖u' t * v t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hδ_lt1.le
          have hnorm_eq : ∫ t in δ..(1 : ℝ), ‖u' t * v t‖ =
              ∫ t in δ..(1 : ℝ), ((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹ := by
            refine intervalIntegral.integral_congr (fun t ht => ?_)
            rw [Set.uIcc_of_le hδ_lt1.le] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
            dsimp only [u', v]
            rw [norm_mul, norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity)]
          have hftc : ∫ t in δ..(1 : ℝ), ((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹ =
              (δ ^ (k - 1))⁻¹ - 1 := by
            have hderiv : ∀ t ∈ Set.uIcc δ (1 : ℝ),
                HasDerivAt (fun x : ℝ => -(x ^ (k - 1))⁻¹) (((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹) t := by
              intro t ht
              rw [Set.uIcc_of_le hδ_lt1.le] at ht
              have ht_ne : t ≠ 0 := (lt_of_lt_of_le hδ_pos ht.1).ne'
              have hpow : HasDerivAt (fun x : ℝ => x ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * t ^ (k - 1 - 1)) t :=
                hasDerivAt_pow (k - 1) t
              have hinv := (hpow.inv (pow_ne_zero (k - 1) ht_ne)).neg
              convert hinv using 1
              have hpow_eq : (t ^ (k - 1)) ^ 2 = t ^ (k - 1 - 1) * t ^ k := by
                rw [← pow_mul, ← pow_add]; congr 1; omega
              rw [hpow_eq]; field_simp [pow_ne_zero (k - 1 - 1) ht_ne, pow_ne_zero k ht_ne]
            have hcont_f : ContinuousOn (fun t : ℝ => ((k - 1 : ℕ) : ℝ) * (t ^ k)⁻¹) (Set.uIcc δ (1 : ℝ)) := by
              rw [Set.uIcc_of_le hδ_lt1.le]
              exact continuousOn_const.mul
                ((continuousOn_pow k).inv₀ (fun t ht => pow_ne_zero k (lt_of_lt_of_le hδ_pos ht.1).ne'))
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable]
            simp; ring
          linarith
        have htri : ‖u 1 * v 1 - u δ * v δ - ∫ t in δ..(1 : ℝ), u' t * v t‖ ≤
            ‖u 1 * v 1‖ + ‖u δ * v δ‖ + ‖∫ t in δ..(1 : ℝ), u' t * v t‖ := by
          have h12 := norm_sub_le (u 1 * v 1) (u δ * v δ)
          have h123 := norm_sub_le (u 1 * v 1 - u δ * v δ) (∫ t in δ..(1 : ℝ), u' t * v t)
          linarith
        linarith
      have hc_mul : ‖c‖ * ‖∫ t in δ..(1 : ℝ), eAdd (β * t ^ k)‖ ≤ 3 * (δ ^ (k - 1))⁻¹ := by
        rw [← norm_mul, hibp]
        exact hnorm_rhs
      rw [hc_norm] at hc_mul
      -- Divide by 2 * π * |β| * k and use δ^k = |β|⁻¹ and 3 ≤ 2 * π * k
      have h3_le : (3 : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hprod_eq : |β| * δ = (δ ^ (k - 1))⁻¹ := by
        have h1 : δ ^ k = δ * δ ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        have h2 : |β| * (δ * δ ^ (k - 1)) = 1 := by
          rw [← h1, hδ_pow_k, mul_inv_cancel₀ hβ_pos.ne']
        have hne : δ ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hδ_pos.ne'
        field_simp [hne]
        linarith
      have hden_pos : 0 < 2 * Real.pi * |β| * (k : ℝ) := by
        have := Real.pi_pos; positivity
      have hfinal : ‖∫ t in δ..(1 : ℝ), eAdd (β * t ^ k)‖ ≤
          3 * (δ ^ (k - 1))⁻¹ / (2 * Real.pi * |β| * (k : ℝ)) := by
        rw [le_div_iff₀ hden_pos]; linarith
      have hsimp : 3 * (δ ^ (k - 1))⁻¹ / (2 * Real.pi * |β| * (k : ℝ)) ≤ δ := by
        rw [div_le_iff₀ hden_pos, ← hprod_eq]
        have : 0 ≤ |β| * δ := by positivity
        nlinarith
      exact le_trans hfinal hsimp
    -- Combine part 1 + part 2: ‖v(β; 1)‖ ≤ 2 * δ ≤ 4 / (1 + |β|)^(1/k)
    have h2δ : ‖oscIntegral k 1 β‖ ≤ 2 * δ := by
      rw [hsplit]
      have := norm_add_le (∫ t in (0 : ℝ)..δ, eAdd (β * t ^ k)) (∫ t in δ..(1 : ℝ), eAdd (β * t ^ k))
      linarith
    have h1β_le : (1 + |β|) ^ (1 / (k : ℝ)) ≤ 2 * |β| ^ (1 / (k : ℝ)) := by
      have hbase : 1 + |β| ≤ 2 * |β| := by linarith
      calc
        (1 + |β|) ^ (1 / (k : ℝ)) ≤ (2 * |β|) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase h1k_pos.le
        _ = (2 : ℝ) ^ (1 / (k : ℝ)) * |β| ^ (1 / (k : ℝ)) :=
          Real.mul_rpow (by norm_num) hβ_pos.le
        _ ≤ 2 * |β| ^ (1 / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβ_pos.le _)
          calc
            (2 : ℝ) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1k_le1
            _ = 2 := Real.rpow_one 2
    have hden_pos : 0 < (1 + |β|) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hδ_mul : δ * |β| ^ (1 / (k : ℝ)) = 1 := by
      dsimp only [δ]
      rw [Real.rpow_neg hβ_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hβ_pos _).ne']
    have h2δ_le : 2 * δ ≤ 4 / (1 + |β|) ^ (1 / (k : ℝ)) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : 2 * δ * (1 + |β|) ^ (1 / (k : ℝ)) ≤ 2 * δ * (2 * |β| ^ (1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h1β_le (by positivity)
      calc
        2 * δ * (1 + |β|) ^ (1 / (k : ℝ)) ≤ 4 * (δ * |β| ^ (1 / (k : ℝ))) := by linarith
        _ = 4 := by rw [hδ_mul, mul_one]
    exact le_trans h2δ h2δ_le

/-- Scaled oscillatory integral decay: `‖v(β; P)‖ ≤ 4 * P / (1 + P^k * |β|)^(1/k)`. -/
theorem norm_oscIntegral_le {k P : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (β : ℝ) :
    ‖oscIntegral k P β‖ ≤ 4 * (P : ℝ) / (1 + (P : ℝ) ^ k * |β|) ^ (1 / (k : ℝ)) := by
  rw [oscIntegral_scaling hP β, norm_mul, Complex.norm_natCast]
  have h1 := norm_oscIntegral_unit_le hk (β * (P : ℝ) ^ k)
  have habs : |β * (P : ℝ) ^ k| = (P : ℝ) ^ k * |β| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ k), mul_comm]
  rw [habs] at h1
  calc
    (P : ℝ) * ‖oscIntegral k 1 (β * (P : ℝ) ^ k)‖
        ≤ (P : ℝ) * (4 / (1 + (P : ℝ) ^ k * |β|) ^ (1 / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg P)
    _ = 4 * (P : ℝ) / (1 + (P : ℝ) ^ k * |β|) ^ (1 / (k : ℝ)) := by ring

/-- The singular integral `J_{k, m}(ξ) = ∫_{-∞}^{∞} v(β; 1)^m e(-β ξ) dβ`. -/
noncomputable def singularIntegral (k m : ℕ) (ξ : ℝ) : ℂ :=
  ∫ β : ℝ, oscIntegral k 1 β ^ m * eAdd (-β * ξ)

/-- Helper: `β ↦ (1 + |β|)^(-4)` is integrable on `ℝ`. -/
lemma integrable_one_add_abs_pow_neg_four :
    Integrable (fun β : ℝ => ((1 + |β|) ^ 4)⁻¹) volume := by
  have h1 : Integrable (fun β : ℝ => (1 + β ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine h1.mono' (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall (fun β => ?_))
  · exact ((continuous_const.add continuous_abs).pow 4).inv₀
      (fun x => pow_ne_zero 4 (by show (1 : ℝ) + |x| ≠ 0; linarith [abs_nonneg x]))
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    have h2 : 1 + β ^ 2 ≤ (1 + |β|) ^ 2 := by
      have : |β| ^ 2 = β ^ 2 := sq_abs β
      have : 0 ≤ |β| := abs_nonneg β
      nlinarith
    have h3 : (1 + |β|) ^ 2 ≤ (1 + |β|) ^ 4 := by
      have hge1 : 1 ≤ 1 + |β| := by linarith [abs_nonneg β]
      nlinarith
    linarith

/-- Pointwise bound: `‖oscIntegral k 1 β ^ (4 * k)‖ ≤ 4^(4 * k) * ((1 + |β|)^4)⁻¹`. -/
lemma norm_oscIntegral_unit_pow_le {k : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    ‖oscIntegral k 1 β ^ (4 * k)‖ ≤ (4 : ℝ) ^ (4 * k) * ((1 + |β|) ^ 4)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [norm_pow]
  have h1 := norm_oscIntegral_unit_le hk β
  calc
    ‖oscIntegral k 1 β‖ ^ (4 * k)
        ≤ (4 / (1 + |β|) ^ (1 / (k : ℝ))) ^ (4 * k) :=
      pow_le_pow_left₀ (norm_nonneg _) h1 (4 * k)
    _ = (4 : ℝ) ^ (4 * k) / ((1 + |β|) ^ (1 / (k : ℝ))) ^ (4 * k) := div_pow _ _ _
    _ = (4 : ℝ) ^ (4 * k) * ((1 + |β|) ^ 4)⁻¹ := by
      rw [← Real.rpow_natCast ((1 + |β|) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : 1 / (k : ℝ) * ((4 * k : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast, div_eq_mul_inv]

/-- Integrability of `β ↦ oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)` on `ℝ`. -/
theorem integrable_singularIntegral_integrand {k : ℕ} (hk : 2 ≤ k) (ξ : ℝ) :
    Integrable (fun β : ℝ => oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)) volume := by
  have hcont : Continuous (fun β : ℝ => oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)) :=
    ((continuous_oscIntegral_unit k).pow (4 * k)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_neg.mul continuous_const))))
  refine (integrable_one_add_abs_pow_neg_four.const_mul ((4 : ℝ) ^ (4 * k))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun β => ?_))
  rw [norm_mul, norm_eAdd, mul_one]
  exact norm_oscIntegral_unit_pow_le hk β

/-- Tail bound for the singular integral: for `T ≥ 1`,
`‖J_{k, 4k}(ξ) - ∫_{-T}^T v(β; 1)^(4k) e(-β ξ) dβ‖ ≤ 4^(4k) / T^3`. -/
theorem singularIntegral_tail_bound {k : ℕ} (hk : 2 ≤ k) {T : ℝ} (hT : 1 ≤ T) (ξ : ℝ) :
    ‖singularIntegral k (4 * k) ξ -
        ∫ β in (-T)..T, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)‖ ≤
      (4 : ℝ) ^ (4 * k) / T ^ 3 := by
  set f : ℝ → ℂ := fun β => oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)
  have hf_int : Integrable f volume := integrable_singularIntegral_integrand hk ξ
  have hT_pos : 0 < T := by linarith
  -- Rewrite ∫_{-T}^T f as ∫ β in Set.Ioc (-T) T, f β
  have hint_eq : (∫ β in (-T)..T, f β) = ∫ β in Set.Ioc (-T) T, f β :=
    intervalIntegral.integral_of_le (by linarith)
  unfold singularIntegral
  change ‖(∫ β : ℝ, f β) - ∫ β in (-T)..T, f β‖ ≤ _
  rw [hint_eq]
  -- ∫ f - ∫_{Ioc (-T) T} f = ∫_{(Ioc (-T) T)ᶜ} f
  have hcompl : (∫ β : ℝ, f β) - (∫ β in Set.Ioc (-T) T, f β) =
      ∫ β in (Set.Ioc (-T) T)ᶜ, f β := by
    have hadd := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hf_int
    exact sub_eq_of_eq_add' hadd.symm
  rw [hcompl]
  -- Split (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T
  have hset_eq : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    by_cases hx : x ≤ -T
    · simp [hx]
    · push Not at hx; simp [hx, not_le]
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2
    linarith
  rw [hset_eq, setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  -- Bound each tail by (4^(4k) / 3) / T^3
  have hdom_int : IntegrableOn (fun β : ℝ => (4 : ℝ) ^ (4 * k) * (β ^ 4)⁻¹) (Set.Ioi T) volume := by
    have hpow_int : IntegrableOn (fun β : ℝ => β ^ (-4 : ℝ)) (Set.Ioi T) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT_pos
    refine IntegrableOn.congr_fun (hpow_int.const_mul ((4 : ℝ) ^ (4 * k))) (fun β hβ => ?_) measurableSet_Ioi
    have hβ_pos : 0 < β := lt_trans hT_pos hβ
    congr 1
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ_pos.le, Real.rpow_natCast]
  have hdom_val : ∫ β in Set.Ioi T, (4 : ℝ) ^ (4 * k) * (β ^ 4)⁻¹ = (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) := by
    rw [integral_const_mul]
    have h1 : ∫ β in Set.Ioi T, (β ^ 4)⁻¹ = ∫ β in Set.Ioi T, β ^ (-4 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun β hβ => ?_)
      have hβ_pos : 0 < β := lt_trans hT_pos hβ
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ_pos.le, Real.rpow_natCast]
    rw [h1, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT_pos]
    have hpow3 : T ^ (-4 + 1 : ℝ) = (T ^ 3)⁻¹ := by
      rw [show (-4 + 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le, Real.rpow_natCast]
    rw [hpow3]
    field_simp [hT_pos.ne']
    ring
  have hIoi_bound : ‖∫ β in Set.Ioi T, f β‖ ≤ (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) := by
    have hnorm : ‖∫ β in Set.Ioi T, f β‖ ≤ ∫ β in Set.Ioi T, ‖f β‖ :=
      norm_integral_le_integral_norm _
    have hle : ∫ β in Set.Ioi T, ‖f β‖ ≤ ∫ β in Set.Ioi T, (4 : ℝ) ^ (4 * k) * (β ^ 4)⁻¹ := by
      refine setIntegral_mono_on hf_int.norm.integrableOn hdom_int measurableSet_Ioi (fun β hβ => ?_)
      have hβ_pos : 0 < β := lt_trans hT_pos hβ
      dsimp only [f]
      rw [norm_mul, norm_eAdd, mul_one]
      refine le_trans (norm_oscIntegral_unit_pow_le hk β) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine inv_anti₀ (pow_pos hβ_pos 4) ?_
      exact pow_le_pow_left₀ hβ_pos.le (by rw [abs_of_pos hβ_pos]; linarith) 4
    linarith
  have hIic_bound : ‖∫ β in Set.Iic (-T), f β‖ ≤ (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) := by
    have hnorm : ‖∫ β in Set.Iic (-T), f β‖ ≤ ∫ β in Set.Iic (-T), ‖f β‖ :=
      norm_integral_le_integral_norm _
    -- Substitute β ↦ -β: ∫_{Iic (-T)} ‖f β‖ = ∫_{Ioi T} ‖f (-β)‖
    have hneg_eq : ∫ β in Set.Iic (-T), ‖f β‖ = ∫ β in Set.Ioi T, ‖f (-β)‖ := by
      have h1 := integral_comp_neg_Iic (f := fun β : ℝ => ‖f (-β)‖) (-T)
      simpa using h1
    rw [hneg_eq] at hnorm
    have hfn_int : IntegrableOn (fun β : ℝ => ‖f (-β)‖) (Set.Ioi T) volume :=
      (hf_int.norm.comp_neg).integrableOn
    have hle : ∫ β in Set.Ioi T, ‖f (-β)‖ ≤ ∫ β in Set.Ioi T, (4 : ℝ) ^ (4 * k) * (β ^ 4)⁻¹ := by
      refine setIntegral_mono_on hfn_int hdom_int measurableSet_Ioi (fun β hβ => ?_)
      have hβ_pos : 0 < β := lt_trans hT_pos hβ
      dsimp only [f]
      rw [norm_mul, norm_eAdd, mul_one]
      refine le_trans (norm_oscIntegral_unit_pow_le hk (-β)) ?_
      rw [abs_neg, abs_of_pos hβ_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine inv_anti₀ (pow_pos hβ_pos 4) ?_
      exact pow_le_pow_left₀ hβ_pos.le (by linarith) 4
    linarith
  have htri := norm_add_le (∫ β in Set.Iic (-T), f β) (∫ β in Set.Ioi T, f β)
  have hsum_le : (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) + (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) ≤
      (4 : ℝ) ^ (4 * k) / T ^ 3 := by
    have : 0 ≤ (4 : ℝ) ^ (4 * k) / (3 * T ^ 3) := by positivity
    linarith [show (4 : ℝ) ^ (4 * k) / T ^ 3 = 3 * ((4 : ℝ) ^ (4 * k) / (3 * T ^ 3)) by ring]
  linarith

/-- Gaussian Fourier transform identity: for `ε > 0` and `y : ℝ`,
`∫ β : ℝ, exp(-π ε β^2) * eAdd (β * y) = ε^(-1/2) * exp(-π y^2 / ε)`. -/
lemma integral_gaussian_mul_eAdd {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    (∫ β : ℝ, ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) * eAdd (β * y)) =
      (((ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * y ^ 2 / ε) : ℝ) : ℂ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set b : ℂ := ((Real.pi * ε : ℝ) : ℂ)
  have hb_re : 0 < b.re := by simp [b]; positivity
  set c : ℝ := -y / ε
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re c
  -- Show integrand = cexp(-π y^2 / ε) * cexp(-b * (β + c * I)^2)
  have hfn : ∀ β : ℝ,
      ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) * eAdd (β * y) =
        ((Real.exp (-Real.pi * y ^ 2 / ε) : ℝ) : ℂ) * Complex.exp (-b * ((β : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    intro β
    dsimp only [eAdd, b, c]
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    field_simp [hεC]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hfn]
  rw [integral_const_mul, hgauss]
  -- Simplify (π / (π * ε)) ^ (1/2 : ℂ) = (ε^(-1/2) : ℝ)
  have hdiv : (Real.pi : ℂ) / b = (((ε⁻¹ : ℝ) : ℂ)) := by
    dsimp only [b]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpiC]
  rw [hdiv]
  have hcpow : (((ε⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (((ε ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ ε⁻¹)]
    congr 1
    rw [Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  rw [hcpow, ← Complex.ofReal_mul, mul_comm]

/-- Measurability of `x ↦ ∑ i : Fin m, (x i)^k`. -/
lemma measurable_sum_pow (m k : ℕ) : Measurable (fun x : Fin m → ℝ => ∑ i : Fin m, (x i) ^ k) :=
  Finset.measurable_sum Finset.univ (fun i _ => (measurable_pi_apply i).pow_const k)

/-- Lebesgue measure restricted to `[0, 1]`. -/
private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure, Real.volume_Icc]⟩

/-- Product measure on `[0, 1]^m`. -/
private noncomputable def unitCubeMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => unitIntervalMeasure)

private instance (m : ℕ) : IsFiniteMeasure (unitCubeMeasure m) := by
  unfold unitCubeMeasure
  infer_instance

/-- Fubini + Gaussian Fourier transform identity for the mollified singular integral. -/
lemma mollifiedIntegral_eq_real (k m : ℕ) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    (∫ β : ℝ, ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) *
        (oscIntegral k 1 β ^ m * eAdd (-β * ξ))) =
      (((∫ x : Fin m → ℝ,
          ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * ((∑ i : Fin m, (x i) ^ k) - ξ) ^ 2 / ε)
          ∂(unitCubeMeasure m) : ℝ) : ℂ)) := by
  have hpow_int : ∀ β : ℝ,
      oscIntegral k 1 β ^ m =
        ∫ x : Fin m → ℝ, eAdd (β * ∑ i : Fin m, (x i) ^ k) ∂(unitCubeMeasure m) := by
    intro β
    have h1 : oscIntegral k 1 β = ∫ t : ℝ, eAdd (β * t ^ k) ∂unitIntervalMeasure := by
      unfold oscIntegral unitIntervalMeasure
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [h1]
    have hprod := MeasureTheory.integral_fintype_prod_eq_pow (μ := unitIntervalMeasure) (ι := Fin m)
      (f := fun t : ℝ => eAdd (β * t ^ k))
    rw [Fintype.card_fin] at hprod
    change (∫ t : ℝ, eAdd (β * t ^ k) ∂unitIntervalMeasure) ^ m =
      ∫ x : Fin m → ℝ, eAdd (β * ∑ i : Fin m, (x i) ^ k) ∂(Measure.pi fun _ : Fin m => unitIntervalMeasure)
    rw [← hprod]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    have he : (∏ i : Fin m, eAdd (β * (x i) ^ k)) =
        eAdd (∑ i : Fin m, β * (x i) ^ k) := by
      clear * -
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp [eAdd_zero]
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eAdd_add]
    rw [he, ← Finset.mul_sum]
  have hinner : ∀ β : ℝ,
      ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) * (oscIntegral k 1 β ^ m * eAdd (-β * ξ)) =
        ∫ x : Fin m → ℝ,
          ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) *
            eAdd (β * ((∑ i : Fin m, (x i) ^ k) - ξ)) ∂(unitCubeMeasure m) := by
    intro β
    rw [hpow_int β, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [← eAdd_add]
    congr 2; ring
  simp_rw [hinner]
  have hjoint : Integrable (Function.uncurry fun (β : ℝ) (x : Fin m → ℝ) =>
      ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) *
        eAdd (β * ((∑ i : Fin m, (x i) ^ k) - ξ))) (volume.prod (unitCubeMeasure m)) := by
    have hmeas : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        ((Real.exp (-Real.pi * ε * p.1 ^ 2) : ℝ) : ℂ) *
          eAdd (p.1 * ((∑ i : Fin m, (p.2 i) ^ k) - ξ))) := by
      refine (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.pow_const 2)))).mul ?_
      refine Complex.measurable_exp.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp
          (measurable_fst.mul (((measurable_sum_pow m k).comp measurable_snd).sub measurable_const))))
    have hg_int : Integrable (fun β : ℝ => Real.exp (-Real.pi * ε * β ^ 2)) volume := by
      have heq : (fun β : ℝ => Real.exp (-Real.pi * ε * β ^ 2)) =
          (fun β : ℝ => Real.exp (-(Real.pi * ε) * β ^ 2)) :=
        funext (fun β => congrArg Real.exp (by ring))
      rw [heq]
      exact integrable_exp_neg_mul_sq (show 0 < Real.pi * ε by positivity)
    have hconst_int : Integrable (fun _ : Fin m → ℝ => (1 : ℝ)) (unitCubeMeasure m) :=
      integrable_const (1 : ℝ)
    have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        Real.exp (-Real.pi * ε * p.1 ^ 2) * (1 : ℝ)) (volume.prod (unitCubeMeasure m)) :=
      hg_int.mul_prod hconst_int
    refine hprod_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Function.uncurry, norm_mul, norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), le_rfl]
  rw [MeasureTheory.integral_integral_swap hjoint]
  simp_rw [integral_gaussian_mul_eAdd hε]
  exact integral_ofReal

/-- Lipschitz bound on `[0, 1]`: `|a^k - b^k| ≤ k * |a - b|`. -/
lemma abs_pow_sub_pow_le_on_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [h1]
    calc
      |a * (a ^ n - b ^ n) + (a - b) * b ^ n|
          ≤ |a * (a ^ n - b ^ n)| + |(a - b) * b ^ n| := abs_add_le _ _
      _ = |a| * |a ^ n - b ^ n| + |a - b| * |b ^ n| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((n : ℝ) * |a - b|) + |a - b| * 1 := by
        have ha' : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
        have hb' : |b ^ n| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hb0 n)]; exact pow_le_one₀ hb0 hb1
        have hmul1 : |a| * |a ^ n - b ^ n| ≤ 1 * ((n : ℝ) * |a - b|) :=
          mul_le_mul ha' ih (abs_nonneg _) zero_le_one
        have hmul2 : |a - b| * |b ^ n| ≤ |a - b| * 1 :=
          mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
        linarith
      _ = ((n + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- Uniform positive lower bound on the Gaussian-mollified integral for `ξ ∈ [1, 3]` and `0 < ε ≤ 1/16`. -/
lemma mollifiedIntegral_real_ge {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ Set.Icc (1 : ℝ) 3, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 →
      c ≤ ∫ x : Fin (4 * k) → ℝ,
          ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * ((∑ i : Fin (4 * k), (x i) ^ k) - ξ) ^ 2 / ε)
          ∂(unitCubeMeasure (4 * k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set m' : ℕ := 4 * k - 1
  have hm'_eq : m' + 1 = 4 * k := by omega
  have hm'_ge7 : (7 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : 7 ≤ m')
  set r_lo : ℝ := (1 / (8 * (k : ℝ))) ^ (1 / (k : ℝ))
  set r_hi : ℝ := (1 / 2 : ℝ) ^ (1 / (k : ℝ))
  have hr_lo_pos : 0 < r_lo := Real.rpow_pos_of_pos (by positivity) _
  have hr_hi_lt1 : r_hi < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set δ : ℝ := min (r_lo / 2) (min ((1 - r_hi) / 2) (1 / (16 * (k : ℝ) * (m' : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have hδ_le1 : δ ≤ r_lo / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - r_hi) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le3 : δ ≤ 1 / (16 * (k : ℝ) * (m' : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := (2 * Real.exp (-Real.pi) / (k : ℝ)) * (2 * δ) ^ m'
  refine ⟨c, by positivity, fun ξ hξ ε hε hε_le => ?_⟩
  let eFin : Fin (m' + 1) ≃ Fin (4 * k) := finCongr hm'_eq
  have hmp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (4 * k) => ℝ) eFin)
      (unitCubeMeasure (m' + 1)) (unitCubeMeasure (4 * k)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (4 * k) => unitIntervalMeasure) eFin
  have hmp2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) 0)
      (unitCubeMeasure (m' + 1)) (unitIntervalMeasure.prod (unitCubeMeasure m')) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => unitIntervalMeasure) 0
  let G : ℝ → ℝ := fun u => ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * u ^ 2 / ε)
  have hG_nonneg : ∀ u, 0 ≤ G u := fun u => by dsimp only [G]; positivity
  have hrew1 : (∫ x : Fin (4 * k) → ℝ, G ((∑ i : Fin (4 * k), (x i) ^ k) - ξ) ∂(unitCubeMeasure (4 * k))) =
      ∫ x : Fin (m' + 1) → ℝ, G ((∑ i : Fin (m' + 1), (x i) ^ k) - ξ) ∂(unitCubeMeasure (m' + 1)) := by
    rw [← hmp1.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    apply congrArg G
    apply congrArg (fun z => z - ξ)
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [MeasurableEquiv.piCongrLeft]
  have hG_int : Integrable (fun p : ℝ × (Fin m' → ℝ) =>
      G (p.1 ^ k + (∑ j : Fin m', (p.2 j) ^ k) - ξ)) (unitIntervalMeasure.prod (unitCubeMeasure m')) := by
    have hG_meas : Measurable (fun p : ℝ × (Fin m' → ℝ) =>
        G (p.1 ^ k + (∑ j : Fin m', (p.2 j) ^ k) - ξ)) := by
      dsimp only [G]
      exact measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul
          ((((measurable_fst.pow_const k).add ((measurable_sum_pow m' k).comp measurable_snd)).sub measurable_const).pow_const 2)).div_const ε))
    have hconst_prod : Integrable (fun _ : ℝ × (Fin m' → ℝ) => ε ^ (-(1 / 2 : ℝ)))
        (unitIntervalMeasure.prod (unitCubeMeasure m')) :=
      integrable_const (ε ^ (-(1 / 2 : ℝ)))
    refine hconst_prod.mono' hG_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp1 : Real.exp (-Real.pi * (p.1 ^ k + ∑ j, (p.2 j) ^ k - ξ) ^ 2 / ε) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ Real.pi * (p.1 ^ k + ∑ j, (p.2 j) ^ k - ξ) ^ 2 / ε := by
        have := Real.pi_pos; positivity
      have hneg : -Real.pi * (p.1 ^ k + ∑ j, (p.2 j) ^ k - ξ) ^ 2 / ε =
          -(Real.pi * (p.1 ^ k + ∑ j, (p.2 j) ^ k - ξ) ^ 2 / ε) := by ring
      linarith
    calc
      ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * (p.1 ^ k + ∑ j, (p.2 j) ^ k - ξ) ^ 2 / ε)
          ≤ ε ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = ε ^ (-(1 / 2 : ℝ)) := mul_one _
  have hrew2 : (∫ x : Fin (m' + 1) → ℝ, G ((∑ i : Fin (m' + 1), (x i) ^ k) - ξ) ∂(unitCubeMeasure (m' + 1))) =
      ∫ y : Fin m' → ℝ, (∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure)
        ∂(unitCubeMeasure m') := by
    have hcomp := hmp2.symm.integral_comp'
      (g := fun x : Fin (m' + 1) → ℝ => G ((∑ i : Fin (m' + 1), (x i) ^ k) - ξ))
    rw [← hcomp]
    have hG_eq : (fun p : ℝ × (Fin m' → ℝ) =>
        G ((∑ i : Fin (m' + 1), ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) 0).symm p i) ^ k) - ξ)) =
        fun p : ℝ × (Fin m' → ℝ) => G (p.1 ^ k + (∑ j : Fin m', (p.2 j) ^ k) - ξ) := by
      funext ⟨t, y⟩
      congr 2
      rw [Fin.sum_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove]
    rw [hG_eq]
    exact MeasureTheory.integral_prod_symm _ hG_int
  change c ≤ ∫ x : Fin (4 * k) → ℝ, G ((∑ i : Fin (4 * k), (x i) ^ k) - ξ) ∂(unitCubeMeasure (4 * k))
  rw [hrew1, hrew2]
  -- Restrict outer integral to box B = [c₀ - δ, c₀ + δ]^m' ⊆ [0, 1]^m'
  set c₀ : ℝ := ((ξ - 1 / 2) / (m' : ℝ)) ^ (1 / (k : ℝ))
  have hξ1 : 1 ≤ ξ := hξ.1
  have hξ3 : ξ ≤ 3 := hξ.2
  have hfrac_lo : 1 / (8 * (k : ℝ)) ≤ (ξ - 1 / 2) / (m' : ℝ) := by
    have hm'_le : (m' : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : m' ≤ 4 * k)
    have h1 : (1 / 2 : ℝ) / (4 * (k : ℝ)) ≤ (ξ - 1 / 2) / (m' : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show (1 / 2 : ℝ) / (4 * (k : ℝ)) = 1 / (8 * (k : ℝ)) by ring]
  have hfrac_hi : (ξ - 1 / 2) / (m' : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hfrac_nonneg : 0 ≤ (ξ - 1 / 2) / (m' : ℝ) := div_nonneg (by linarith) (by positivity)
  have hc₀_lo : r_lo ≤ c₀ := Real.rpow_le_rpow (by positivity) hfrac_lo (by positivity)
  have hc₀_hi : c₀ ≤ r_hi := Real.rpow_le_rpow hfrac_nonneg hfrac_hi (by positivity)
  have hc₀_pow : c₀ ^ k = (ξ - 1 / 2) / (m' : ℝ) := by
    dsimp only [c₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfrac_nonneg]
    have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
    rw [this, Real.rpow_one]
  set B : Set (Fin m' → ℝ) := Set.univ.pi (fun _ : Fin m' => Set.Icc (c₀ - δ) (c₀ + δ))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hIcc_sub : Set.Icc (c₀ - δ) (c₀ + δ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1, hc₀_lo, hδ_le1, hr_lo_pos], by linarith [ht.2, hc₀_hi, hδ_le2, hr_hi_lt1]⟩
  have hinner_ge : ∀ y ∈ B, 2 * Real.exp (-Real.pi) / (k : ℝ) ≤
      ∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure := by
    intro y hy
    set u₀ : ℝ := ξ - ∑ j : Fin m', (y j) ^ k
    have hu₀_diff : |u₀ - 1 / 2| ≤ 1 / 16 := by
      have hsum_c₀ : ∑ _j : Fin m', c₀ ^ k = ξ - 1 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₀_pow]
        field_simp [show (m' : ℝ) ≠ 0 by positivity]
      have heq : u₀ - 1 / 2 = ∑ j : Fin m', (c₀ ^ k - (y j) ^ k) := by
        rw [Finset.sum_sub_distrib, hsum_c₀]; dsimp only [u₀]; ring
      rw [heq]
      calc
        |∑ j : Fin m', (c₀ ^ k - (y j) ^ k)|
            ≤ ∑ j : Fin m', |c₀ ^ k - (y j) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m', (k : ℝ) * δ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hyj : y j ∈ Set.Icc (c₀ - δ) (c₀ + δ) := hy j (Set.mem_univ j)
          have hyj01 : y j ∈ Set.Icc (0 : ℝ) 1 := hIcc_sub hyj
          have hc₀01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hdiff : |c₀ - y j| ≤ δ := abs_le.mpr ⟨by linarith [hyj.2], by linarith [hyj.1]⟩
          exact le_trans (abs_pow_sub_pow_le_on_unit hc₀01.1 hc₀01.2 hyj01.1 hyj01.2 k)
            (mul_le_mul_of_nonneg_left hdiff hk_pos.le)
        _ = (m' : ℝ) * ((k : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 1 / 16 := by
          have h1 := mul_le_mul_of_nonneg_left hδ_le3 (show 0 ≤ (m' : ℝ) * (k : ℝ) by positivity)
          have h2 : (m' : ℝ) * (k : ℝ) * (1 / (16 * (k : ℝ) * (m' : ℝ))) = 1 / 16 := by
            field_simp [hk_pos.ne', show (m' : ℝ) ≠ 0 by positivity]
          linarith
    have hu₀_lo : 1 / 4 ≤ u₀ := by linarith [(abs_le.mp hu₀_diff).1]
    have hu₀_hi : u₀ ≤ 3 / 4 := by linarith [(abs_le.mp hu₀_diff).2]
    set s : ℝ := Real.sqrt ε
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
    have hs_le : s ≤ 1 / 4 := by
      have h1 : Real.sqrt ε ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hε_le
      have h2 : Real.sqrt (1 / 16) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    set a : ℝ := (u₀ - s) ^ (1 / (k : ℝ))
    set b : ℝ := (u₀ + s) ^ (1 / (k : ℝ))
    have hus_lo : 0 ≤ u₀ - s := by linarith
    have hus_hi : u₀ + s ≤ 1 := by linarith
    have ha0 : 0 ≤ a := Real.rpow_nonneg hus_lo _
    have hb1 : b ≤ 1 := Real.rpow_le_one (by linarith) hus_hi (by positivity)
    have hab : a ≤ b := Real.rpow_le_rpow hus_lo (by linarith) (by positivity)
    have ha_pow : a ^ k = u₀ - s := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hus_lo]
      have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
      rw [this, Real.rpow_one]
    have hb_pow : b ^ k = u₀ + s := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
      rw [this, Real.rpow_one]
    have hba_ge : 2 * s / (k : ℝ) ≤ b - a := by
      have hlip := abs_pow_sub_pow_le_on_unit (le_trans ha0 hab) hb1 ha0 (le_trans hab hb1) k
      rw [abs_of_nonneg (by linarith : 0 ≤ b ^ k - a ^ k), abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
      rw [div_le_iff₀ hk_pos]; linarith
    have hG_ge_ab : ∀ t ∈ Set.Icc a b,
        ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi) ≤ G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) := by
      intro t ht
      have heq_u : t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ = t ^ k - u₀ := by dsimp only [u₀]; ring
      rw [heq_u]
      dsimp only [G]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.exp_le_exp]
      have htk_lo : u₀ - s ≤ t ^ k := by linarith [pow_le_pow_left₀ ha0 ht.1 k]
      have htk_hi : t ^ k ≤ u₀ + s := by linarith [pow_le_pow_left₀ (le_trans ha0 ht.1) ht.2 k]
      have hsq : (t ^ k - u₀) ^ 2 ≤ ε := by
        have h1 : |t ^ k - u₀| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : (t ^ k - u₀) ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs (t ^ k - u₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [Real.sq_sqrt hε.le] at h2
      have hdiv_le1 : (t ^ k - u₀) ^ 2 / ε ≤ 1 := (div_le_one hε).mpr hsq
      have hpi_pos := Real.pi_pos
      have : -Real.pi * (t ^ k - u₀) ^ 2 / ε = -Real.pi * ((t ^ k - u₀) ^ 2 / ε) := by ring
      rw [this]; nlinarith
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
    have hG_int_ν : Integrable (fun t : ℝ => G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ)) unitIntervalMeasure := by
      have hcont : Continuous (fun t : ℝ => G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ)) := by
        dsimp only [G]; fun_prop
      exact hcont.continuousOn.integrableOn_Icc
    have hstep1 : ∫ t in Set.Icc a b, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure ≤
        ∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure :=
      setIntegral_le_integral hG_int_ν (Filter.Eventually.of_forall (fun t => hG_nonneg _))
    have hstep2 : ∫ t in Set.Icc a b, (ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi)) ∂unitIntervalMeasure ≤
        ∫ t in Set.Icc a b, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure :=
      setIntegral_mono_on (integrable_const _).integrableOn hG_int_ν.integrableOn measurableSet_Icc hG_ge_ab
    have hvol_ab : (unitIntervalMeasure (Set.Icc a b)).toReal = b - a := by
      unfold unitIntervalMeasure
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub_ab,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ab] at hstep2
    have hs_cancel : s * ε ^ (-(1 / 2 : ℝ)) = 1 := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hε.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hε _).ne']
    have hfinal : 2 * Real.exp (-Real.pi) / (k : ℝ) ≤ (b - a) * (ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi)) := by
      calc
        2 * Real.exp (-Real.pi) / (k : ℝ)
            = (2 * (s * ε ^ (-(1 / 2 : ℝ))) * Real.exp (-Real.pi)) / (k : ℝ) := by
              rw [hs_cancel, mul_one]
        _ = (2 * s / (k : ℝ)) * (ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi)) := by ring
        _ ≤ (b - a) * (ε ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi)) :=
          mul_le_mul_of_nonneg_right hba_ge (by positivity)
    linarith
  have houter_int : Integrable (fun y : Fin m' → ℝ =>
      ∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure) (unitCubeMeasure m') :=
    hG_int.integral_prod_right
  have hstep_B1 : ∫ y in B, (∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure)
        ∂(unitCubeMeasure m') ≤
      ∫ y : Fin m' → ℝ, (∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure)
        ∂(unitCubeMeasure m') :=
    setIntegral_le_integral houter_int
      (Filter.Eventually.of_forall (fun y => integral_nonneg (fun t => hG_nonneg _)))
  have hstep_B2 : ∫ y in B, (2 * Real.exp (-Real.pi) / (k : ℝ)) ∂(unitCubeMeasure m') ≤
      ∫ y in B, (∫ t : ℝ, G (t ^ k + (∑ j : Fin m', (y j) ^ k) - ξ) ∂unitIntervalMeasure)
        ∂(unitCubeMeasure m') :=
    setIntegral_mono_on (integrable_const _).integrableOn houter_int.integrableOn hB_meas hinner_ge
  have hvol_B : (unitCubeMeasure m' B).toReal = (2 * δ) ^ m' := by
    unfold unitCubeMeasure
    dsimp only [B]
    rw [Measure.pi_pi]
    have hmeas_one : unitIntervalMeasure (Set.Icc (c₀ - δ) (c₀ + δ)) = ENNReal.ofReal (2 * δ) := by
      unfold unitIntervalMeasure
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hIcc_sub, Real.volume_Icc]
      congr 1; ring
    simp_rw [hmeas_one]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_B] at hstep_B2
  dsimp only [c]
  linarith

/-- Uniform positivity and reality of the Waring singular integral `J_{k, 4k}(ξ)` for `ξ ∈ [1, 3]`. -/
theorem exists_singularIntegral_re_pos {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ Set.Icc (1 : ℝ) 3,
      c ≤ (singularIntegral k (4 * k) ξ).re ∧ (singularIntegral k (4 * k) ξ).im = 0 := by
  obtain ⟨c, hc_pos, hreal_ge⟩ := mollifiedIntegral_real_ge hk
  refine ⟨c, hc_pos, fun ξ hξ => ?_⟩
  let J : ℝ → ℂ := fun ε =>
    ∫ β : ℝ, ((Real.exp (-Real.pi * ε * β ^ 2) : ℝ) : ℂ) *
      (oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ))
  have hJ_tendsto : Filter.Tendsto (fun n : ℕ => J (1 / ((n + 16 : ℕ) : ℝ)))
      Filter.atTop (nhds (singularIntegral k (4 * k) ξ)) := by
    unfold singularIntegral
    refine tendsto_integral_of_dominated_convergence
      (bound := fun β : ℝ => (4 : ℝ) ^ (4 * k) * ((1 + |β|) ^ 4)⁻¹) ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun β : ℝ =>
          ((Real.exp (-Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2) : ℝ) : ℂ) *
            (oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ))) := by
        have h1 := continuous_oscIntegral_unit k
        unfold eAdd; fun_prop
      exact hcont.aestronglyMeasurable
    · exact integrable_one_add_abs_pow_neg_four.const_mul ((4 : ℝ) ^ (4 * k))
    · intro n
      refine Filter.Eventually.of_forall (fun β => ?_)
      rw [norm_mul, norm_mul, norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hexp_le1 : Real.exp (-Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2 := by
          have := Real.pi_pos; positivity
        linarith
      calc
        Real.exp (-Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2) * ‖oscIntegral k 1 β ^ (4 * k)‖
            ≤ 1 * ‖oscIntegral k 1 β ^ (4 * k)‖ := mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg _)
        _ = ‖oscIntegral k 1 β ^ (4 * k)‖ := one_mul _
        _ ≤ (4 : ℝ) ^ (4 * k) * ((1 + |β|) ^ 4)⁻¹ := norm_oscIntegral_unit_pow_le hk β
    · refine Filter.Eventually.of_forall (fun β => ?_)
      have h0 : Filter.Tendsto (fun n : ℕ => -Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2)
          Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n + 16 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 16))
        simpa using (hinv.const_mul (-Real.pi)).mul_const (β ^ 2)
      have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2))
          Filter.atTop (nhds 1) := by
        have hcomp := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at hcomp
        exact hcomp
      have hexp_t : Filter.Tendsto (fun n : ℕ => ((Real.exp (-Real.pi * (1 / ((n + 16 : ℕ) : ℝ)) * β ^ 2) : ℝ) : ℂ))
          Filter.atTop (nhds (1 : ℂ)) := by
        have hcomp := (Complex.continuous_ofReal.tendsto 1).comp h1
        rw [Complex.ofReal_one] at hcomp
        exact hcomp
      have hmul := hexp_t.mul_const (oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ))
      rw [one_mul] at hmul
      exact hmul
  have hJ_re_im : ∀ n : ℕ, c ≤ (J (1 / ((n + 16 : ℕ) : ℝ))).re ∧ (J (1 / ((n + 16 : ℕ) : ℝ))).im = 0 := by
    intro n
    have hε_pos : (0 : ℝ) < 1 / ((n + 16 : ℕ) : ℝ) := by positivity
    have hε_le : 1 / ((n + 16 : ℕ) : ℝ) ≤ 1 / 16 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (by omega : 16 ≤ n + 16)
    dsimp only [J]
    rw [mollifiedIntegral_eq_real k (4 * k) hε_pos ξ, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hreal_ge ξ hξ _ hε_pos hε_le, rfl⟩
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hJ_tendsto) ?_
    exact Filter.Eventually.of_forall (fun n => (hJ_re_im n).1)
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hJ_tendsto) ?_
    refine tendsto_const_nhds.congr' ?_
    exact Filter.Eventually.of_forall (fun n => (hJ_re_im n).2.symm)

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
