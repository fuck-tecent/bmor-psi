import Conjectures.Goldbach.AlreadFourTerm.Geometry.PowerOfTwoOrders3

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

section
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w818691
theorem w956032 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (x y: F): N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h
theorem w752687 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (δ: F → F) (hδ: w755224 N δ) (s: F) (hs: N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹)^2*δ s) ≤ N 2 := by
  obtain ⟨hL14, hmul, -⟩ := hδ
  have h1: N (1: F) = 1 := N.map_one
  have hr: N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0: (1 - s: F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2: 0 ≤ N 2 := N.nonneg 2
  have hL229: δ 0 = 0 := by
    have := hL14 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have hL127: N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg: N (δ (-s)+δ s) ≤ N 2 := by
    have := hL14 s (-s)
    rw [add_neg_cancel, hL229, N.map_neg, max_self] at this
    have e: δ (-s)+δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub: N (δ (1 - s)+δ s) ≤ N 2 := by
    have := hL14 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e: δ (1 - s)+δ s = (δ (1 - s) - δ 1 - δ (-s))+δ 1+(δ (-s)+δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this hL127)) hneg)
  have hL65: N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr: (1 - s)⁻¹*(1 - s) = 1 := inv_mul_cancel₀ hr0
  have hL131 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, hL65, hr, mul_one, mul_one] at hL131
  have e: δ (1 - s)⁻¹ - ((1 - s)⁻¹)^2*δ s = (1 - s)⁻¹*(δ 1 -
      (δ 1 - (1 - s)⁻¹*δ (1 - s) - (1 - s)*δ (1 - s)⁻¹) - (1 - s)⁻¹*(δ (1 - s)+δ s)) := by
    linear_combination (-δ (1 - s)⁻¹)*hρr
  rw [e, N.map_mul, hL65, one_mul]
  refine (w956032 N hN _ _).trans (max_le ((w956032 N hN _ _).trans
    (max_le hL127 hL131)) ?_)
  rw [N.map_mul, hL65, one_mul]; exact hsub
theorem w466543 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (δ: F → F) (hδ: w755224 N δ) (T s: F) (hs: N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T*δ s / (1 - s)^2) ≤ N 2*N T := by
  obtain ⟨hr, hρ⟩ := w752687 N hN δ hδ s hs
  have hL65: N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [hL65, mul_one] at hm
  have e: δ (T / (1 - s)) - δ T / (1 - s) - T*δ s / (1 - s)^2 =
      (δ (T*(1 - s)⁻¹) - T*δ (1 - s)⁻¹ - (1 - s)⁻¹*δ T) +
        T*(δ (1 - s)⁻¹ - ((1 - s)⁻¹)^2*δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)
theorem w105297 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (c: F) (hu: ∀ i, u i ≠ 0) (hl: lam D u ≠ 0)
    (h2: (2: F) ≠ 0) :
    w281531 D δ u c = δ (w563421 D u) - δ (u 1 / u 3) / (u 1 / u 3)*(v930430 D u c - w563421 D u) +
      c*w563421 D u*(δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA: u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU: u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL: D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have hL64: D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj: c*w563421 D u*2*w721339 D δ u = c*w563421 D u*(δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3)*(c*w563421 D u^2) := by
    simp only [w721339, jjImpl, symbol, w563421, lam, subringIdentity]
    field_simp
  simp only [w281531, v930430]
  rw [hj]
  ring
theorem w602501 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (b: Fin 4 → F) (c' : F) (hb: ∀ i, b i ≠ 0) (hl: lam D b ≠ 0)
    (ht: N (subringIdentity D (b 2 / b 3) / lam D b) < 1) (hc: N c' ≤ 1) (h2: (2: F) ≠ 0) :
    N (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c' - w281531 D δ b c' / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
        w563421 D b*w392675 D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) /
          (1 - subringIdentity D (b 2 / b 3) / lam D b)^2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c' - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) ≤
      N 2*max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have hL97 := hb 2; have hL113 := hb 3
  have s0: (b ∘ Equiv.swap (2: Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1: (b ∘ Equiv.swap (2: Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have hL167: (b ∘ Equiv.swap (2: Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := w752687 N hN δ hδ _ ht
  have hr0: (1 - subringIdentity D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨hL44, hZ2⟩ := (w840019 D δ b c' hb hl).2.2.1 hr0
  have hbs: ∀ i, (b ∘ Equiv.swap (2: Fin 4) 3) i ≠ 0 := fun i => hb _
  have hL56: b 1 / b 3 = b 1 / b 2*(b 2 / b 3) := by field_simp
  have hL222: lam D (b ∘ Equiv.swap (2: Fin 4) 3) =
      lam D b*(1 - subringIdentity D (b 2 / b 3) / lam D b) := by
    have hL64: D (b 1 / b 3) = b 1 / b 2*D (b 2 / b 3)+b 2 / b 3*D (b 1 / b 2) := by
      rw [hL56, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b*(1 - subringIdentity D (b 2 / b 3) / lam D b) = lam D b - subringIdentity D (b 2 / b 3) by
      field_simp]
    simp only [lam, subringIdentity, s1, hL167]
    rw [hL64, hL56]
    field_simp
    ring
  have hL235: lam D (b ∘ Equiv.swap (2: Fin 4) 3) ≠ 0 := by
    rw [hL222]; exact mul_ne_zero hl hr0
  have hL132 := w105297 D δ _ c' hbs hL235 h2
  rw [s0, s1, hL167] at hL132
  have hyc := w105297 D δ b c' hb hl h2
  have hε: N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have hL264: b 1 / b 2 ≠ 0 := div_ne_zero hB1 hL97
    have w573381: b 2 / b 3 ≠ 0 := div_ne_zero hL97 hL113
    have hU: b 1 / b 3 ≠ 0 := div_ne_zero hB1 hL113
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← hL56, ← N.map_mul, ← hL56] at hm
    have e: δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2*δ (b 2 / b 3) -
          b 2 / b 3*δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [hL56]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := w466543 N hN δ hδ (w563421 D b) _ ht
  have hZT: N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c' -
      w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤
      max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c')) := by
    refine (w956032 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have hL107: D (b 2 / b 3) = subringIdentity D (b 2 / b 3) / lam D b*lam D b*(b 2 / b 3) := by
    simp only [subringIdentity]; field_simp
  have key: w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c' -
      w281531 D δ b c' / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
      w563421 D b*w392675 D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) /
        (1 - subringIdentity D (b 2 / b 3) / lam D b)^2 -
      w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c' - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) =
      (δ (w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) -
        δ (w563421 D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
        w563421 D b*δ (subringIdentity D (b 2 / b 3) / lam D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)^2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c' - w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) := by
    rw [hL132, hyc, hL44, hZ2]
    simp only [w392675]
    rw [show subringIdentity D (b 1 / b 3) = lam D b from rfl, hL107]
    generalize δ (w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) = w402706
    generalize δ (subringIdentity D (b 2 / b 3) / lam D b) = w460061
    generalize D (subringIdentity D (b 2 / b 3) / lam D b) = w826686
    generalize δ (b 1 / b 2) = w714907
    generalize δ (b 1 / b 3) = w098115
    generalize δ (b 2 / b 3) = w431165
    generalize δ (b 0 / b 1) = w675595
    generalize δ (w563421 D b) = w277076
    generalize v930430 D b c' = w065886 at *
    generalize w563421 D b = T at *
    generalize subringIdentity D (b 2 / b 3) / lam D b = w144969 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := w956032 N hN _ _
    _ ≤ N 2*max (N (w563421 D b)) (N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)
theorem w851242 (x t θ: ℝ) (ht: 0 ≤ t) (hθ: 0 ≤ θ)
    (h: x^7 ≤ max (t^7*(θ^2)^4) ((θ^2)^7)): x ≤ w927159 t θ*θ := by
  have hr: (θ^(1 / 7: ℝ))^7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0: 0 ≤ θ^(1 / 7: ℝ) := Real.rpow_nonneg hθ _
  have hL62: t*θ^(1 / 7: ℝ) ≤ w927159 t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL123: θ ≤ w927159 t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL39: 0 ≤ w927159 t θ := le_trans hθ hL123
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg hL39 hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t^7*(θ^2)^4 = (t*θ^(1 / 7: ℝ)*θ)^7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (w927159 t θ*θ)^7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right hL62 hθ) 7
  · calc (θ^2)^7 = (θ*θ)^7 := by ring
      _ ≤ (w927159 t θ*θ)^7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right hL123 hθ) 7
theorem w130806 (a m T P Q: ℝ) (ha0: 0 ≤ a) (ha: a ≤ 1) (hm0: 0 < m) (hm: m ≤ 1)
    (hT: 0 ≤ T) (hP: 0 ≤ P) (hQ: 0 ≤ Q) (h: a*T^7 ≤ max (P / m^3) Q) :
    (a*m^2)^7*T^28 ≤ max P Q^4 := by
  have hL120: 0 ≤ m := hm0.le
  have hL219: 0 ≤ a*T^7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1: ∀ k: ℕ, a^3*m^k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ hL120 hm) (pow_nonneg hL120 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m^3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a*m^2)^7*T^28 = (a*T^7)^4*(a^3*m^14) := by ring
      _ ≤ Q^4*1 := mul_le_mul (pow_le_pow_left₀ hL219 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q^4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a*T^7*m^3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg hL120 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a*m^2)^7*T^28 = (a*T^7*m^3)^4*(a^3*m^2) := by ring
      _ ≤ P^4*1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q^4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4
theorem w970892 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (b: Fin 4 → F) (Θ: Γ) (hb: ∀ i, b i ≠ 0)
    (hb01: b 0+b 1 ≠ 0) (hl: lam D b ≠ 0) (h2: w 2 < 1) (hΘ: Θ ≠ 0) (hL32: Θ < 1)
    (hL175: (2: F) ≠ 0) (hs: w (b 0) ≤ w (b 1)) (h3: w (b 3) = maxCoordinateValuation w b) (hH: SubDegLowFlagData D w δ b Θ)
    (hL90: primrecSucc Θ = 0) :
    Real.sqrt (v115716 Θ)^2 ≤ v115716 (w (b 1)) / v115716 (w (b 3)) ∧
    v115716 (w ((b 0+b 1) / b 3)) ≤ w927159 (v115716 (w 2)) (Real.sqrt (v115716 Θ))*Real.sqrt (v115716 Θ) ∧
    wt w b*v115716 (w (w563421 D b)) ≤ w927159 (v115716 (w 2)) (Real.sqrt (v115716 Θ))*Real.sqrt (v115716 Θ) ∧
    v115716 (w (b 0 / b 1))^2*v115716 (w (w721339 D δ b))^14 ≤ max (v115716 (w 2)^7) (v115716 (w (b 0 / b 1))^2) ∧
    (v115716 (w (b 0)) = v115716 (w (b 1)) → v115716 (w (w563421 D b)) < 1) ∧
    (v115716 (w (b 0+b 1)) < v115716 (w (b 1)) →
      v115716 (w (w392675 D δ (b 1 / b 3) ((b 0+b 1) / b 3))) =
        v115716 (w 2)*Real.sqrt (v115716 Θ)*Real.sqrt (v115716 (w (b 1)) / v115716 (w (b 3)))) := by
  obtain ⟨hmul, w157548, w462571, hnn, hz, hmono, hlt, hmax, -, hL18, -, -, -, hnA, -⟩ := w921634
  obtain ⟨H1, H2, w478572, w836303, w678560⟩ := hH h3
  have hw: ∀ x: F, x ≠ 0 → 0 < v115716 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have hL155: v115716 1 = 1 := by simpa using w462571 1 0
  have hL92: 0 < v115716 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have hL91: Real.sqrt (v115716 Θ)^2 = v115716 Θ := Real.sq_sqrt (hnn _)
  have hL52: 0 ≤ Real.sqrt (v115716 Θ) := Real.sqrt_nonneg _
  have hL0: 0 ≤ v115716 (w 2) := hnn _
  have hL3: v115716 (w 2) ≤ 1 := hL155 ▸ hmono _ _ h2.le
  have hL86: primrecSucc (1: Γ) = 0 := by simp [primrecSucc]; rfl
  have hL169: v115716 Θ < 1 := by
    by_contra hc
    have h1: (1: Γ) ≤ Θ :=
      hL18 1 Θ one_ne_zero hΘ (by rw [hL90, hL86]) (by rw [hL155]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 hL32) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB: v115716 (w (b 0)) ≤ v115716 (w (b 1)) := hmono _ _ hs
  have hBC: v115716 (w (b 1)) ≤ v115716 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm: v115716 (w (b 1 / b 3)) = v115716 (w (b 1)) / v115716 (w (b 3)) := by rw [map_div₀, w157548]
  have hL154: v115716 Θ ≤ v115716 (w (b 1)) / v115716 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0: 0 < v115716 (w (b 1)) / v115716 (w (b 3)) := div_pos hB hC
  have hm1: v115716 (w (b 1)) / v115716 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0: 0 ≤ v115716 (w (b 0)) / v115716 (w (b 1)) := (div_pos hA hB).le
  have hL215: v115716 (w (b 0)) / v115716 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have hL81 := hmono _ _ w478572
  simp only [map_mul, map_div₀, map_pow, hmul, w157548, w462571, hmax] at hL81
  have hL58: 0 ≤ v115716 (w (w563421 D b)) := hnn _
  refine ⟨by rw [hL91]; exact hL154, ?_, ?_, ?_, ?_, ?_⟩
  · have hL99 := hmono _ _ H2
    simp only [hmul, w462571, hmax] at hL99
    rw [← hL91] at hL99
    exact w851242 _ _ _ hL0 hL52 hL99
  · have hL263: 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have hL223: wt w b^4 =
        v115716 (w (b 0)) / v115716 (w (b 1))*(v115716 (w (b 1)) / v115716 (w (b 3)))^2 := by
      have e1: ((v115716 (w (b 0))*v115716 (w (b 1)))^(1 / 4: ℝ))^4 =
          v115716 (w (b 0))*v115716 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2: (v115716 (w (b 3))^(1 / 2: ℝ))^2 = v115716 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have w694113: (v115716 (w (b 3))^(1 / 2: ℝ))^4 = v115716 (w (b 3))^2 := by
        calc _ = ((v115716 (w (b 3))^(1 / 2: ℝ))^2)^2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, w694113]
      field_simp
    have key := w130806 _ _ _ (v115716 (w 2)^7*(Real.sqrt (v115716 Θ)^2)^4)
      ((Real.sqrt (v115716 Θ)^2)^7) ha0 hL215 hm0 hm1 hL58 (by positivity) (by positivity)
      (by rw [hL91]; exact hL81)
    rw [← hL223] at key
    apply w851242 _ _ _ hL0 hL52
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b*v115716 (w (w563421 D b)))^7)^4 = (wt w b^4)^7*v115716 (w (w563421 D b))^28 := by
          ring
      _ ≤ _ := key
  · have hL164 := hmono _ _ w836303
    simp only [map_mul, map_pow, hmul, w462571, hmax] at hL164
    exact hL164
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at hL81
    by_contra hc
    have h1: 1 ≤ v115716 (w (w563421 D b))^7 := one_le_pow₀ (not_lt.1 hc)
    have hL256: v115716 Θ^3 ≤ (v115716 (w (b 1)) / v115716 (w (b 3)))^3 := pow_le_pow_left₀ hL92.le hL154 3
    have hP: v115716 (w 2)^7*v115716 Θ^4 / (v115716 (w (b 1)) / v115716 (w (b 3)))^3 < 1 := by
      calc v115716 (w 2)^7*v115716 Θ^4 / (v115716 (w (b 1)) / v115716 (w (b 3)))^3
          ≤ v115716 (w 2)^7*v115716 Θ^4 / v115716 Θ^3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hL256
        _ = v115716 (w 2)^7*v115716 Θ := by field_simp
        _ ≤ 1*v115716 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ hL0 hL3) hL92.le
        _ < 1 := by rw [one_mul]; exact hL169
    have hQ: v115716 Θ^7 < 1 := pow_lt_one₀ hL92.le hL169 (by norm_num)
    exact absurd (h1.trans hL81) (not_le.2 (max_lt hP hQ))
  · intro hL4
    have hw01 := hlt _ _ hL4
    simp only [hw01, ↓reduceIte] at w678560
    have hC' := (w840019 D δ b 0 hb hl).2.2.2 hb01
    have hL34: w392675 D δ (b 1 / b 3) ((b 0+b 1) / b 3) =
        -(2*(b 1*nonnegativeMaxNonnegative D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX: v115716 (w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)) =
        Real.sqrt (v115716 Θ)*Real.sqrt (v115716 (w (b 1)) / v115716 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← w678560, w462571, Real.sqrt_sq (hnn _)]
    rw [hL34, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]
theorem w335360 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (a b: F) (r: ℝ) (ha: N a ≤ r) (hb: N (b - a) ≤ r): N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)
theorem w283058 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (a b: F) (r: ℝ) (ha: N a ≤ r) (hb: N b ≤ r): N (a+b) ≤ r :=
  (hN a b).trans (max_le ha hb)
theorem w386474 (a b: ℝ) (ha: a ≤ 1) (hL85: 0 ≤ b) (hb: b ≤ 1): a*b ≤ 1 :=
  (mul_le_mul ha hb hL85 zero_le_one).trans_eq (one_mul 1)
theorem w871915 (t θ: ℝ) (hL3: t < 1) (hθ: 0 < θ) (hL25: θ < 1) (hL0: 0 ≤ t) :
    0 < w927159 t θ ∧ w927159 t θ < 1 ∧ t^2 ≤ w927159 t θ ∧ θ ≤ w927159 t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7: θ^(1 / 7: ℝ) ≤ 1 := Real.rpow_le_one hθ.le hL25.le (by norm_num)
  have hL270: 0 ≤ θ^(1 / 7: ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), hL25,
    hL0⟩
  unfold w927159
  refine max_lt (max_lt ?_ hL25) hL3
  nlinarith [mul_le_mul_of_nonneg_left h7 hL0]
theorem w533348 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (hl: lam D b ≠ 0) (h2: (2: F) ≠ 0) :
    2*w721339 D δ b = w392675 D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU: b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha: b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD: D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, subringIdentity, h]
  unfold w721339 jjImpl symbol lam w392675 subringIdentity
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp
theorem w800407 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w663808 {F: Type} (b: Fin 4 → F): existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl
theorem w788883 {F: Type} (b: Fin 4 → F) :
    existsFrameFlat b 0 = b 2 ∧ existsFrameFlat b 1 = b 3 ∧ existsFrameFlat b 2 = b 0 ∧ existsFrameFlat b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem w271562 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0): lam D (existsFrameFlat b) = -lam D b := by
  have: existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by
    simp only [w788883, inv_div]
  unfold lam
  rw [this, w800407 D _ (div_ne_zero (hb 1) (hb 3))]
theorem w216974 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    maxCoordinateValuation w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [maxCoordinateValuation, show (Finset.univ: Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]
theorem w733983 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (U g: F): w392675 D δ U (-g)+w392675 D δ U g = δ (-g)+δ g := by
  unfold w392675; rw [map_neg]; ring
theorem w703750 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (U: F): w392675 D δ U (-1) = δ (-1) := by
  unfold w392675; simp
theorem w036332 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (B: Fin 4 → F) (hs: ∑ i, B i = 0) (hB: ∀ i, B i ≠ 0) (hl: lam D B ≠ 0)
    (h2: (2: F) ≠ 0) (θ ω: ℝ) (hL3: N 2 < 1) (hθ: 0 < θ) (hL7: θ < 1)
    (hL4: N (B 0) ≤ N (B 1)) (h13: N (B 1) ≤ N (B 3)) (h23: N (B 2) = N (B 3))
    (hL26: 0 ≤ ω) (hω: ω^4 = N (B 0) / N (B 3)*(N (B 1) / N (B 3)))
    (g1: θ^2 ≤ N (B 1) / N (B 3))
    (g2: N ((B 0+B 1) / B 3) ≤ w927159 (N 2) θ*θ)
    (w731638: ω*N (w563421 D B) ≤ w927159 (N 2) θ*θ)
    (hL45: N (B 0 / B 1)^2*N (w721339 D δ B)^14 ≤ max (N 2^7) (N (B 0 / B 1)^2))
    (hL27: N (B 0) = N (B 1) → N (w563421 D B) < 1)
    (hz: ω*N (v930430 D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ w927159 (N 2) θ*θ) :
    w991617 N D δ B ω 1 (N 2) θ (w927159 (N 2) θ) ∧ w991617 N D δ (existsFrameFlat B) 1 ω (N 2) θ (w927159 (N 2) θ) := by
  obtain ⟨hL39, hL62, w666504, w634171, hL25, hL0⟩ := w871915 (N 2) θ hL3 hθ hL7 (N.nonneg 2)
  set t := N 2 with ht
  set κ := w927159 t θ with hκ
  obtain ⟨⟨hL61, hδ1, w554382⟩, hmul, hL14, hL104, hinv, -, -⟩ := w641377 D N hN δ hδ
  have n0: 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have hL97 := hB 2
  have hL113 := hB 3
  have hL182: κ*θ < 1 := (mul_lt_mul'' hL62 hL25 hL39.le hθ.le).trans_eq (one_mul 1)
  have hL161: κ*θ ≤ 1 := hL182.le
  have hL238: 0 ≤ κ*θ := by positivity
  set x0 := N (B 0) / N (B 3) with w122803
  set x1 := N (B 1) / N (B 3) with w442253
  have hx0: 0 ≤ x0 := by positivity
  have hL109: x0 ≤ x1 := div_le_div_of_nonneg_right hL4 n0.le
  have hx1: x1 ≤ 1 := (div_le_one n0).2 h13
  have hL95: x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hL26 ?_
    rw [hω]
    have h3: x0^3 ≤ x1 := (pow_le_of_le_one hx0 (hL109.trans hx1) (by norm_num)).trans hL109
    calc x0^4 = x0*x0^3 := by ring
      _ ≤ x0*x1 := mul_le_mul_of_nonneg_left h3 hx0
  have hL151: x0 ≤ ω^2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0^2 = x0*x0 := by ring
      _ ≤ x0*x1 := mul_le_mul_of_nonneg_left hL109 hx0
  have hα1: N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hL4 (N.nonneg _)
  have hL53: N (B 0 / B 1)*N (w721339 D δ B) ≤ 1 := by
    have hL220: (N (B 0 / B 1)*N (w721339 D δ B))^14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1)^14*N (w721339 D δ B)^14
          ≤ N (B 0 / B 1)^2*N (w721339 D δ B)^14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := hL45
        _ ≤ 1 := max_le (pow_le_one₀ hL0 hL3.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 hL220
  have hU: B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha: B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have w573381: B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have hL46: subringIdentity D (B 1 / B 3) = lam D B := rfl
  have hL64: D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← hL46]; simp [subringIdentity, h]
  have hL199: w392675 D δ (B 1 / B 3) (B 1 / B 3) = 0 := hL104 _ hU (by rwa [hL46])
  have hL126: w392675 D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1*(2*w721339 D δ B) := by
    rw [w533348 D δ B hB hl h2]; field_simp
  have hL12: N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have hL108: N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have hL261: N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hL4.trans h13) n0.le
  have hL171: N ((B 0+B 1) / B 3) ≤ 1 := g2.trans hL161
  have hsum: B 0+B 1+B 2+B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms: N (w392675 D δ (B 1 / B 3) ((B 0+B 1) / B 3)) ≤ t := by
    have hsU: (B 0+B 1) / B 3 = B 0 / B 1*(B 1 / B 3)+B 1 / B 3 := by
      field_simp
    have e1 := hL14 (B 1 / B 3) (B 0 / B 1*(B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key: w392675 D δ (B 1 / B 3) ((B 0+B 1) / B 3) =
        (w392675 D δ (B 1 / B 3) (B 0 / B 1*(B 1 / B 3)+B 1 / B 3) -
          w392675 D δ (B 1 / B 3) (B 0 / B 1*(B 1 / B 3)) - w392675 D δ (B 1 / B 3) (B 1 / B 3)) +
        (w392675 D δ (B 1 / B 3) (B 0 / B 1*(B 1 / B 3)) -
          B 0 / B 1*w392675 D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3*w392675 D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3*w392675 D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1+B 0 / B 1)*hL199
    rw [key]
    have hL162: N (B 0 / B 1)*N (B 1 / B 3) ≤ 1 :=
      w386474 _ _ hα1 (N.nonneg _) (hL108 ▸ hx1)
    refine w283058 N hN _ _ t (w283058 N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right hL0 (max_le ?_ (hL108 ▸ hx1)))
      rw [map_mul]; exact hL162
    · exact e2.trans (mul_le_of_le_one_right hL0 hL162)
    · rw [hL126, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3)*(N (B 0 / B 1)*(N 2*N (w721339 D δ B)))
          = t*(N (B 1 / B 3)*(N (B 0 / B 1)*N (w721339 D δ B))) := by rw [← ht]; ring
        _ ≤ t*1 := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          exact w386474 _ _ (hL108 ▸ hx1) (by positivity) hL53
        _ = t := mul_one t
  have hL157: N (w392675 D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs: B 2 / B 3 = -1 + -((B 0+B 1) / B 3) := by
      have: B 2 = -(B 0+B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := hL14 (B 1 / B 3) (-1) (-((B 0+B 1) / B 3))
    have e2 := w554382 ((B 0+B 1) / B 3)
    have w694113 := w554382 1
    have hm1: N (δ (-1)) ≤ t := by
      refine w335360 N hN (δ (-1)+δ 1) _ t ?_ ?_
      · simpa using w694113
      · rw [show δ (-1) - (δ (-1)+δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key: w392675 D δ (B 1 / B 3) (-1 + -((B 0+B 1) / B 3)) =
        (w392675 D δ (B 1 / B 3) (-1 + -((B 0+B 1) / B 3)) - w392675 D δ (B 1 / B 3) (-1) -
          w392675 D δ (B 1 / B 3) (-((B 0+B 1) / B 3)))+δ (-1) +
        (δ (-((B 0+B 1) / B 3))+δ ((B 0+B 1) / B 3)) -
        w392675 D δ (B 1 / B 3) ((B 0+B 1) / B 3) := by
      rw [← w733983 D δ (B 1 / B 3), w703750]; ring
    rw [key, sub_eq_add_neg]
    refine w283058 N hN _ _ t
      (w283058 N hN _ _ t (w283058 N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right hL0 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact hL171
    · exact e2.trans (mul_le_of_le_one_right hL0 hL171)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3: N (3: F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1: F)+2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl hL3.le)
  have hL271: N (6: F) ≤ t := by
    rw [show (6: F) = 2*3 by norm_num, map_mul]
    exact mul_le_of_le_one_right hL0 h3
  have h7: 1 ≤ N (7: F) := by
    have h := hN 7 (-6)
    rw [show (7: F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have hL242: N (6 / 7: F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨hL116, -, -, -⟩ := w840019 D δ B 1 hB hl
  obtain ⟨hL195, hL82⟩ := hL116 hs
  have hL129: ∀ r, x0*N (w563421 D B) ≤ r → N ((B 0+B 1) / B 3) ≤ r →
      N (w563421 D (existsFrameFlat B)) ≤ r := by
    intro r h1 h2'
    rw [hL195, add_div]
    refine w283058 N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0+B 1) / B 2) = N ((B 0+B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have hL149: N (w563421 D (existsFrameFlat B)) ≤ κ*θ :=
    hL129 _ ((mul_le_mul_of_nonneg_right hL95 (N.nonneg _)).trans w731638) g2
  have hL68: N (w563421 D (existsFrameFlat B)) < 1 := lt_of_le_of_lt hL149 hL182
  have hL176: lam D (existsFrameFlat B) ≠ 0 := by
    rw [w271562 D B hB]; exact neg_ne_zero.2 hl
  have hBc: ∀ i, existsFrameFlat B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, w731638, hz, ?_, ?_⟩, ⟨hL176, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨hL27 heq, ?_⟩
    have hL16: N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [hL16, one_mul] at hL53
    rw [map_mul]; exact mul_le_of_le_one_right hL0 hL53
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, hL12, div_one]; exact hL157
    · exact w731638.trans (mul_le_mul_of_nonneg_left hL25.le hL39.le)
  · rw [one_mul]; exact hL149
  · have hif: (if N (existsFrameFlat B 0) < N (existsFrameFlat B 1) then (1 / 7: F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, hL82, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt: N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have hL217: (7: F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have hL212: (1 / 7: F)+6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq hL217]; norm_num
      have hL43: v930430 D B 1 = v930430 D B (1 / 7)+6 / 7*w563421 D B^2 := by
        unfold v930430; linear_combination (-(w563421 D B^2))*hL212
      rw [hL43]
      calc x0*N (v930430 D B (1 / 7)+6 / 7*w563421 D B^2)
          ≤ x0*max (N (v930430 D B (1 / 7))) (N (6 / 7*w563421 D B^2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0*N (v930430 D B (1 / 7))) (x0*N (6 / 7*w563421 D B^2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ*θ := by
          refine max_le ((mul_le_mul_of_nonneg_right hL95 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0*(N (6 / 7: F)*N (w563421 D B)^2) ≤ ω^2*(1*N (w563421 D B)^2) :=
                mul_le_mul hL151 (mul_le_mul_of_nonneg_right hL242 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω*N (w563421 D B))^2 := by ring
            _ ≤ (κ*θ)^2 := pow_le_pow_left₀ (by positivity) w731638 2
            _ ≤ κ*θ := pow_le_of_le_one hL238 hL161 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right hL95 (N.nonneg _)).trans hz
  · intro _
    refine ⟨hL68, ?_⟩
    have hj := w533348 D δ (existsFrameFlat B) hBc hL176 h2
    simp only [w788883] at hj
    rw [hj, map_div₀, hL12, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [hL46])
    have hL107: D (B 2 / B 3) / subringIdentity D (B 1 / B 3) = -(B 2 / B 3*w563421 D (existsFrameFlat B)) := by
      simp only [w563421, w788883, w271562 D B hB]
      rw [hL46]; unfold subringIdentity; field_simp
    rw [hL107, AbsoluteValue.map_neg, map_mul, hL12, one_mul] at e
    exact w335360 N hN _ _ t hL157 (e.trans (mul_le_of_le_one_right hL0 hL68.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have hL16: N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [w788883]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, hL16, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [hL46])
      have hL69: D (B 0 / B 1) / subringIdentity D (B 1 / B 3) = B 0 / B 1*w563421 D B := by
        rw [hL46]; simp only [w563421]; unfold subringIdentity; field_simp
      rw [hL69, map_mul, hL16, one_mul] at e
      have hm: N (w392675 D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [hL126, map_mul, map_mul, hL16, one_mul]
        rw [hL16, one_mul] at hL53
        exact mul_le_of_le_one_right hL0 hL53
      exact w335360 N hN _ _ t hm (e.trans (mul_le_of_le_one_right hL0 (hL27 heq').le))
    · rw [one_mul]
      have hx: x0 = x1 := by rw [w122803, w442253, heq']
      have hL213: ω^2 = x1 := by
        have h4: (ω^2)^2 = x1^2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have hL231: θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero hL26 (by rw [hL213]; exact g1)
      refine hL129 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left hL231 hL39.le))
      calc x0*N (w563421 D B) ≤ ω^2*N (w563421 D B) := mul_le_mul_of_nonneg_right hL151 (N.nonneg _)
        _ = ω*(ω*N (w563421 D B)) := by ring
        _ ≤ ω*(κ*θ) := mul_le_mul_of_nonneg_left w731638 hL26
        _ ≤ κ*ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hL26 hL25.le) hL39.le
theorem w565537 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (a b: F) (m: ℝ) (hab: N a ≤ N b) (hs: N (a+b) < m) (hb: N b = m): N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith
theorem w592618 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ((w859662 w u 0 = u 0 ∧ w859662 w u 1 = u 1) ∨ (w859662 w u 0 = u 1 ∧ w859662 w u 1 = u 0)) ∧
    ((w859662 w u 2 = u 2 ∧ w859662 w u 3 = u 3) ∨ (w859662 w u 2 = u 3 ∧ w859662 w u 3 = u 2)) ∧
    w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]
theorem w412491 {F: Type} [Field F] (w: Valuation F Γ) (N: AbsoluteValue F ℝ)
    (hL2: ∀ g, N g = v115716 (w g)) (T: Fin 4 → F) (hT: ∀ i, T i ≠ 0)
    (hn: v115716 (maxCoordinateValuation w T) = N (T 3)) (hn' : v115716 (maxCoordinateValuation w (existsFrameFlat T)) = N (T 3))
    (h23: N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T^4 = N (T 0) / N (T 3)*(N (T 1) / N (T 3)) ∧
      wt w (existsFrameFlat T) = 1 := by
  have n0: 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← hL2, w788883, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3)^(1 / 2: ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num
theorem w797431 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (T: Fin 4 → F) (hT: ∀ i, T i ≠ 0) (t θ κ ω: ℝ) (hL0: 0 ≤ t)
    (hθ: 0 ≤ θ) (hL30: t ≤ κ)
    (hω: ω^4 = N (T 0) / N (T 3)*(N (T 1) / N (T 3))) (h23: N (T 2) = N (T 3)) (c: F)
    (hz: N (T 0*T 1*T 3*v930430 D T c^4 / T 2^3) ≤ t^4*θ^4) :
    ω*N (v930430 D T c) ≤ κ*θ := by
  have n0: N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4: (ω*N (v930430 D T c))^4 ≤ (t*θ)^4 := by
    have e: (ω*N (v930430 D T c))^4 = N (T 0*T 1*T 3*v930430 D T c^4 / T 2^3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t^4*θ^4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right hL30 hθ)
theorem w368236 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (N: AbsoluteValue F ℝ) (T: Fin 4 → F)
    (hT: ∀ i, T i ≠ 0) (hs: ∑ i, T i = 0) (hl: lam D T ≠ 0) (t θ κ ω: ℝ) (hL0: 0 ≤ t)
    (hθ: 0 ≤ θ) (hL30: t ≤ κ)
    (hω: ω^4 = N (T 0) / N (T 3)*(N (T 1) / N (T 3))) (h23: N (T 2) = N (T 3))
    (hL73: N (T 0) = N (T 1))
    (hz: N (existsFrameFlat T 0*existsFrameFlat T 1*existsFrameFlat T 3 *
      v930430 D (existsFrameFlat T) (if N (existsFrameFlat T 0) < N (existsFrameFlat T 1) then 1 / 7 else 1)^4 /
        existsFrameFlat T 2^3) ≤ t^4*θ^4) :
    ω*N (v930430 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ*θ := by
  have hL58: N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have hL269: N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [hL73]; exact lt_irrefl _)))]
  simp only [w788883] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨hL116, -, -, -⟩ := w840019 D δ T 1 hT hl
  rw [(hL116 hs).2] at hz
  refine w797431 D N T hT t θ κ ω hL0 hθ hL30 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← hL73]
  field_simp
theorem w712153 (K F: Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
  rwa [map_ofNat] at h
theorem w441238 (Θ: Γ) (hΘ: Θ ≠ 0) (hL90: primrecSucc Θ = 0) (h1: Θ < 1): v115716 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hL18, -, -, -, -, -⟩ := w921634
  have hL86: primrecSucc (1: Γ) = 0 := by simp [primrecSucc]; rfl
  by_contra hc
  have hL13: (1: Γ) ≤ Θ :=
    hL18 1 Θ one_ne_zero hΘ (by rw [hL90, hL86]) (by rw [w012925]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt hL13 h1) (lt_irrefl _)
end w818691
end Arithmetic.FourTermFunctionFields
end
end

/- P.M75578 · FourTermFunctionFields.SwapApplyDefSwap -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w818691
theorem w180240 (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (L Θ: Γ)
    (hN: Arithmetic.FourTermFunctionFields.w582286 u S L Θ) (hL19: Arithmetic.FourTermFunctionFields.w526652 u S Θ) :
    v115716 (S.finsuppStrictBound 2) < 1 ∧ 0 < Real.sqrt (v115716 Θ) ∧ (Real.sqrt (v115716 Θ) < 1 ∧ 0 < v115716 (S.finsuppStrictBound 2)) ∧
    w927159 (v115716 (S.finsuppStrictBound 2)) (Real.sqrt (v115716 Θ)) < 1 ∧
    ∀ b ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)],
      v115716 (S.finsuppStrictBound (b 0)) ≤ v115716 (S.finsuppStrictBound (b 1)) ∧ v115716 (S.finsuppStrictBound (b 2)) ≤ v115716 (S.finsuppStrictBound (b 3)) ∧
      w991617 (fun g => v115716 (S.finsuppStrictBound g)) D S.δ0 b (wt S.finsuppStrictBound b) (wt S.finsuppStrictBound (existsFrameFlat b)) (v115716 (S.finsuppStrictBound 2))
        (Real.sqrt (v115716 Θ)) (w927159 (v115716 (S.finsuppStrictBound 2)) (Real.sqrt (v115716 Θ))) := by
  obtain ⟨hL243, -, w334198, hL114, hL189, hmono, -, w227261, -, hL100, -, w975674, w284335, hL78, -⟩ :=
    w921634
  obtain ⟨N, hL16, hL2⟩ := w975674 F S.finsuppStrictBound
  have hL260: (fun g => v115716 (S.finsuppStrictBound g)) = ⇑N := funext fun g => (hL2 g).symm
  have hδ: w755224 N S.δ0 := by have h := w284335 F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity; rwa [hL260] at h
  have hle: ∀ g h: F, S.finsuppStrictBound g ≤ S.finsuppStrictBound h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [hL2, hL2]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg: g = 0
    · rw [hg, map_zero]; simp
    by_cases hh: h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact hL100 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by rw [← hL2, ← hL2]; exact hgh)
  have hlt: ∀ g h: F, S.finsuppStrictBound g < S.finsuppStrictBound h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv: ∀ g h: F, S.finsuppStrictBound g = S.finsuppStrictBound h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have hL112: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨hL76, -, w423507, w512097, hL32, w313416, -⟩ := hN
  obtain ⟨hL20, w749585, w177808, w541422⟩ := w313416
  have hL3: N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd hL112 (not_lt.2 h')
  have hL259: 0 < v115716 Θ := lt_of_le_of_ne (hL114 Θ) (fun h => w423507 ((hL189 Θ).1 h.symm))
  have hθ: 0 < Real.sqrt (v115716 Θ) := Real.sqrt_pos.2 hL259
  have hL234: Real.sqrt (v115716 Θ)^2 = v115716 Θ := Real.sq_sqrt (hL114 Θ)
  have hL7: Real.sqrt (v115716 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (hL114 Θ) (w441238 Θ w423507 w512097 hL32)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (v115716 Θ) with w794449
  obtain ⟨hL39, hL62, w666504, w634171, hL25, hL0⟩ := w871915 (N 2) θ hL3 hθ hL7 (N.nonneg 2)
  have hL30: N 2 ≤ w927159 (N 2) θ := le_max_right _ _
  have hL57: (2: F) ≠ 0 := w712153 K F
  simp only [← hL2]
  refine ⟨hL3, hθ, ⟨hL7, N.pos hL57⟩, hL62, ?_⟩
  obtain ⟨hL178, hL74, w899640, w082717⟩ := w592618 S.finsuppStrictBound u
  set B := w859662 S.finsuppStrictBound u with hL75
  have hL148: u 0+u 1+u 2+u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have hL22: ∀ i, B i ≠ 0 := fun i => hu.ne _
  have hL77: B 0+B 1 = u 0+u 1 := by
    rcases hL178 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hL110: B 2+B 3 = u 2+u 3 := by
    rcases hL74 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hL111: ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination hL77+hL110+hL148
  have hL194: B 0+B 1 ≠ 0 := hL77 ▸ hu.off 0 1 (by decide)
  have hL230: B 2+B 3 ≠ 0 := hL110 ▸ hu.off 2 3 (by decide)
  have hL33: maxCoordinateValuation S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound u := by
    rw [w216974, w216974]
    rcases hL178 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hL74 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have hL106: maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat B) = maxCoordinateValuation S.finsuppStrictBound B := by
    rw [w216974, w216974]; simp only [w788883]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := hL78 F S.finsuppStrictBound u
  have hL38: v115716 (maxCoordinateValuation S.finsuppStrictBound u) = N (u k) := by rw [hk, ← hL2]
  have hL159: ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← hL33]; exact (hL78 F S.finsuppStrictBound B).2 j)
  have hL152: N (B 0+B 1) < N (u k) := by
    rw [hL77]; exact (hlt _ _).1 (hk ▸ w749585)
  have hL208: N (B 2+B 3) < N (u k) := by
    rw [hL110, show u 2+u 3 = -(u 0+u 1) by linear_combination hL148,
      AbsoluteValue.map_neg, ← hL77]
    exact hL152
  have hL42: N (B 0) ≤ N (B 1) := (hle _ _).1 w899640
  have hL35: N (B 2) ≤ N (B 3) := (hle _ _).1 w082717
  have hL118: lam D B ≠ 0 := fun h => hL76 (by rw [← hL20, h, map_zero])
  obtain ⟨hL184, -⟩ := hL19
  have hL9: v115716 (w476996 D S.finsuppStrictBound u) ≤ N 2^4*θ^4 := by
    have h := hmono _ _ hL184
    rw [hL243, w334198, w334198, ← hL2, ← hL234] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold w476996 at hL9
  have hL197: N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← hL38, ← hL33, w216974, w227261, w227261, w227261, ← hL2, ← hL2, ← hL2, ← hL2]
  have hL93: lam D (existsFrameFlat B) ≠ 0 := by
    rw [w271562 D B hL22]; exact neg_ne_zero.2 hL118
  have hL59: ∀ i, existsFrameFlat B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hL22 2, hL22 3, hL22 0, hL22 1]
  have hL150: ∑ i, existsFrameFlat B i = 0 := by
    rw [Fin.sum_univ_four] at hL111 ⊢
    simp only [w788883]
    linear_combination hL111
  have hmem: ∀ b, b ∈ [B, existsFrameFlat B] → b = B ∨ b = existsFrameFlat B := by
    intro b hb; simpa using hb
  by_cases hc: N (B 3) = N (u k)
  ·
    have h23: N (B 2) = N (B 3) := w565537 N hL16 (B 2) (B 3) _ hL35 hL208 hc
    have hL41: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
      rw [heqv]
      rcases hL74 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hL41))] at hL9
    have hn: v115716 (maxCoordinateValuation S.finsuppStrictBound B) = N (B 3) := by rw [hL33, hL38, hc]
    have hn' : v115716 (maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat B)) = N (B 3) := by rw [hL106, hn]
    obtain ⟨hL26, hω, hwc⟩ := w412491 S.finsuppStrictBound N hL2 B hL22 hn hn' h23
    have hz := w797431 D N B hL22 (N 2) θ _ _ hL0 hθ.le hL30 hω h23 _
      (by unfold w574720 at hL9; simp only [← hL2, hlt] at hL9; exact hL9)
    have h3: S.finsuppStrictBound (B 3) = maxCoordinateValuation S.finsuppStrictBound B :=
      le_antisymm ((hL78 F S.finsuppStrictBound B).2 3) (by rw [hL33, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, w731638, hL45, hL27, -⟩ :=
      w970892 D S.finsuppStrictBound S.δ0 B Θ hL22 hL194 hL118 hL112 w423507 hL32 hL57 w899640 h3 w177808 w512097
    simp only [← hL2] at g1 g2 w731638 hL45 hL27
    have hL23 := w036332 D N hL16 S.δ0 hδ B hL111 hL22 hL118 hL57 θ (wt S.finsuppStrictBound B) hL3 hθ hL7
      hL42 (hc ▸ hL159 1) h23 hL26 hω g1 g2 w731638 hL45 hL27 hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hL42, hL35, by rw [hwc]; exact hL23.1⟩
    · exact ⟨hL35, hL42, by rw [w663808, hwc]; exact hL23.2⟩
  ·
    have hL67: N (B 1) = N (u k) := by
      have hL138: N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [hL197, max_eq_right hL35, max_eq_right (le_max_of_le_left hL42)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [hL138, h]
      · exact absurd (hL138.trans h).symm hc
    have hL4: N (B 0) = N (B 1) := w565537 N hL16 (B 0) (B 1) _ hL42 hL152 hL67
    set T := existsFrameFlat B with w416322
    have hL79: N (T 2) = N (T 3) := hL4
    have hn: v115716 (maxCoordinateValuation S.finsuppStrictBound T) = N (T 3) := by rw [hL106, hL33, hL38]; exact hL67.symm
    have hn' : v115716 (maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat T)) = N (T 3) := by
      rw [w663808, hL33, hL38]; exact hL67.symm
    obtain ⟨hL26, hω, hwc⟩ := w412491 S.finsuppStrictBound N hL2 T hL59 hn hn' hL79
    rw [w663808] at hwc
    have hz: wt S.finsuppStrictBound T*N (v930430 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        w927159 (N 2) θ*θ := by
      by_cases hL41: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true hL41))] at hL9
        have hL73: N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at hL41
          rcases hL74 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact hL41
          · rw [h2, h3]; exact hL41.symm
        have e: w859662 S.finsuppStrictBound u = existsFrameFlat T := (w663808 B).symm
        rw [e] at hL9
        unfold w574720 at hL9
        simp only [← hL2, hlt] at hL9
        exact w368236 D S.δ0 N T hL59 hL150 hL93 (N 2) θ _ _ hL0 hθ.le hL30 hω
          hL79 hL73 hL9
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false hL41))] at hL9
        unfold w574720 at hL9
        simp only [← hL2, hlt] at hL9
        exact w797431 D N T hL59 (N 2) θ _ _ hL0 hθ.le hL30 hω hL79 _ hL9
    have h3: S.finsuppStrictBound (T 3) = maxCoordinateValuation S.finsuppStrictBound T :=
      le_antisymm ((hL78 F S.finsuppStrictBound T).2 3)
        (by rw [hL106, hL33, hk]; exact (hle _ _).2 hL67.ge)
    obtain ⟨g1, g2, w731638, hL45, hL27, -⟩ :=
      w970892 D S.finsuppStrictBound S.δ0 T Θ hL59 hL230 hL93 hL112 w423507 hL32 hL57 w082717 h3 w541422 w512097
    simp only [← hL2] at g1 g2 w731638 hL45 hL27
    have hL23 := w036332 D N hL16 S.δ0 hδ T hL150 hL59 hL93 hL57 θ (wt S.finsuppStrictBound T) hL3 hθ
      hL7 hL35 ((hL159 3).trans hL67.ge) hL79 hL26 hω g1 g2 w731638 hL45 hL27 hz
    rw [w663808] at hL23
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hL42, hL35, by rw [hwc]; exact hL23.2⟩
    · exact ⟨hL35, hL42, by rw [w663808, hwc]; exact hL23.1⟩
theorem w485260 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, ← WithZero.coe_mul]
  ring
theorem w554877 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (x y: F) (h: S.finsuppStrictBound x < S.finsuppStrictBound y): v115716 (S.finsuppStrictBound x) < v115716 (S.finsuppStrictBound y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := w921634
  have hy: S.finsuppStrictBound y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx: S.finsuppStrictBound x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hc) (not_le.2 h)
theorem w334648 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) (m: Γ)
    (hb: ∀ i, w (b i) = m): maxCoordinateValuation w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
theorem w701228 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) (m: Γ)
    (hm: m ≠ 0) (hb: ∀ i, w (b i) = m): wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := w921634
  have hpos: 0 < v115716 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, w334648 w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4: ℝ)+1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'
theorem w234844 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (h1: u 1 ≠ 0) (h3: u 3 ≠ 0): lam D (existsFrameFlat u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3*(u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1: existsFrameFlat u 1 = u 3 := rfl
  have w694113: existsFrameFlat u 3 = u 1 := rfl
  simp only [lam, subringIdentity]
  rw [e1, w694113]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h
theorem w019382 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hs: ∑ i, u i = 0) (hu: ∀ i, u i ≠ 0)
    (hL4: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u) (hM: MatrixAlgCondition u S): ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
  have h23: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have e: u 2+u 3 = -(u 0+u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact hL4
  have pair: ∀ a b: F, S.finsuppStrictBound (a+b) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound a = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound b = maxCoordinateValuation S.finsuppStrictBound u := by
    intro a b hab ha
    have e: b = (a+b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra hL21
  push Not at hL21
  obtain ⟨k, hk⟩ := hL21
  have key: (S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u) →
      (S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u) → False := by
    intro h1 h2
    have a0: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1: S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := pair _ _ hL4 a0
    have a2: S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3: S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc: ∃ c: K, S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have hL31: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt: ∀ x: F, S.finsuppStrictBound x < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm hL31))]
    exact hx
  by_cases hjn: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · by_cases hij: j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum: S.finsuppStrictBound (u j+u i) < maxCoordinateValuation S.finsuppStrictBound u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact hL4
          | exact h23
          | (rw [add_comm]; exact hL4)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e: u j / u i - algebraMap K F (-1) = (u j+u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j))
      hjn)
theorem w766922 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (δ: F → F) (b: Fin 4 → F) (m: Γ) (hm: m ≠ 0)
    (hb: ∀ i, S.finsuppStrictBound (b i) = m) :
    primrecSucc (w822701 D S.finsuppStrictBound δ b) = 0 ∧ v115716 (w822701 D S.finsuppStrictBound δ b) = v115716 (S.finsuppStrictBound (w281531 D δ b 0))^4 := by
  obtain ⟨hmul, w157548, w462571, hnn, hz, -⟩ := w921634
  have hpos: 0 < v115716 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc: ¬ S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := w334648 S.finsuppStrictBound b m hb
  refine ⟨?_, ?_⟩
  · unfold w822701
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.hPrimrecSuccEqZero _
  · unfold w822701
    rw [if_neg hc, hnA, w157548, w462571, map_mul, map_mul, map_pow, hmul, hmul, w462571, hb 0, hb 1]
    field_simp
theorem w349842 (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (L Θ: Γ)
    (hN: Arithmetic.FourTermFunctionFields.w582286 u S L Θ) (hL19: Arithmetic.FourTermFunctionFields.w526652 u S Θ) :
    MatrixAlgCondition u S → S.finsuppStrictBound 2^4*Θ^2 ≤ w580876 D S.finsuppStrictBound S.δ0 u := by
  intro hM
  have hL233 := hN
  obtain ⟨-, -, w423507, w512097, hL32, ⟨-, hL4, w177808, -⟩, -⟩ := hL233
  obtain ⟨hmul, -, w462571, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := w921634
  obtain ⟨hL1, hna, hL12⟩ := habs F S.finsuppStrictBound
  have hL8 := w019382 S u hu.eq hu.ne hL4 hM
  have hL71: ∀ i, S.finsuppStrictBound (existsFrameFlat u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro i
    fin_cases i <;> simp [existsFrameFlat, hL8]
  have hL124: w859662 S.finsuppStrictBound u = u := by simp [w859662, hL8]
  have hL187: w859662 S.finsuppStrictBound (existsFrameFlat u) = existsFrameFlat u := by simp [w859662, hL71]
  have hL31: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hL8 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨hL3, hL52, hL7, w169478, hb⟩ := w180240 K F D u hu S L Θ hN hL19
  rw [hL124] at hb w177808
  obtain ⟨-, -, w240064⟩ := hb u (by simp)
  obtain ⟨-, -, w873088⟩ := hb (existsFrameFlat u) (by simp)
  rw [w701228 S.finsuppStrictBound u _ hL31 hL8] at w240064
  rw [w701228 S.finsuppStrictBound (existsFrameFlat u) _ hL31 hL71] at w873088
  obtain ⟨hL20, htA, -, -, -⟩ := w240064
  obtain ⟨-, hL11, hL37, -, -⟩ := w873088
  have hc' : ¬ v115716 (S.finsuppStrictBound (existsFrameFlat u 0)) < v115716 (S.finsuppStrictBound (existsFrameFlat u 1)) := by
    rw [hL71, hL71]
    exact lt_irrefl _
  simp only [one_mul] at htA hL11 hL37
  rw [if_neg hc'] at hL37
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, hL34⟩ := w970892 D S.finsuppStrictBound S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    hL20 h2 w423507 hL32 (w712153 K F) (by rw [hL8, hL8]) (hL8 3) w177808 w512097
  have hL38: v115716 (maxCoordinateValuation S.finsuppStrictBound u) ≠ 0 := fun h => hL31 ((hz _).1 h)
  have hL117 := hL34 (w554877 S _ _ (by rw [hL8 1]; exact hL4))
  rw [hL8 1, hL8 3, div_self hL38, Real.sqrt_one, mul_one] at hL117
  have hL240: w755224 hL1 S.δ0 := by
    have h := hap F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
    rwa [show (fun g => v115716 (S.finsuppStrictBound g)) = ⇑hL1 from funext fun g => (hL12 g).symm] at h
  have hD := w936757 D hL1 hna S.δ0 hL240 u hu.eq hu.ne (fun i => by rw [hL12, hL12, hL8, hL8])
    hL20
  simp only [← hL12] at htA hL11 hL37 hsG hL117 hL7 w169478 hL3
  set θ := Real.sqrt (v115716 Θ) with w606571
  set κ := w927159 (hL1 2) θ with w493070
  have hL5: 0 ≤ κ := le_trans hL52.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hL0: 0 < hL1 2 := hL7.2
  have hL25: θ < 1 := hL7.1
  have hL140: κ*θ < 1 := by nlinarith
  have hL232: κ*θ < θ := by nlinarith
  have hneg: ∀ x, hL1 (-x) = hL1 x := fun x => AbsoluteValue.map_neg hL1 x
  have hsub: ∀ x y r, hL1 x ≤ r → hL1 y ≤ r → hL1 (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have hL101: ∀ x y r, hL1 x < r → hL1 y < r → hL1 (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have hL203: hL1 (D (w563421 D (existsFrameFlat u)) / lam D u) ≤ κ*θ := by
    have e: D (w563421 D (existsFrameFlat u)) / lam D u =
        -(v930430 D (existsFrameFlat u) 1 - w563421 D (existsFrameFlat u) - w563421 D (existsFrameFlat u)^2) := by
      rw [v930430, w234844 D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ hL37 hL11) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [hL1.nonneg (w563421 D (existsFrameFlat u))]
  have hU: hL1 (u 1 / u 3) = 1 := by
    rw [map_div₀, hL12, hL12, hL8, hL8, div_self hL38]
  have hc1: hL1 (1+w563421 D u+w563421 D (existsFrameFlat u)) = 1 := by
    have hL205: hL1 (w563421 D u+w563421 D (existsFrameFlat u)) < hL1 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA hL11)) hL140
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg hL205 hna, AbsoluteValue.map_one]
  set Y := w281531 D S.δ0 u 0 with w850221
  set Y' := w281531 D S.δ0 (existsFrameFlat u) 0 with w802602
  set M := w392675 D S.δ0 (u 1 / u 3) ((u 0+u 1) / u 3) with w357003
  have hY: hL1 2*θ ≤ max (hL1 Y) (hL1 Y') := by
    by_contra hcon
    push Not at hcon
    have hL174 := lt_of_le_of_lt (le_max_left _ _) hcon
    have hL163 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e: (1+w563421 D u+w563421 D (existsFrameFlat u))*M =
        u 1 / u 3*Y - Y' - (u 0+u 1) / u 3*(Y+Y') -
          (u 1 / u 3*Y - Y' - (1+w563421 D u+w563421 D (existsFrameFlat u))*M -
            (u 0+u 1) / u 3*(Y+Y')) := by ring
    have hlt: hL1 ((1+w563421 D u+w563421 D (existsFrameFlat u))*M) < hL1 2*θ := by
      rw [e]
      refine hL101 _ _ _ (hL101 _ _ _ (hL101 _ _ _ ?_ hL163) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact hL174
      · rw [AbsoluteValue.map_mul]
        have h3: hL1 (Y+Y') < hL1 2*θ := (hna _ _).trans_lt (max_lt hL174 hL163)
        have hs1: hL1 ((u 0+u 1) / u 3) ≤ 1 := hsG.trans hL140.le
        calc _ ≤ 1*hL1 (Y+Y') := mul_le_mul_of_nonneg_right hs1 (hL1.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ hL0)
        exact (max_le (max_le htA hL11) (max_le hsG hL203)).trans_lt hL232
    rw [AbsoluteValue.map_mul, hc1, one_mul, hL117] at hlt
    exact lt_irrefl _ hlt
  have hL121 := w766922 D S S.δ0 u _ hL31 hL8
  have hya := w766922 D S S.δ0 (existsFrameFlat u) _ hL31 hL71
  have hL141: w580876 D S.finsuppStrictBound S.δ0 u = max (w822701 D S.finsuppStrictBound S.δ0 u) (w822701 D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) := by
    simp only [w580876, w680947, hL124, hL187]
  have hL58: 0 ≤ hL1 2*θ := mul_nonneg hL0.le hL52.le
  have hL153: (hL1 2*θ)^4 ≤ v115716 (w580876 D S.finsuppStrictBound S.δ0 u) := by
    rw [hL141, hmax, hL121.2, hya.2, ← hL12, ← hL12]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ hL58 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ hL58 h 4).trans (le_max_right _ _)
  have hL133: v115716 (S.finsuppStrictBound 2^4*Θ^2) = (hL1 2*θ)^4 := by
    rw [hmul, w462571, w462571, ← hL12, mul_pow, show θ^4 = (θ^2)^2 by ring, w606571,
      Real.sq_sqrt (hnn Θ)]
  have hL266: 0 < (hL1 2*θ)^4 := pow_pos (mul_pos hL0 hL52) 4
  have hL76: S.finsuppStrictBound 2^4*Θ^2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hL133
    linarith
  have hL201: w580876 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hL153
    linarith
  have hL250: primrecSucc (S.finsuppStrictBound 2^4*Θ^2) = 0 := by
    have hL175: S.finsuppStrictBound 2^4 ≠ 0 := left_ne_zero_of_mul hL76
    rw [w485260 _ _ hL175 (pow_ne_zero _ w423507), ← map_pow, S.hPrimrecSuccEqZero, pow_two,
      w485260 _ _ w423507 w423507, w512097]
    rfl
  have hL226: primrecSucc (w580876 D S.finsuppStrictBound S.δ0 u) = 0 := by
    rw [hL141]
    rcases max_choice (w822701 D S.finsuppStrictBound S.δ0 u) (w822701 D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h]
    · exact hL121.1
    · exact hya.1
  exact hle _ _ hL76 hL201 (by rw [hL250, hL226]) (hL133 ▸ hL153)
theorem w386110 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (x x0 ε: F) (ω M: ℝ) (hω: 0 ≤ ω) (hε: N ε = 1) (h: ω*N (x - ε*x0) ≤ M) :
    max (ω*N x) M = max (ω*N x0) M := by
  have h0: N (ε*x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1: N x ≤ max (N (x - ε*x0)) (N x0) := by
    have := hN (x - ε*x0) (ε*x0)
    rwa [sub_add_cancel, h0] at this
  have h2: N x0 ≤ max (N (x - ε*x0)) (N x) := by
    have := hN (ε*x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
theorem w438781 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (h2: N 2 < 1): N 7 = 1 := by
  have w376869: N 8 < 1 := by
    have e: (8: F) = 2^3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1: (7: F) + -8 = -1 := by norm_num
  have e2: (8: F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le w376869.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith
theorem w114652 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (x: F) (hx: N x < 1): N (1+x) = 1 := by
  have ha := hN (1+x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith
theorem w849038 (e X t θ κ ω M: ℝ) (hω: 0 ≤ ω) (ht: 0 ≤ t) (hκ: 0 ≤ κ)
    (he: e ≤ t*X) (hX: ω*X ≤ κ*θ) (hM: t*θ ≤ M): ω*e ≤ κ*M := by
  calc ω*e ≤ ω*(t*X) := mul_le_mul_of_nonneg_left he hω
    _ = t*(ω*X) := by ring
    _ ≤ t*(κ*θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ*(t*θ) := by ring
    _ ≤ κ*M := mul_le_mul_of_nonneg_left hM hκ
theorem w000334 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (a b: F) (ω M: ℝ) (hω: 0 ≤ ω) (ha: ω*N a ≤ M) (hb: ω*N b ≤ M) :
    ω*N (a+b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb
theorem w679058 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g h: F) (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w202695 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ δ' : F → F) (hδ: w755224 N δ)
    (hL102: w755224 N δ') (hφ: ∃ φ: F, ∀ g, N (δ' g - δ g - φ*D g) ≤ N 2*N g)
    (b: Fin 4 → F) (hs: ∑ i, b i = 0) (hb: ∀ i, b i ≠ 0) (hL4: N (b 0) ≤ N (b 1))
    (h23: N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht: N 2 = t) (hL3: t < 1) (hθ: 0 < θ)
    (hL7: θ < 1 ∧ 0 < t) (hL5: 0 ≤ κ) (hκ: κ < 1) (hω: 0 ≤ ω) (hL24: 0 ≤ ω')
    (hS: w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (existsFrameFlat b) ω' ω t θ κ)
    (π: Equiv.Perm (Fin 4)) (hπ: π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c: F)
    (hc: c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω*N (w281531 D δ' (b ∘ π) c)) (κ*w737117 N D δ b ω ω' t θ) =
      max (ω*N (w281531 D δ b (w372297 N b))) (κ*w737117 N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, hL29, w386941, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have hL75 := (w641377 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have hL0: 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7: N 7 = 1 := w438781 N hN (by rw [ht]; exact hL3)
  have hc1: N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have hL206: t*θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have hL17: ∀ e X: ℝ, e ≤ t*X → ω*X ≤ κ*θ → ω*e ≤ κ*w737117 N D δ b ω ω' t θ :=
    fun e X he hX => w849038 e X t θ κ ω _ hω hL0 hL5 he hX hL206
  have hmax: ∀ A B: ℝ, ω*A ≤ κ*θ → ω*B ≤ κ*θ → ω*max A B ≤ κ*θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le hL4 with hlt | heq
  · have hL89: π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have hL241: c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst hL89 hL241
    rw [if_pos hlt] at hL29
    have hL72: w372297 N b = 1 / 7 := by unfold w372297; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, hL72]
    apply w386110 N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := hL75 b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact hL17 _ _ hB (hmax _ _ htA hL29)
  obtain ⟨hL68, w765171⟩ := w386941 heq
  rw [if_neg (not_lt.mpr heq.ge)] at hL29
  have hL72: w372297 N b = 0 := by unfold w372297; rw [if_neg (not_lt.mpr heq.ge)]
  have hL143: N (w563421 D b^2) ≤ N (w563421 D b) := by
    rw [map_pow]; nlinarith [N.nonneg (w563421 D b)]
  have hL142: ∀ c: F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have hL82: ∀ c: F, N c ≤ 1 → ω*N (v930430 D b c) ≤ κ*θ := by
    intro c hc
    have e: v930430 D b c = v930430 D b 1+(c - 1)*w563421 D b^2 := by unfold v930430; ring
    rw [e]
    have h1: N ((c - 1)*w563421 D b^2) ≤ N (w563421 D b) := by
      rw [N.map_mul]
      calc N (c - 1)*N (w563421 D b^2) ≤ 1*N (w563421 D b^2) :=
            mul_le_mul_of_nonneg_right (hL142 c hc) (N.nonneg _)
        _ ≤ N (w563421 D b) := by rw [one_mul]; exact hL143
    calc ω*N (v930430 D b 1+(c - 1)*w563421 D b^2)
        ≤ ω*max (N (v930430 D b 1)) (N (w563421 D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ*θ := hmax _ _ hL29 htA
  rw [hL72]
  rcases hπ with hL89 | ⟨hL257, -⟩
  · subst hL89
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply w386110 N hN _ _ 1 ω _ hω N.map_one
    have e: w281531 D δ' b c - 1*w281531 D δ b 0 =
        (w281531 D δ' b c - w281531 D δ b c)+c*w563421 D b*(2*w721339 D δ b) := by unfold w281531; ring
    rw [e]
    apply w000334 N hN _ _ ω _ hω
    · have hB := hL75 b c hφ hb hl hc1
      rw [ht] at hB
      exact hL17 _ _ hB (hmax _ _ htA (hL82 c hc1))
    · apply hL17 _ (N (w563421 D b)) _ htA
      rw [N.map_mul (c*w563421 D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (w563421 D b))) w765171
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c*N (w563421 D b)*N (2*w721339 D δ b) ≤ 1*N (w563421 D b)*t := this
        _ = t*N (w563421 D b) := by ring
  · subst hL257
    have hu1: N (1+w563421 D b) = 1 := w114652 N hN _ hL68
    have h1t: 1+w563421 D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨hL186, w543904⟩ := (w840019 D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) ≠ 0 := by
      have e1: (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) 1 = b 0 := by simp
      have w694113: (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have hL20: lam D (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) = subringIdentity D (b 0 / b 3) := by
        unfold lam; rw [e1, w694113]
      have hq: b 0 / b 3 = b 0 / b 1*(b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have hL214: subringIdentity D (b 0 / b 1) = w563421 D b*lam D b := by
        unfold w563421; rw [div_mul_cancel₀ _ hl]
      rw [hL20, hq, w679058 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        hL214]
      change w563421 D b*lam D b+lam D b ≠ 0
      have e: w563421 D b*lam D b+lam D b = lam D b*(1+w563421 D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have hL11: ω*N (w563421 D (b ∘ ⇑(Equiv.swap (0: Fin 4) 1))) ≤ κ*θ := by
      rw [hL186, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have hL37: ω*N (v930430 D (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) c) ≤ κ*θ := by
      rw [w543904]
      have h1: N (-(v930430 D b 1 / (1+w563421 D b)^3)) = N (v930430 D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2: N ((c - 1)*(w563421 D b / (1+w563421 D b))^2) ≤ N (w563421 D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1+w563421 D b) 2, hu1, one_pow, div_one]
        calc N (c - 1)*N (w563421 D b^2) ≤ 1*N (w563421 D b^2) :=
              mul_le_mul_of_nonneg_right (hL142 c hc1) (N.nonneg _)
          _ ≤ N (w563421 D b) := by rw [one_mul]; exact hL143
      calc ω*N (-(v930430 D b 1 / (1+w563421 D b)^3)+(c - 1)*(w563421 D b / (1+w563421 D b))^2)
          ≤ ω*max (N (v930430 D b 1)) (N (w563421 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ*θ := hmax _ _ hL29 htA
    have hL216: ω*N (D (w563421 D b) / lam D b) ≤ κ*θ := by
      have e: D (w563421 D b) / lam D b = v930430 D b 0 + -w563421 D b := by unfold v930430; ring
      rw [e]
      calc ω*N (v930430 D b 0 + -w563421 D b) ≤ ω*max (N (v930430 D b 0)) (N (w563421 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ*θ := hmax _ _ (hL82 0 (by rw [N.map_zero]; norm_num)) htA
    have hε: N (-1 / (1+w563421 D b)^2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := w744399 D N hN δ hδ b 0 c hb hl hL68 hc1 (by nlinarith)
    have hB := hL75 _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply w386110 N hN _ _ (-1 / (1+w563421 D b)^2) ω _ hω hε
    have e: w281531 D δ' (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) c - -1 / (1+w563421 D b)^2*w281531 D δ b 0 =
        (w281531 D δ' (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) c - w281531 D δ (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) c) +
        (w281531 D δ (b ∘ ⇑(Equiv.swap (0: Fin 4) 1)) c +
          (w281531 D δ b 0 - 2*w721339 D δ b*(D (w563421 D b) / (lam D b*(1+w563421 D b))+(0+c)*w563421 D b)) /
            (1+w563421 D b)^2) +
        2*w721339 D δ b*(D (w563421 D b) / (lam D b*(1+w563421 D b))+(0+c)*w563421 D b) /
          (1+w563421 D b)^2 := by
      ring
    rw [e]
    apply w000334 N hN _ _ ω _ hω
    apply w000334 N hN _ _ ω _ hω
    · exact hL17 _ _ hB (hmax _ _ hL11 hL37)
    · exact hL17 _ _ hE (hmax _ _ htA hL37)
    · apply hL17 _ (max (N (D (w563421 D b) / lam D b)) (N (w563421 D b))) _ (hmax _ _ hL216 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX: N (D (w563421 D b) / (lam D b*(1+w563421 D b))+(0+c)*w563421 D b) ≤
          max (N (D (w563421 D b) / lam D b)) (N (w563421 D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c*N (w563421 D b) ≤ 1*N (w563421 D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (w563421 D b) := one_mul _
      exact mul_le_mul w765171 hX (N.nonneg _) hL0
theorem w261584 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (ω M: ℝ) (x y: F) (hω: 0 ≤ ω) (h: ω*N (x - y) ≤ M) :
    max (ω*N x) M = max (ω*N y) M := by
  have h1: N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2: N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have w456038: ω*N x ≤ max (ω*N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have w475049: ω*N y ≤ max (ω*N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le w456038 (le_max_right _ _)
  · exact max_le w475049 (le_max_right _ _)
theorem w904638 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (ω M: ℝ) (a b: F) (hω: 0 ≤ ω) (ha: ω*N a ≤ M) (hb: ω*N b ≤ M) :
    ω*N (a+b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)
theorem w720449 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (ω M: ℝ) (a b: F) (hω: 0 ≤ ω) (ha: ω*N a ≤ M) (hb: ω*N b ≤ M) :
    ω*N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact w904638 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])
theorem w633678 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (s: F) (hs: N s < 1): N (1 - s) = 1 ∧ N (1+s) = 1 := by
  have key: ∀ r: F, N r < 1 → N (1+r) = 1 := by
    intro r hr
    have a1: N (1+r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2: (1: ℝ) ≤ max (N (1+r)) (N r) := by
      have := hN (1+r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])
theorem w685791 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N)
    (h2: N 2 < 1): N (1 / 7) = 1 := by
  have w376869: N (2*2*2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7: N 7 = 1 := by
    have e: (7: F) = -(1 - 2*2*2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (w633678 N hN _ w376869).1
  rw [map_div₀, map_one, h7, div_one]
theorem w128128 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h: D x = x / y*D y+y*D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold subringIdentity
  rw [h]
  field_simp
  ring
theorem w243458 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (ω κ θ t M: ℝ) (e f: F)
    (hω: 0 ≤ ω) (hL5: 0 ≤ κ) (hθ: 0 < θ) (he: ω*N e ≤ κ*θ) (hf: N f ≤ t)
    (hM: t*θ ≤ M): ω*N (e*f) ≤ κ*M := by
  rw [map_mul, ← mul_assoc]
  have h0: 0 ≤ ω*N e := mul_nonneg hω (N.nonneg _)
  calc ω*N e*N f ≤ κ*θ*t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ*(t*θ) := by ring
    _ ≤ κ*M := mul_le_mul_of_nonneg_left hM hL5
theorem w722814 {F: Type} [Field F] (N: AbsoluteValue F ℝ) (ω M: ℝ) (e f: F)
    (hω: 0 ≤ ω) (he: ω*N e ≤ M) (hf: N f ≤ 1): ω*N (e*f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω*N e*N f ≤ ω*N e*1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω*N e := mul_one _
    _ ≤ M := he
theorem w117219 {F: Type} (b: Fin 4 → F) :
    (b ∘ Equiv.swap (2: Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2: Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2: Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2: Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]
theorem w986552 {F: Type} (b: Fin 4 → F) :
    existsFrameFlat b 0 = b 2 ∧ existsFrameFlat b 1 = b 3 ∧ existsFrameFlat b 2 = b 0 ∧ existsFrameFlat b 3 = b 1 := by
  simp [existsFrameFlat]
theorem w784881 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (hl: lam D u ≠ 0) (h2: (2: F) ≠ 0) :
    2*w721339 D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3)*w563421 D u := by
  have hl' := hl
  unfold lam subringIdentity at hl'
  unfold w721339 jjImpl symbol w563421 lam subringIdentity
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD: D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp
theorem w722648 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (hL4: N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht: N 2 = t) (hL3: t < 1) (hθ: 0 < θ) (hL5: 0 ≤ κ) (hκ: κ < 1) (hω: 0 ≤ ω)
    (hL24: 0 ≤ ω') (hS: w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (existsFrameFlat b) ω' ω t θ κ)
    (h23: N (b 2) = N (b 3)) (c: F) (hc: c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2: (2: F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2: Fin 4) 3) = lam D b*(1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
    N (subringIdentity D (b 2 / b 3) / lam D b) < 1 ∧
    w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) = w563421 D b / (1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω*N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) x) ≤ κ*θ) ∧
    ω*N (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c -
      w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤ κ*w737117 N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, w712974, hL144, w047565⟩ := hS
  obtain ⟨-, w602311, w120293, hL196, -⟩ := hS'
  obtain ⟨hL183, w067055⟩ := w047565 h23
  have ac := w986552 b
  have w169351 := w117219 b
  have t0: 0 ≤ t := ht ▸ N.nonneg 2
  have hL103: N (existsFrameFlat b 0) = N (existsFrameFlat b 1) := by rw [ac.1, ac.2.1, h23]
  have hL122 := (hL196 hL103).1
  have hL' : lam D (existsFrameFlat b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, w128128 D _ _ (hb 3) (hb 1), w128128 D _ _ (hb 1) (hb 3)]
    ring
  have hL11: w563421 D (existsFrameFlat b) = -(subringIdentity D (b 2 / b 3) / lam D b) := by
    unfold w563421; rw [hL', ac.1, ac.2.1, div_neg]
  have hL188: D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b =
      v930430 D (existsFrameFlat b) 1+subringIdentity D (b 2 / b 3) / lam D b - (subringIdentity D (b 2 / b 3) / lam D b)^2 := by
    unfold v930430; rw [hL11, hL', map_neg, neg_div_neg_eq]; ring
  have hL96: lam D (b ∘ Equiv.swap (2: Fin 4) 3) =
      lam D b*(1 - subringIdentity D (b 2 / b 3) / lam D b) := by
    have e: lam D (b ∘ Equiv.swap (2: Fin 4) 3) = subringIdentity D (b 1 / b 2) := by
      unfold lam; rw [w169351.2.1, w169351.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, w128128 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [w128128 D _ _ (hb 1) (hb 3), w128128 D _ _ (hb 2) (hb 3)]
    ring
  have hL15: t*θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have hL236: w372297 N (existsFrameFlat b) = 0 := by
    unfold w372297; simp only [hL103, lt_self_iff_false, ↓reduceIte]
  have hL204: ω' * N (w281531 D δ (existsFrameFlat b) 0) ≤ w737117 N D δ b ω ω' t θ := by
    unfold w737117; rw [hL236]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL: lam D b = L at *
  generalize hL36: subringIdentity D (b 2 / b 3) / L = w144969 at *
  generalize hT: w563421 D b = T at *
  have hL40: N w144969 < 1 := by rw [hL11, AbsoluteValue.map_neg] at hL122; exact hL122
  obtain ⟨hu1, -⟩ := w633678 N hN w144969 hL40
  have hL21: 1 - w144969 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2: N ((1 - w144969)^2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := w685791 N hN (ht ▸ hL3)
  have hc1: N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hL105: ω' * N w144969 ≤ κ*θ := by
    have := w602311; rwa [hL11, AbsoluteValue.map_neg] at this
  have hL209: ω' * N (w144969^2) ≤ κ*θ := by
    rw [pow_two]; exact w722814 N _ _ _ _ hL24 hL105 hL40.le
  have hz' : ω' * N (v930430 D (existsFrameFlat b) 1) ≤ κ*θ := by
    have := w120293; simp only [hL103, lt_self_iff_false, ↓reduceIte] at this; exact this
  have hL170: ω' * N (D w144969 / L) ≤ κ*θ := by
    rw [hL188]
    exact w720449 N hN _ _ _ _ hL24 (w904638 N hN _ _ _ _ hL24 hz' hL105) hL209
  have hL88: ∀ x, w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) = T / (1 - w144969) ∧
      v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) x =
        (v930430 D b x - T*w144969+T*(D w144969 / L) / (1 - w144969)) / (1 - w144969)^2 := by
    intro x
    have := (w840019 D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, hL36, hT] at this
    exact this hL21
  have hL198: ω*N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ κ*θ := by
    rw [(hL88 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb: ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω*N (v930430 D b x) ≤ κ*θ := by
    intro x hx
    by_cases he: N (b 0) = N (b 1)
    · have hx1: N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have hL43 := w712974
      simp only [he, lt_self_iff_false, ↓reduceIte] at hL43
      have hL255 := (hL144 he).1
      have e: v930430 D b x = v930430 D b 1+T*((x - 1)*T) := by unfold v930430; rw [hT]; ring
      rw [e]
      refine w904638 N hN _ _ _ _ hω hL43 (w722814 N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have: N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt: N (b 0) < N (b 1) := lt_of_le_of_ne hL4 he
      have hL43 := w712974
      simp only [hlt, ↓reduceIte] at hL43
      rw [hx', hc']; exact hL43
  have hL50: ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω*N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) x) ≤ κ*θ := by
    intro x hx
    rw [(hL88 x).2, map_div₀, hu2, div_one]
    refine w904638 N hN _ _ _ _ hω (w720449 N hN _ _ _ _ hω (hzb x hx)
      (w722814 N _ _ _ _ hω hSt hL40.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω*N T*N (D w144969 / L) ≤ κ*ω' * N (D w144969 / L) :=
          mul_le_mul_of_nonneg_right w067055 (N.nonneg _)
      _ = κ*(ω' * N (D w144969 / L)) := by ring
      _ ≤ κ*(κ*θ) := mul_le_mul_of_nonneg_left hL170 hL5
      _ ≤ 1*(κ*θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hL5 hθ.le)
      _ = κ*θ := one_mul _
  have hF := w602501 D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, hL36]; exact hL40)
    hc1 h2
  rw [hL, hL36, hT] at hF
  have hL128 := (w641377 D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, hL36] at hL128
  have hL34: ω' * N (w392675 D δ (b 1 / b 3) w144969) ≤ w737117 N D δ b ω ω' t θ := by
    have e: w392675 D δ (b 1 / b 3) w144969 =
        (w392675 D δ (b 1 / b 3) w144969+w281531 D δ (existsFrameFlat b) 0) - w281531 D δ (existsFrameFlat b) 0 := by ring
    rw [e]
    refine w720449 N hN _ _ _ _ hL24 ?_ hL204
    calc ω' * N (w392675 D δ (b 1 / b 3) w144969+w281531 D δ (existsFrameFlat b) 0)
        ≤ ω' * (t*max (N w144969) (N (D w144969 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hL128 hL24
      _ = t*max (ω' * N w144969) (ω' * N (D w144969 / L)) := by
          rw [← mul_max_of_nonneg _ _ hL24]; ring
      _ ≤ t*(κ*θ) := mul_le_mul_of_nonneg_left (max_le hL105 hL170) t0
      _ ≤ t*θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := hL15
  have hL54: ω*N (T*w392675 D δ (b 1 / b 3) w144969 / (1 - w144969)^2) ≤
      κ*w737117 N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω*N T*N (w392675 D δ (b 1 / b 3) w144969) ≤ κ*ω' * N (w392675 D δ (b 1 / b 3) w144969) :=
          mul_le_mul_of_nonneg_right w067055 (N.nonneg _)
      _ = κ*(ω' * N (w392675 D δ (b 1 / b 3) w144969)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL34 hL5
  have hL252: ω*N (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c - w281531 D δ b c / (1 - w144969) -
        T*w392675 D δ (b 1 / b 3) w144969 / (1 - w144969)^2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) ≤
      κ*w737117 N D δ b ω ω' t θ := by
    calc _ ≤ ω*(t*max (N T) (N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t*max (ω*N T) (ω*N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t*(κ*θ) := mul_le_mul_of_nonneg_left (max_le hSt (hL50 c (Or.inl rfl))) t0
      _ = κ*(t*θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL15 hL5
  have hlast: ω*N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) ≤
      κ*w737117 N D δ b ω ω' t θ := by
    rw [mul_comm (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact w243458 N ω κ θ t _ _ _ hω hL5 hθ
      (w720449 N hN _ _ _ _ hω (hL50 c (Or.inl rfl)) hL198) hL183 hL15
  have hcc: ω*N ((w281531 D δ b c - w281531 D δ b (w372297 N b)) / (1 - w144969)) ≤
      κ*w737117 N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold w372297
    by_cases hlt: N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg hL5 (le_trans (mul_nonneg t0 hθ.le) hL15)
    · have he: N (b 0) = N (b 1) := le_antisymm hL4 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e: w281531 D δ b c - w281531 D δ b 0 = T*(c*(2*w721339 D δ b)) := by
        unfold w281531; rw [hT]; ring
      rw [e]
      refine w243458 N ω κ θ t _ _ _ hω hL5 hθ hSt ?_ hL15
      rw [map_mul]
      calc N c*N (2*w721339 D δ b) ≤ 1*t := mul_le_mul hc1 (hL144 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨hL96, hL40, (hL88 0).1, hL50, ?_⟩
  have e: w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c - w281531 D δ b (w372297 N b) / (1 - w144969) =
      (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c - w281531 D δ b c / (1 - w144969) -
        T*w392675 D δ (b 1 / b 3) w144969 / (1 - w144969)^2 -
        w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) +
      (w281531 D δ b c - w281531 D δ b (w372297 N b)) / (1 - w144969) +
      T*w392675 D δ (b 1 / b 3) w144969 / (1 - w144969)^2 +
      w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) := by
    ring
  rw [e]
  exact w904638 N hN _ _ _ _ hω (w904638 N hN _ _ _ _ hω
    (w904638 N hN _ _ _ _ hω hL252 hcc) hL54) hlast
theorem w603418 {F: Type} (b: Fin 4 → F) :
    ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]
theorem w916624 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ: F → F) (hδ: w755224 N δ)
    (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) (t: ℝ) (ht: N 2 = t) (hl: lam D b ≠ 0)
    (hL28: lam D (b ∘ Equiv.swap (2: Fin 4) 3) ≠ 0)
    (hT: w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)*(1 - subringIdentity D (b 2 / b 3) / lam D b) = w563421 D b)
    (hL255: N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ 1) (hj: N (2*w721339 D δ b) ≤ t)
    (hm: N (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ t := by
  have t0: 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2: (2: F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have w169351 := w117219 b
  have hb2: ∀ i, (b ∘ Equiv.swap (2: Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := w784881 D δ b hb hl h2
  have e2 := w784881 D δ _ hb2 hL28 h2
  rw [w169351.1, w169351.2.1, w169351.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam subringIdentity at hl'
  have hD: D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have hL34: w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3)*(subringIdentity D (b 2 / b 3) / lam D b) := by
    unfold w392675 lam subringIdentity
    field_simp
    try ring
  have hE: δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2*δ (b 2 / b 3) - b 2 / b 3*δ (b 1 / b 2)) /
        (b 1 / b 2*(b 2 / b 3)) := by
    field_simp
    try ring
  have key: 2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3) = 2*w721339 D δ b +
      w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)*(w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2*δ (b 2 / b 3) - b 2 / b 3*δ (b 1 / b 2)) /
          (b 1 / b 2*(b 2 / b 3))) := by
    rw [e1, e2, hL34, ← hT]
    linear_combination w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)*hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2*(b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have hL262: N ((δ (b 1 / b 3) - b 1 / b 2*δ (b 2 / b 3) - b 2 / b 3*δ (b 1 / b 2)) /
      (b 1 / b 2*(b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)),
      N.nonneg (w392675 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2*δ (b 2 / b 3) - b 2 / b 3*δ (b 1 / b 2)) /
        (b 1 / b 2*(b 2 / b 3)))]
theorem w131288 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (N: AbsoluteValue F ℝ) (hN: IsNonarchimedean N) (δ δ' : F → F) (hδ: w755224 N δ)
    (hL102: w755224 N δ') (hφ: ∃ φ: F, ∀ g, N (δ' g - δ g - φ*D g) ≤ N 2*N g)
    (b: Fin 4 → F) (hs: ∑ i, b i = 0) (hb: ∀ i, b i ≠ 0) (hL4: N (b 0) ≤ N (b 1))
    (h23: N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht: N 2 = t) (hL3: t < 1) (hθ: 0 < θ)
    (hL7: θ < 1 ∧ 0 < t) (hL5: 0 ≤ κ) (hκ: κ < 1) (hω: 0 ≤ ω) (hL24: 0 ≤ ω')
    (hS: w991617 N D δ b ω ω' t θ κ) (hS' : w991617 N D δ (existsFrameFlat b) ω' ω t θ κ)
    (π: Equiv.Perm (Fin 4))
    (hπ: (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1*Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c: F)
    (hc: c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2: (2: F) ≠ 0) :
    max (ω*N (w281531 D δ' (b ∘ π) c)) (κ*w737117 N D δ b ω ω' t θ) =
      max (ω*N (w281531 D δ b (w372297 N b))) (κ*w737117 N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0: 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := w685791 N hN (ht ▸ hL3)
  have hc1: N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hL15: t*θ ≤ w737117 N D δ b ω ω' t θ := le_max_left _ _
  have h23: N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨hL96, hL40, w508649, hL50, hL23⟩ :=
    w722648 D N hN δ hδ b hb hL4 t θ κ ω ω' ht hL3 hθ hL5 hκ hω hL24 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := w633678 N hN _ hL40
  have hL21: 1 - subringIdentity D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hL28: lam D (b ∘ Equiv.swap (2: Fin 4) 3) ≠ 0 := by rw [hL96]; exact mul_ne_zero hl hL21
  have hb2: ∀ i, (b ∘ Equiv.swap (2: Fin 4) 3) i ≠ 0 := fun i => hb _
  have hL173: N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) = N (w563421 D b) := by
    rw [w508649, map_div₀, hu1, div_one]
  have hL51: ω*N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ κ*θ := by rw [hL173]; exact hS.2.1
  have hL158 := (w641377 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, hL84, -⟩
  · have hL17: ω*N (w281531 D δ' (b ∘ Equiv.swap (2: Fin 4) 3) c -
        w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤ κ*w737117 N D δ b ω ω' t θ := by
      have e: w281531 D δ' (b ∘ Equiv.swap (2: Fin 4) 3) c -
          w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b) =
          (w281531 D δ' (b ∘ Equiv.swap (2: Fin 4) 3) c - w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c) +
          (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c -
            w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine w904638 N hN _ _ _ _ hω ?_ hL23
      calc _ ≤ ω*(t*max (N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)))
              (N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (hL158 _ c hφ hb2 hL28 hc1) hω
        _ = t*max (ω*N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)))
              (ω*N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t*(κ*θ) := mul_le_mul_of_nonneg_left (max_le hL51 (hL50 c (Or.inl rfl))) t0
        _ = κ*(t*θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL15 hL5
    rw [w261584 N hN ω _ _ _ hω hL17, map_div₀, hu1, div_one]
  · have hcomp: b ∘ ⇑(Equiv.swap (0: Fin 4) 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have w169351 := w117219 b
    have hL135 := w603418 b
    have hL44: N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) < 1 := hL173 ▸ (hS.2.2.2.1 hL84).1
    obtain ⟨-, hv1⟩ := w633678 N hN _ hL44
    have hne1: 1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have hL47: N ((1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have hL134 := (w840019 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c hb2 hL28).2.1 hne1
    have hL166: ω*N (v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) 1) ≤ κ*θ :=
      hL50 1 (Or.inr ⟨hL84, by simp⟩)
    have hq: ω*N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) /
        (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) ≤ κ*θ := by
      rw [map_div₀, hv1, div_one]; exact hL51
    have hL265: N (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) /
        (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact hL44.le
    have hL267: N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have hL177: ω*N (v930430 D ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c) ≤
        κ*θ := by
      rw [hL134.2]
      refine w904638 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact hL166
      · rw [show (c - 1)*(w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) /
            (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)))^2 =
            w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) / (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) *
            ((c - 1)*(w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) /
              (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)))) by ring]
        refine w722814 N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) /
              (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)))]
    have hL193: ω*N (w563421 D ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1)) ≤
        κ*θ := by
      rw [hL134.1, AbsoluteValue.map_neg]; exact hq
    have hL224: lam D ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2: Fin 4) 3)*(1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) := by
      have e1: lam D ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) =
          subringIdentity D (b 0 / b 2) := by unfold lam; rw [hL135.1, hL135.2]
      have e2: w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) =
          subringIdentity D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2: Fin 4) 3) := by
        unfold w563421; rw [w169351.1, w169351.2.1]
      have w694113: lam D (b ∘ Equiv.swap (2: Fin 4) 3) = subringIdentity D (b 1 / b 2) := by
        unfold lam; rw [w169351.2.1, w169351.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ hL28, w694113, w128128 D _ _ (hb 0) (hb 2),
        w128128 D _ _ (hb 1) (hb 2), w128128 D _ _ (hb 0) (hb 1)]
      ring
    have hL200: lam D ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) ≠ 0 := by
      rw [hL224]; exact mul_ne_zero hL28 hne1
    have hL83: ∀ i, ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2: N (2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ t :=
      w916624 D N hN δ hδ b hb t ht hl hL28 (by rw [w508649, div_mul_cancel₀ _ hL21])
        hL44.le (hS.2.2.2.1 hL84).2 (hS.2.2.2.2 h23).1
    have hE := w744399 D N hN δ hδ (b ∘ Equiv.swap (2: Fin 4) 3) c c hb2 hL28 hL44 hc1
      (N.pos h2)
    have hL247: ω*N (D (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2: Fin 4) 3)*(1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) +
        (c+c)*w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) ≤ κ*θ := by
      refine w904638 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e: D (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) / lam D (b ∘ Equiv.swap (2: Fin 4) 3) =
            v930430 D (b ∘ Equiv.swap (2: Fin 4) 3) 1 - w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) -
              w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)*w563421 D (b ∘ Equiv.swap (2: Fin 4) 3) := by
          unfold v930430; ring
        rw [e]
        exact w720449 N hN _ _ _ _ hω (w720449 N hN _ _ _ _ hω hL166 hL51)
          (w722814 N _ _ _ _ hω hL51 hL44.le)
      · rw [mul_comm (c+c)]
        refine w722814 N _ _ _ _ hω hL51 ((hN _ _).trans (max_le hc1 hc1))
    have hL17: ω*N (w281531 D δ' ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c -
        -(w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
          (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2) ≤ κ*w737117 N D δ b ω ω' t θ := by
      have e: w281531 D δ' ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c -
          -(w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
            (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2 =
          (w281531 D δ' ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c -
            w281531 D δ ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c) +
          (w281531 D δ ((b ∘ Equiv.swap (2: Fin 4) 3) ∘ Equiv.swap (0: Fin 4) 1) c +
            (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c - 2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3) *
              (D (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2: Fin 4) 3) *
                  (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) +
                (c+c)*w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) /
              (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2) +
          2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3) *
              (D (w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2: Fin 4) 3) *
                  (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))) +
                (c+c)*w563421 D (b ∘ Equiv.swap (2: Fin 4) 3)) /
              (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2 -
          (w281531 D δ (b ∘ Equiv.swap (2: Fin 4) 3) c -
            w281531 D δ b (w372297 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
              (1+w563421 D (b ∘ Equiv.swap (2: Fin 4) 3))^2 := by ring
      rw [e]
      have hL147: ∀ z a a' : F, N z ≤ N 2*max (N a) (N a') →
          ω*N a ≤ κ*θ → ω*N a' ≤ κ*θ → ω*N z ≤ κ*w737117 N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω*N z ≤ ω*(t*max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t*max (ω*N a) (ω*N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t*(κ*θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ*(t*θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hL15 hL5
      refine w720449 N hN _ _ _ _ hω (w904638 N hN _ _ _ _ hω
        (w904638 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact hL147 _ _ _ (hL158 _ c hφ hL83 hL200 hc1) hL193 hL177
      · exact hL147 _ _ _ hE hL51 hL177
      · rw [map_div₀, hL47, div_one, mul_comm (2*w721339 D δ (b ∘ Equiv.swap (2: Fin 4) 3))]
        exact w243458 N ω κ θ t _ _ _ hω hL5 hθ hL247 hj2 hL15
      · rw [map_div₀, hL47, div_one]; exact hL23
    rw [w261584 N hN ω _ _ _ hω hL17, map_div₀, hL47, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]
theorem w511384 {F: Type} (b: Fin 4 → F): existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl
theorem w907164 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w859662 w (existsFrameFlat b) = existsFrameFlat (w859662 w b) := by
  funext i
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h3: w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h3, Equiv.swap_apply_def]
theorem w018492 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    (∃ σ: Perm (Fin 4), w859662 w v = v ∘ σ) ∧ ∃ σ: Perm (Fin 4), existsFrameFlat (w859662 w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ: Perm (Fin 4), w859662 w v = v ∘ σ := ⟨_*_, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ*(Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3), ?_⟩
  have e: existsFrameFlat (w859662 w v) =
      w859662 w v ∘ ⇑(Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3: Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [existsFrameFlat, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl
theorem w370929 {F: Type} [Field F] (w: Valuation F Γ) (hL18: ∀ g, primrecSucc (w g) = 0)
    (a b: F): w a < w b ↔ v115716 (w a) < v115716 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, hL100, -⟩ := w921634
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb: w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha: w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (hL100 _ _ hb ha (by rw [hL18, hL18]) hc) (not_le.mpr hab)
theorem w238335 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  by_cases h1: w (b 1) < w (b 0) <;> by_cases h3: w (b 3) < w (b 2) <;>
    simp [w859662, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩
theorem w349689 (a b: ℝ) (ha: 0 ≤ a) (hb: 0 ≤ b) :
    max (a^4) (b^4) = max a b^4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]
theorem w934694 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := w921634
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)
theorem w084109 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) :
    v115716 (w822701 D w δ v) =
      (wt w v*v115716 (w (w281531 D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0))))^4 := by
  obtain ⟨hmul, w157548, w462571, h0, -⟩ := w921634
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (maxCoordinateValuation w v)
  have e1: ((v115716 (w (v 0))*v115716 (w (v 1)))^(1 / 4: ℝ))^4 = v115716 (w (v 0))*v115716 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2: (v115716 (maxCoordinateValuation w v)^(1 / 2: ℝ))^4 = v115716 (maxCoordinateValuation w v)^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold w822701 wt
  rw [w157548, map_mul, map_mul, map_pow, hmul, hmul, w462571, w462571, mul_pow, div_pow, e1, e2]
  ring
theorem w157324 {F: Type} [Field F] (w w' : Valuation F Γ)
    (hL10: ∀ g, v115716 (w' g) = v115716 (w g)) (hL18: ∀ g, primrecSucc (w g) = 0) (b: Fin 4 → F) :
    ∃ π: Perm (Fin 4), w859662 w' b = w859662 w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))) ∨
        (π = Equiv.swap 0 1*Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)) ∧
          v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := w921634
  have hA: ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [hL10, hL10]; exact (w370929 w hL18 _ _).mp h)
  have hB: ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      v115716 (w (b i)) = v115716 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [hL10, hL10] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1: w (b 1) < w (b 0)
  · have hL13 := hA _ _ h1
    by_cases h3: w (b 3) < w (b 2)
    · have hL6 := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6], Or.inl (Or.inl rfl)⟩
    · by_cases hL6: w' (b 3) < w' (b 2)
      · have e := hB _ _ hL6 h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6], Or.inl (Or.inl rfl)⟩
  · by_cases hL13: w' (b 1) < w' (b 0)
    · have e1 := hB _ _ hL13 h1
      by_cases h3: w (b 3) < w (b 2)
      · have hL6 := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases hL6: w' (b 3) < w' (b 2)
        · have e := hB _ _ hL6 h3
          exact ⟨Equiv.swap 0 1*Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1],
              by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3: w (b 3) < w (b 2)
      · have hL6 := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6], Or.inl (Or.inl rfl)⟩
      · by_cases hL6: w' (b 3) < w' (b 2)
        · have e := hB _ _ hL6 h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [w859662, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [w859662, h1, hL13, h3, hL6],
            Or.inl (Or.inl rfl)⟩
theorem w574476 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w w' : Valuation F Γ) (hL10: ∀ g, v115716 (w' g) = v115716 (w g)) (hL18: ∀ g, primrecSucc (w g) = 0)
    (δ' : F → F) (b: Fin 4 → F) :
    ∃ π: Perm (Fin 4), ∃ c: F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))) ∨
        (π = Equiv.swap 0 1*Equiv.swap 2 3 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)) ∧
          v115716 (w (w859662 w b 2)) = v115716 (w (w859662 w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ v115716 (w (w859662 w b 0)) = v115716 (w (w859662 w b 1)))) ∧
      v115716 (w822701 D w' δ' (w859662 w' b)) = (wt w (w859662 w b)*v115716 (w (w281531 D δ' (w859662 w b ∘ π) c)))^4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := w921634
  obtain ⟨π, w601777, hπ⟩ := w157324 w w' hL10 hL18 b
  have hs' := (w238335 w' b).1
  rw [w601777] at hs'
  set B := w859662 w b with w332491
  have hL202: v115716 (w' (B (π 0)))*v115716 (w' (B (π 1))) = v115716 (w (B 0))*v115716 (w (B 1)) := by
    rw [hL10, hL10]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have hL254: v115716 (maxCoordinateValuation w' (B ∘ π)) = v115716 (maxCoordinateValuation w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, hL10]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← hL10]; exact hmono _ _ (hle' _)
  have hwt: wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [hL254]; simp only [Function.comp_apply]; rw [hL202]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc: w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq: w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg v115716 heq
      rw [hL10, hL10] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [w601777, w084109, hwt, hL10]
theorem w350246 (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (L Θ: Γ)
    (hN: Arithmetic.FourTermFunctionFields.w582286 u S L Θ) (hL19: Arithmetic.FourTermFunctionFields.w526652 u S Θ) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ Y < max (w580876 D S.finsuppStrictBound S.δ0 u) (S.finsuppStrictBound 2^4*Θ^2) ∧
      ∀ d, ∀ b ∈ [u, existsFrameFlat u],
        logLeNatAbs (max (w680947 D (S.w d) (S.δ d) b) Y) = logLeNatAbs (max (w680947 D S.finsuppStrictBound S.δ0 b) Y) := by
  obtain ⟨hmul, -, w462571, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, hL136⟩ := w921634
  obtain ⟨hL3, hθ, hL7, hκ, hH⟩ := w180240 K F D u hu S L Θ hN hL19
  obtain ⟨N, w653920, hL2⟩ := habs F S.finsuppStrictBound
  set t := v115716 (S.finsuppStrictBound 2) with w467053
  set θ := Real.sqrt (v115716 Θ) with w394272
  set κ := w927159 t θ with w615772
  have hL258: (⇑N: F → ℝ) = fun g => v115716 (S.finsuppStrictBound g) := funext hL2
  have ht: N 2 = t := hL2 2
  have hL87: 0 < t := hL7.2
  have hL60: 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hL61: w755224 N S.δ0 := by rw [hL258]; exact happ F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
  have hL137: ∀ d, w755224 N (S.δ d) := fun d => by
    have e: (fun g => v115716 (S.w d g)) = (⇑N: F → ℝ) :=
      funext fun g => (hL136 K F D S d g).trans (hL2 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have hL146: ∀ d, ∃ φ: F, ∀ g, N (S.δ d g - S.δ0 g - φ*D g) ≤ N 2*N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := w921634.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [hL2, Nat.cast_ofNat] using e
  have hL72: ∀ B: Fin 4 → F,
      w372297 (⇑N) B = if S.finsuppStrictBound (B 0) < S.finsuppStrictBound (B 1) then (1 / 7: F) else 0 := fun B => by
    unfold w372297; rw [hL2, hL2]; exact if_congr (w370929 S.finsuppStrictBound S.hPrimrecSuccEqZero _ _).symm rfl rfl
  have hL115: ∀ b, v115716 (w680947 D S.finsuppStrictBound S.δ0 b) = (wt S.finsuppStrictBound (w859662 S.finsuppStrictBound b) *
      N (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) (w372297 (⇑N) (w859662 S.finsuppStrictBound b))))^4 := fun b => by
    rw [hL72, hL2]; exact w084109 D S.finsuppStrictBound S.δ0 (w859662 S.finsuppStrictBound b)
  simp only [← hL2] at hH
  have hL80 := hH (w859662 S.finsuppStrictBound u) (by simp)
  have hL63 := hH (existsFrameFlat (w859662 S.finsuppStrictBound u)) (by simp)
  have hL54 := w511384 (w859662 S.finsuppStrictBound u)
  rw [hL54] at hL63
  obtain ⟨w229605, w406952⟩ : ∃ M, M = w737117 N D S.δ0 (w859662 S.finsuppStrictBound u) (wt S.finsuppStrictBound (w859662 S.finsuppStrictBound u))
      (wt S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound u))) t θ := ⟨_, rfl⟩
  have hL119: 0 < w229605 := by
    rw [w406952]; simp only [w737117]; exact lt_of_lt_of_le (mul_pos hL87 hθ) (le_max_left _ _)
  have hL160: 0 ≤ κ*w229605 := (mul_pos hL60 hL119).le
  have key: ∀ B ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)], ∀ b, w859662 S.finsuppStrictBound b = B → ∀ d,
      ∃ X: ℝ, 0 ≤ X ∧ v115716 (w680947 D (S.w d) (S.δ d) b) = (wt S.finsuppStrictBound B*X)^4 ∧
        max (wt S.finsuppStrictBound B*X) (κ*w229605) =
          max (wt S.finsuppStrictBound B*N (w281531 D S.δ0 B (w372297 (⇑N) B))) (κ*w229605) := by
    intro B hB b w224255 d
    obtain ⟨σ, hσ⟩ : ∃ σ: Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := w018492 S.finsuppStrictBound u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs: ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have hL130: ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have hL253: N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        w991617 N D S.δ0 B (wt S.finsuppStrictBound B) (wt S.finsuppStrictBound (existsFrameFlat B)) t θ κ ∧
        w991617 N D S.δ0 (existsFrameFlat B) (wt S.finsuppStrictBound (existsFrameFlat B)) (wt S.finsuppStrictBound B) t θ κ ∧
        w737117 N D S.δ0 B (wt S.finsuppStrictBound B) (wt S.finsuppStrictBound (existsFrameFlat B)) t θ = w229605 := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨hL80.1, hL80.2.1, hL80.2.2, hL63.2.2, w406952.symm⟩
      · rw [hL54]
        refine ⟨hL63.1, hL63.2.1, hL63.2.2, hL80.2.2, ?_⟩
        rw [w406952]; simp only [w737117, hL54]; congr 1; exact max_comm _ _
    obtain ⟨hL4, h23, hS, hS', hL15⟩ := hL253
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      w574476 D S.finsuppStrictBound (S.w d) (hL136 K F D S d) S.hPrimrecSuccEqZero (S.δ d) b
    rw [w224255] at hπ hc hy
    refine ⟨N (w281531 D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← hL2] at hy; exact hy
    · rw [← hL15]
      simp only [← hL2] at hπ hc
      rcases hπ with hπ | hπ
      · exact w202695 D N w653920 S.δ0 (S.δ d) hL61 (hL137 d) (hL146 d) B hs hL130 hL4 h23 t θ κ _ _
          ht hL3 hθ hL7 hL60.le hκ
          (w934694 _ _) (w934694 _ _) hS hS' π hπ c hc
      · exact w131288 D N w653920 S.δ0 (S.δ d) hL61 (hL137 d) (hL146 d) B hs hL130 hL4 h23 t θ κ _ _
          ht hL3 hθ hL7 hL60.le hκ (w934694 _ _) (w934694 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact hL87))
  obtain ⟨Y, w597482, w691647, w774199⟩ := hex ((κ*w229605)^4) (pow_pos (mul_pos hL60 hL119) 4)
  have hL21: ∀ a: Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact w597482 (le_antisymm e zero_le)
  refine ⟨Y, w597482, w691647, ?_, ?_⟩
  · apply hlt
    have hΘ: v115716 Θ = θ^2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [w580876]
    rw [w774199, hmax, hmax, hL115, hL115, w907164,
      hmul, w462571, w462571, hΘ, w349689 _ _ (mul_nonneg (w934694 _ _) (N.nonneg _))
        (mul_nonneg (w934694 _ _) (N.nonneg _)),
      show t^4*(θ^2)^2 = (t*θ)^4 by ring,
      w349689 _ _ (le_max_of_le_left (mul_nonneg (w934694 _ _) (N.nonneg _)))
        (mul_pos hL87 hθ).le, max_comm (max _ _) (t*θ)]
    have e: max (t*θ) (max (wt S.finsuppStrictBound (w859662 S.finsuppStrictBound u) *
        N (w281531 D S.δ0 (w859662 S.finsuppStrictBound u) (w372297 (⇑N) (w859662 S.finsuppStrictBound u))))
        (wt S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound u)) *
          N (w281531 D S.δ0 (existsFrameFlat (w859662 S.finsuppStrictBound u)) (w372297 (⇑N) (existsFrameFlat (w859662 S.finsuppStrictBound u)))))) = w229605 := by
      rw [w406952]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos hL119 4) (pow_lt_one₀ hL60.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (hL21 _) (hL21 _)).mpr
    have hb' : w859662 S.finsuppStrictBound b ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [w907164]; simp
    obtain ⟨X, w966046, w872320, w334160⟩ := key _ hb' b rfl d
    rw [hmax, hmax, w774199, w872320, hL115 b,
      w349689 _ _ (mul_nonneg (w934694 _ _) w966046) hL160,
      w349689 _ _ (mul_nonneg (w934694 _ _) (N.nonneg _)) hL160, w334160]
end w818691
theorem w818691: w731940 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hL19
  exact ⟨Arithmetic.FourTermFunctionFields.w818691.w349842 K F D u hu S L Θ hN hL19,
    Arithmetic.FourTermFunctionFields.w818691.w350246 K F D u hu S L Θ hN hL19⟩
end Arithmetic.FourTermFunctionFields
end
end
end
