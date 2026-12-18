import Conjectures.Goldbach.AlreadFourTerm.Geometry.ConstantFieldLifts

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
namespace w440416
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
section
variable [CharZero F] {w v: Valuation F Γ} {δ: F → F} {t: F} {u: Fin 4 → F}
theorem v879065.w499420 (E: v879065 D w v δ t u) (τ: Perm (Fin 4)) {b: Fin 4 → F} (hb: b = u ∘ τ)
    {L Θ: Γ} (hL1: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3))
    (hS: w (b 0+b 1) < maxCoordinateValuation w b) (hsum: w (b 2+b 3) = w (b 0+b 1))
    (hH: SubDegLowFlagData D w δ b Θ) (hL27: SubDegLowFlagData D w δ (existsFrameFlat b) Θ) (hΘ: Θ ≠ 0) (hL5: primrecSucc Θ = 0)
    (hL: w (lam D b) = L) (hL' : w (lam D (existsFrameFlat b)) = L) (hL6: L ≠ 0) (hL7: primrecSucc L = 0) :
    primrecSucc (w (b 1 / b 3)) = 0 ∧ 0 ≤ primrecSucc (w822701 D w δ b) ∧
    (8 ∣ primrecSucc (w (b 0 / b 1)) → 0 ≤ primrecSucc (w (b 0 / b 1*w563421 D b^8)) ∧
      0 ≤ primrecSucc (w (b 0 / b 1*w721339 D δ b^8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ primrecSucc (w574720 D w b)) ∧
    (primrecSucc (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (w822701 D w δ b ≠ 0 → primrecSucc (w822701 D w δ b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        w822701 D w δ b = w (b 0*b 1*(w563421 D b*w721339 D δ b / 4)^4 / b 3^2) ∧
        w574720 D w b = w (b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2)) ∧
      (w574720 D w b ≠ 0 → primrecSucc (w574720 D w b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        w574720 D w b = w (b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2))) := by
  have hL3: ∀ i, b i ∈ w840301 D δ u := w812688 hb
  have bne: ∀ i, b i ≠ 0 := fun i => (E.w557745 hb i).1
  have hL0: ∀ i, w062698 w v (b i) := fun i => E.w330209 (hL3 i)
  have hA: primrecSucc (v (b 1)) = primrecSucc (v (b 3)) := by
    rcases w196516 hL1 h23 with h | h
    · have hb' : existsFrameFlat b = u ∘ ⇑(τ*w929975) := by rw [hb, w245505]
      have hn: maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by rw [w623313, w641135]
      have h' := E.w876683 (τ*w929975) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) hL27 hΘ
        hL5 hL' hL7 hL6
      exact h'.symm
    · exact E.w876683 τ hb hL1 h.symm hH hΘ hL5 hL hL7 hL6
  have hL12: primrecSucc (v (b 1)) = primrecSucc (maxCoordinateValuation v u) := by
    rcases w196516 hL1 h23 with h | h
    · exact E.w062016 hb (j := 1) (fun i => h ▸ w046069 w b i)
    · rw [hA]; exact E.w062016 hb (j := 3) (fun i => h ▸ w046069 w b i)
  have hL15: primrecSucc (v (b 3)) = primrecSucc (maxCoordinateValuation v u) := by rw [← hA]; exact hL12
  have hL59: primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0)) := E.w345801 (hL3 0) (hL3 1) (bne 0) (bne 1) hL1
  obtain ⟨m, hm⟩ : ∃ m: ℕ, (m: ℤ) = primrecSucc (v (b 0)) - primrecSucc (maxCoordinateValuation v u) :=
    ⟨(primrecSucc (v (b 0)) - primrecSucc (maxCoordinateValuation v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hL50: m = 0 ∨ 7 ≤ m := by have := (E.w557745 hb 0).2.2; omega
  have hom: primrecSucc (v (b 0 / b 1)) = m := by rw [w751316 v (bne 0) (bne 1), hL12, hm]
  have hL53: primrecSucc (w (b 0 / b 1)) = m := by
    have: primrecSucc (w (b 0 / b 1)) = primrecSucc (v (b 0 / b 1)) := (hL0 0).evalLePow (hL0 1)
    rw [this, hom]
  have hvm: v (b 0 / b 1) = v t^m := by
    rw [w778248 E.w835325 E.w326395 (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have hL101: v (b 1 / b 3) = 1 := by
    rw [w778248 E.w835325 E.w326395 (div_ne_zero (bne 1) (bne 3)), w751316 v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have hL79: w062698 w v (lam D b) := by rw [hb]; exact E.w330209 (w563498 (τ 1) (τ 3))
  have hL10: lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hL6 hL.symm
  have hL66: v (lam D b) = 1 := by
    rw [w778248 E.w835325 E.w326395 hL10, ← show primrecSucc (w (lam D b)) = primrecSucc (v (lam D b)) from hL79, hL, hL7,
      zpow_zero]
  obtain ⟨hL43, w108479, hL22, hL16, hL23, w056814⟩ := w239382 E.loc b bne m hvm hL101 hL66
  have hL45: w062698 w v (w563421 D b) := by
    rw [hb]; exact (E.w330209 (w563498 (τ 0) (τ 1))).evalLePow (E.w330209 (w563498 (τ 1) (τ 3)))
  have hL57: w062698 w v (w721339 D δ b) := by rw [hb]; exact E.w330209 (w394175 τ)
  have hL30: ∀ c: F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → w062698 w v (v930430 D b c) := by
    intro c hc; rw [hb]; exact E.w330209 (w625838 τ hc)
  have hL32: ∀ c: F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → w062698 w v (w281531 D δ b c) := by
    intro c hc; rw [hb]; exact E.w330209 (w256044 τ hc)
  have hL9: v (1 / 7: F) = 1 := by
    rw [map_div₀, map_one, show (7: F) = ((7: ℕ): F) by norm_num, E.w687516 (by norm_num), div_one]
  have hv1: v (1: F) ≤ 1 := le_of_eq (map_one v)
  have hL108: v (0: F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt: 0 < m → w (b 0) < w (b 1) := fun h =>
    E.v746011 (hL3 0) (hL3 1) (bne 0) (bne 1) (by omega)
  have hL21: m = 7 → v (v930430 D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := w056814 (by omega); subst h7; simpa [one_div] using this
  have hL41: m = 8 → v (v930430 D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro w376869; have := w056814 (by omega); subst w376869; simpa [one_div] using this
  have hL29: v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ: (v t)⁻¹ ≤ (v t^2)⁻¹ := by
    rw [inv_le_inv₀ (v585129 hL29) (v585129 (pow_ne_zero 2 hL29))]
    calc v t^2 = v t*v t := sq _
      _ ≤ v t*1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have hL55: v t^(-1: ℤ) < v t^(-2: ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (v585129 hL29) E.loc.lt (by norm_num)
  have hL83: v (1 / 8: F) = 1 := by
    rw [map_div₀, map_one, show (8: F) = ((8: ℕ): F) by norm_num, E.w687516 (by norm_num), div_one]
  have hL71: ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have hL93: w062698 w v (56: F) := by simpa using E.w902978 56
  have hL100: w062698 w v (28: F) := by simpa using E.w902978 28
  have hL56: primrecSucc (v (56: F)) = 0 := by
    rw [show (56: F) = ((56: ℕ): F) by norm_num, E.w687516 (by norm_num), normRightCongrRight]
  have hL90: primrecSucc (v (28: F)) = 0 := by
    rw [show (28: F) = ((28: ℕ): F) by norm_num, E.w687516 (by norm_num), normRightCongrRight]
  have Ha: primrecSucc (w (b 1 / b 3)) = 0 := by
    rw [show primrecSucc (w (b 1 / b 3)) = primrecSucc (v (b 1 / b 3)) from (hL0 1).evalLePow (hL0 3),
      w751316 v (bne 1) (bne 3), hA, sub_self]
  have hL64: w (b 0) < w (b 1) → maxCoordinateValuation w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1: w (b 0+b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn: maxCoordinateValuation w b = w (b 3) := by
      rcases w196516 hL1 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra hL42
    have h2: w (b 2) < w (b 3) := lt_of_le_of_ne h23 hL42
    have e2: w (b 2+b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have hL94: 0 ≤ primrecSucc (w822701 D w δ b) := by
    obtain ⟨j, hj, hL60⟩ : ∃ j, maxCoordinateValuation w b = w (b j) ∧ primrecSucc (v (b j)) = primrecSucc (maxCoordinateValuation v u) := by
      rcases w196516 hL1 h23 with h | h
      · exact ⟨1, h, hL12⟩
      · exact ⟨3, h, hL15⟩
    have key: ∀ c: F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ primrecSucc (w (b 0*b 1*w281531 D δ b c^4) / maxCoordinateValuation w b^2) := by
      intro c hc w672386
      rw [hj, ← map_pow, ← map_div₀]
      have hvc: v c ≤ 1 := by rcases hc with rfl | rfl; exact hL108; exact hL9.le
      have hL33: w062698 w v (w281531 D δ b c) := hL32 c (by rcases hc with rfl | rfl <;> simp)
      apply E.w933890 ((((hL0 0).mul (hL0 1)).mul (hL33.pow 4)).evalLePow ((hL0 j).pow 2))
      intro hx
      have hy0: w281531 D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w751316 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), w076531 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        w076531 v (bne 0) (bne 1), w845231, w845231, hL60, hL12]
      rcases hL50 with h0 | h7
      · have := E.w947265 ((hL23 h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases hL37: m = 7
        · have hL40 := w672386 (by omega); subst hL40
          have h2: v (w281531 D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (hL16 (1 / 7) hL9.le).trans (max_le (hL21 hL37) le_rfl)
          have := E.w791527 h2 hy0
          push_cast; omega
        · have h2: v (w281531 D δ b c) ≤ (v t^2)⁻¹ := (hL16 c hvc).trans (max_le (hL22 c hvc) hπ)
          have := E.w878283 h2 hy0
          push_cast; omega
    unfold w822701
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc: 8 ∣ primrecSucc (w (b 0 / b 1)) → 0 ≤ primrecSucc (w (b 0 / b 1*w563421 D b^8)) ∧
      0 ≤ primrecSucc (w (b 0 / b 1*w721339 D δ b^8)) := by
    intro w376869
    rw [hL53] at w376869
    have hL8: m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.w933890 (((hL0 0).evalLePow (hL0 1)).mul (hL45.pow 8))
      intro hx
      have h0: w563421 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w076531 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), w845231, hom]
      rcases hL8 with h | h
      · have := E.w947265 (hL23 h).1 h0; push_cast; omega
      · have := E.w791527 hL43 h0; push_cast; omega
    · apply E.w933890 (((hL0 0).evalLePow (hL0 1)).mul (hL57.pow 8))
      intro hx
      have h0: w721339 D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w076531 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), w845231, hom]
      rcases hL8 with h | h
      · have := E.w947265 (hL23 h).2.1 h0; push_cast; omega
      · have := E.w791527 w108479 h0; push_cast; omega
  have hL70: w (b 2) = w (b 3) → 0 ≤ primrecSucc (w574720 D w b) := by
    intro hL28
    have h2n: primrecSucc (v (b 2)) = primrecSucc (maxCoordinateValuation v u) := by
      have := congrArg primrecSucc hL28
      rw [show primrecSucc (w (b 2)) = primrecSucc (v (b 2)) from hL0 2,
        show primrecSucc (w (b 3)) = primrecSucc (v (b 3)) from hL0 3] at this
      omega
    have key: ∀ c: F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ primrecSucc (w (b 0*b 1*b 3*v930430 D b c^4 / b 2^3)) := by
      intro c hc w672386
      have hvc: v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact hL9.le
      have hL33: w062698 w v (v930430 D b c) := hL30 c (by rcases hc with rfl | rfl <;> simp)
      apply E.w933890 (((((hL0 0).mul (hL0 1)).mul (hL0 3)).mul (hL33.pow 4)).evalLePow ((hL0 2).pow 3))
      intro hx
      have hL11: v930430 D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have hL14 := mul_ne_zero (bne 0) (bne 1)
      have hL18 := mul_ne_zero hL14 (bne 3)
      rw [w751316 v (mul_ne_zero hL18 (pow_ne_zero _ hL11)) (pow_ne_zero _ (bne 2)),
        w076531 v hL18 (pow_ne_zero _ hL11), w076531 v hL14 (bne 3), w076531 v (bne 0) (bne 1),
        w845231, w845231, hL12, hL15, h2n]
      rcases hL50 with h0 | h7
      · have := E.w947265 ((hL23 h0).2.2 c hvc).1 hL11
        push_cast; omega
      · by_cases hL37: m = 7
        · have hL40 := w672386 (by omega); subst hL40
          have := E.w791527 (hL21 hL37) hL11
          push_cast; omega
        · have := E.w878283 (hL22 c hvc) hL11
          push_cast; omega
    unfold w574720
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have hL97: primrecSucc (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (w822701 D w δ b ≠ 0 → primrecSucc (w822701 D w δ b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        w822701 D w δ b = w (b 0*b 1*(w563421 D b*w721339 D δ b / 4)^4 / b 3^2) ∧
        w574720 D w b = w (b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2)) ∧
      (w574720 D w b ≠ 0 → primrecSucc (w574720 D w b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        w574720 D w b = w (b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2)) := by
    intro hL75
    rw [hL53] at hL75 ⊢
    have mpos: 0 < m := by omega
    have hL25 := hlt mpos
    obtain ⟨hn3, hL28⟩ := hL64 hL25
    have h2n: primrecSucc (v (b 2)) = primrecSucc (maxCoordinateValuation v u) := by
      have := congrArg primrecSucc hL28
      rw [show primrecSucc (w (b 2)) = primrecSucc (v (b 2)) from hL0 2,
        show primrecSucc (w (b 3)) = primrecSucc (v (b 3)) from hL0 3] at this
      omega
    have hL36: w822701 D w δ b = w (b 0*b 1*w281531 D δ b (1 / 7)^4 / b 3^2) := by
      unfold w822701; rw [if_pos hL25, hn3, ← map_pow, ← map_div₀]
    have hL34: w574720 D w b = w (b 0*b 1*b 3*v930430 D b (1 / 7)^4 / b 2^3) := by
      unfold w574720; rw [if_pos hL25]
    have hL39: v930430 D b (1 / 7) = v930430 D b (1 / 8)+w563421 D b^2 / 56 := by unfold v930430; ring
    have hL35: w281531 D δ b (1 / 7) = w281531 D δ b (1 / 8)+w563421 D b*w721339 D δ b / 28 := by
      unfold w281531; ring
    have hL58 := hL30 (1 / 7) (by simp)
    have hL74 := hL30 (1 / 8) (by simp)
    have hL61 := hL32 (1 / 7) (by simp)
    have hL87 := hL32 (1 / 8) (by simp)
    have hL89: w062698 w v (w563421 D b^2 / 56) := (hL45.pow 2).evalLePow hL93
    have hL86: w062698 w v (w563421 D b*w721339 D δ b / 28) := (hL45.mul hL57).evalLePow hL100
    have dom: ∀ x: F, v x ≤ (v t)⁻¹ → ∀ y: F, y ≠ 0 → primrecSucc (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [w778248 E.w835325 E.w326395 hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hL55
    have hL65: m = 8 → w563421 D b ≠ 0 → primrecSucc (v (w563421 D b)) = -1 →
        w574720 D w b = w (b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2) := by
      intro w376869 hL2 hto
      have hy: w563421 D b^2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ hL2) (by norm_num)
      have hyo: primrecSucc (v (w563421 D b^2 / 56)) = -2 := by
        rw [w751316 v (pow_ne_zero _ hL2) (by norm_num), w845231, hto, hL56]; norm_num
      have hW: w (v930430 D b (1 / 7)) = w (w563421 D b^2 / 56) := by
        rw [hL39]
        exact E.w354250 hL74 hL89 (by rw [← hL39]; exact hL58) (dom _ (hL41 w376869) _ hy hyo)
      have e1: b 0*b 1*b 3*v930430 D b (1 / 7)^4 / b 2^3 =
          b 0*b 1 / b 3^2*(b 3 / b 2)^3*v930430 D b (1 / 7)^4 := by
        have := bne 2; have := bne 3; field_simp
      have e2: b 0*b 1*(w563421 D b^2 / 8)^4 / b 3^2 =
          b 0*b 1 / b 3^2*(w563421 D b^2 / 56*7)^4 := by ring
      have h32: w (b 3 / b 2) = 1 := by rw [map_div₀, hL28, div_self (hL71 3)]
      rw [hL34, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.w372568]
      simp only [one_pow, mul_one]
    refine ⟨hL25, ?_, ?_⟩
    · intro hy0 hyo
      have hL13: w281531 D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [hL36, h0]; simp
      have hL104: (m: ℤ)+4*primrecSucc (v (w281531 D δ b (1 / 7))) = 0 := by
        rw [hL36, show primrecSucc (w (b 0*b 1*w281531 D δ b (1 / 7)^4 / b 3^2)) =
          primrecSucc (v (b 0*b 1*w281531 D δ b (1 / 7)^4 / b 3^2)) from
          (((hL0 0).mul (hL0 1)).mul (hL61.pow 4)).evalLePow ((hL0 3).pow 2)] at hyo
        rw [w751316 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hL13))
          (pow_ne_zero _ (bne 3)), w076531 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hL13),
          w076531 v (bne 0) (bne 1), w845231, w845231, hL12, hL15] at hyo
        push_cast at hyo; omega
      have hy2 := E.w878283 ((hL16 _ hL9.le).trans (max_le (hL22 _ hL9.le) hπ)) hL13
      have hL80: m = 7 → -1 ≤ primrecSucc (v (w281531 D δ b (1 / 7))) := fun h7 =>
        E.w791527 ((hL16 _ hL9.le).trans (max_le (hL21 h7) le_rfl)) hL13
      have hL8: m = 8 := by
        by_cases h7: m = 7
        · have := hL80 h7; omega
        · omega
      have hL63: primrecSucc (v (w281531 D δ b (1 / 7))) = -2 := by omega
      have hL114: v (w281531 D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (hL16 _ hL83.le).trans (max_le (hL41 hL8) le_rfl)
      have hL76: v (w281531 D δ b (1 / 7)) = v t^(-2: ℤ) := by
        rw [w778248 E.w835325 E.w326395 hL13, hL63]
      have hL48: v (w281531 D δ b (1 / 8)) < v (w281531 D δ b (1 / 7)) := by
        rw [hL76]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hL55
      have hL24: v (w563421 D b*w721339 D δ b / 28) = v (w281531 D δ b (1 / 7)) := by
        have: w563421 D b*w721339 D δ b / 28 = w281531 D δ b (1 / 7) - w281531 D δ b (1 / 8) := by
          rw [hL35]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v hL48]
      have hL49: w563421 D b*w721339 D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at hL24; exact hL13 ((Valuation.zero_iff v).1 hL24.symm)
      have hL2: w563421 D b ≠ 0 := by intro h0; apply hL49; rw [h0]; ring
      have hj0: w721339 D δ b ≠ 0 := by intro h0; apply hL49; rw [h0]; ring
      have hL115: primrecSucc (v (w563421 D b))+primrecSucc (v (w721339 D δ b)) = -2 := by
        have := congrArg primrecSucc hL24
        rw [w751316 v (mul_ne_zero hL2 hj0) (by norm_num), w076531 v hL2 hj0, hL90, hL63] at this
        omega
      have hto := E.w791527 hL43 hL2
      have hL60 := E.w791527 w108479 hj0
      have hW: w (w281531 D δ b (1 / 7)) = w (w563421 D b*w721339 D δ b / 28) := by
        rw [hL35]
        exact E.w354250 hL87 hL86 (by rw [← hL35]; exact hL61) (by rw [hL24]; exact hL48)
      refine ⟨by omega, ?_, hL65 hL8 hL2 (by omega)⟩
      have w694113: b 0*b 1*w281531 D δ b (1 / 7)^4 / b 3^2 =
          b 0*b 1 / b 3^2*w281531 D δ b (1 / 7)^4 := by ring
      have hL67: b 0*b 1*(w563421 D b*w721339 D δ b / 4)^4 / b 3^2 =
          b 0*b 1 / b 3^2*(w563421 D b*w721339 D δ b / 28*7)^4 := by ring
      rw [hL36, w694113, hL67]
      simp only [map_mul, map_pow]
      rw [hW, E.w372568]
      simp only [mul_one]
    · intro hL11 w884877
      have hL20: v930430 D b (1 / 7) ≠ 0 := by intro h0; apply hL11; rw [hL34, h0]; simp
      have hL14 := mul_ne_zero (bne 0) (bne 1)
      have hL18 := mul_ne_zero hL14 (bne 3)
      have hL104: (m: ℤ)+4*primrecSucc (v (v930430 D b (1 / 7))) = 0 := by
        rw [hL34, show primrecSucc (w (b 0*b 1*b 3*v930430 D b (1 / 7)^4 / b 2^3)) =
          primrecSucc (v (b 0*b 1*b 3*v930430 D b (1 / 7)^4 / b 2^3)) from
          ((((hL0 0).mul (hL0 1)).mul (hL0 3)).mul (hL58.pow 4)).evalLePow ((hL0 2).pow 3)] at w884877
        rw [w751316 v (mul_ne_zero hL18 (pow_ne_zero _ hL20)) (pow_ne_zero _ (bne 2)),
          w076531 v hL18 (pow_ne_zero _ hL20), w076531 v hL14 (bne 3), w076531 v (bne 0) (bne 1),
          w845231, w845231, hL12, hL15, h2n] at w884877
        push_cast at w884877; omega
      have hz2 := E.w878283 (hL22 _ hL9.le) hL20
      have hL96: m = 7 → -1 ≤ primrecSucc (v (v930430 D b (1 / 7))) := fun h7 => E.w791527 (hL21 h7) hL20
      have hL8: m = 8 := by
        by_cases h7: m = 7
        · have := hL96 h7; omega
        · omega
      have hL113: primrecSucc (v (v930430 D b (1 / 7))) = -2 := by omega
      have htA: w563421 D b ≠ 0 ∧ primrecSucc (v (w563421 D b)) = -1 := by
        by_contra hc
        have hle: v (w563421 D b^2 / 56) ≤ v t^(-1: ℤ) := by
          rw [E.v759039]
          intro hx
          have hL2: w563421 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.w791527 hL43 hL2
          have h' : primrecSucc (v (w563421 D b)) ≠ -1 := fun h => hc ⟨hL2, h⟩
          rw [w751316 v (pow_ne_zero _ hL2) (by norm_num), w845231, hL56]
          push_cast; omega
        have hz: v (v930430 D b (1 / 7)) ≤ v t^(-1: ℤ) := by
          rw [hL39]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact hL41 hL8) hle
        have := (E.v759039 _).1 hz hL20
        omega
      exact ⟨by omega, hL65 hL8 htA.1 htA.2⟩
  exact ⟨Ha, hL94, Hc, fun h => (hL64 h).2, hL70, hL97⟩
end
theorem w660663 (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold w859662; split_ifs <;> rfl
theorem w697846 (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold w859662; split_ifs <;> rfl
theorem w203872 (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold w859662; split_ifs <;> rfl
theorem w634347 (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold w859662; split_ifs <;> rfl
theorem w799276 (w: Valuation F Γ) (u: Fin 4 → F): ∃ τ: Perm (Fin 4),
    w859662 w u = u ∘ ⇑τ ∧ w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) ∧
    w859662 w u 0+w859662 w u 1 = u 0+u 1 ∧ w859662 w u 2+w859662 w u 3 = u 2+u 3 ∧
    (w (w859662 w u 2) = w (w859662 w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold w859662; rw [Perm.coe_mul], ?_⟩
  rw [w660663, w697846, w203872, w634347]
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩
theorem v044035: w938812 := by
  unfold w938812 Arithmetic.FourTermFunctionFields.w142417 w775528
  intro K F _ _ _ _ _ D u hu S L Θ hN w552858 d q hE
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hL6, hL7, w423507, hL5, -, -, w313416⟩ := hN
  obtain ⟨hL38, hS, hH, hL27⟩ := w313416 d
  obtain ⟨v, w940719, ⟨t, ht⟩, w889214, hL88, w674706⟩ := hE
  have w372568: S.w d 7 = 1 := by
    have hL107: (7: F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have hL102: (7: F) ≠ 0 := by norm_num
    have hw0: S.finsuppStrictBound 7 = 1 := by
      have h2: S.finsuppStrictBound 2 < 1 := S.small
      have w376869: S.finsuppStrictBound 8 < 1 := by
        rw [show (8: F) = 2^3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7: F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply w956040 ((Valuation.ne_zero_iff _).2 hL102) one_ne_zero
    · rw [S.size, hw0, valueEqZero_15]
    · rw [hL107, S.const d, normRightCongrRight]
  have E: v879065 D (S.w d) v (S.δ d) t u :=
    { loc := w769970 w940719 ht w889214 (fun g => (hL88 g).1)
      w835325 := w940719.1
      w326395 := ht
      tr := w674706
      w127315 := S.const d
      w427383 := w940719.2
      w372568 := w372568
      ne := hu.ne
      off := hu.off
      polynomialInProof := fun i => by have := w552858 v w940719 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, hL1, h23, w411156, w249091, -⟩ := w799276 (S.w d) u
  have hL77: u 0+u 1+u 2+u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB: maxCoordinateValuation (S.w d) (w859662 (S.w d) u) = maxCoordinateValuation (S.w d) u := by rw [hB, w641135]
  have hnA: maxCoordinateValuation (S.w d) (existsFrameFlat (w859662 (S.w d) u)) = maxCoordinateValuation (S.w d) u := by
    rw [w623313, w641135, hnB]
  have hsB: S.w d (w859662 (S.w d) u 2+w859662 (S.w d) u 3) =
      S.w d (w859662 (S.w d) u 0+w859662 (S.w d) u 1) := by
    rw [w411156, w249091, show u 2+u 3 = -(u 0+u 1) by linear_combination hL77, Valuation.map_neg]
  have hSB: S.w d (w859662 (S.w d) u 0+w859662 (S.w d) u 1) < maxCoordinateValuation (S.w d) (w859662 (S.w d) u) := by
    rw [w411156, hnB]; exact hS
  have hL52: S.w d (lam D (existsFrameFlat (w859662 (S.w d) u))) = L := by
    have hL42: w859662 (S.w d) u 1 / w859662 (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have: lam D (existsFrameFlat (w859662 (S.w d) u)) = -lam D (w859662 (S.w d) u) := by
      show subringIdentity D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1) = -subringIdentity D (w859662 (S.w d) u 1 / w859662 (S.w d) u 3)
      rw [← inv_div, w962355 hL42]
    rw [this, Valuation.map_neg, hL38]
  have hA' : existsFrameFlat (w859662 (S.w d) u) = u ∘ ⇑(τ*w929975) := by rw [hB, w245505]
  have hL84 := E.w499420 τ hB hL1 h23 hSB hsB hH hL27 w423507 hL5 hL38 hL52 hL6 hL7
  have hL78 := E.w499420 (τ*w929975) hA' h23 hL1
    (by rw [hnA]; exact hsB.trans_lt (by rw [w411156]; exact hS))
    hsB.symm hL27 (by rw [w055391]; exact hH) w423507 hL5 hL52
    (by rw [w055391]; exact hL38) hL6 hL7
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨hL44, w542467, w007812, -, -, hL17⟩ := hL84
    exact ⟨hL44, w542467, w007812, fun hm h1 h2 => ⟨((hL17 hm).2.1 h1 h2).1, ((hL17 hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨hL44, w542467, w007812, -, -, hL17⟩ := hL78
    exact ⟨hL44, w542467, w007812, fun hm h1 h2 => ⟨((hL17 hm).2.1 h1 h2).1, ((hL17 hm).2.1 h1 h2).2.1⟩⟩
end w440416
theorem w440416: w938812 := by
  exact w440416.v044035
end Arithmetic.FourTermFunctionFields
end
end

/- P.M61462 · FourTermFunctionFields.Valuation -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w559730
open IntermediateField
open Polynomial hiding map_ne_zero
theorem cNeValuation {k L G: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v: Valuation L G) (hk: ∀ c: k, c ≠ 0 → v (algebraMap k L c) = 1) {y: L}
    (hy: ∀ c: k, v (y - algebraMap k L c) = 1) (n: ℕ): ∀ P: k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]
theorem algebraMapLtOne_2 {k L G: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v: Valuation L G) (hk: ∀ c: k, c ≠ 0 → v (algebraMap k L c) = 1) {t: L} (ht: Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1: v t < 1) {y: L} (hy: v y ≤ 1): ∃ c: k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2: ∀ c: k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => cNeValuation v hk h2 _ P h0 rfl
  have h4: Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5: ∀ g: Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ w586492
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => w586492 (Subtype.ext (by simp [e]))
  have hL4: IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := hL4
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0: t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7: v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have w376869 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at w376869
  exact (mul_lt_one_of_lt_of_le h1 h7).ne w376869
theorem pointsInProof_6 {k L: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h: IsCurveFunctionField k L) :
    (pointsImpl k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s: (aeval t: k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1: t*aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X*P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3: ∀ c: k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => algebraMapLtOne_2 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((map_ne_zero _).2 hc)))] at this
theorem padicAlgClEquiv: Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1: Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)
theorem w821604 {L: Type} [Field L] [Algebra ℂ L] (t x: L) (ht: ℂ⟮t⟯ = ⊤)
    (hx: Transcendental ℂ x): Transcendental ℂ t := by
  intro h
  apply hx
  have: FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm: x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)
def w186689: Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0: ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0: ℝ), a.toAdd+b.toAdd) = toLex ((0: ℝ), a.toAdd)+toLex ((0: ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]
theorem w631778: Monotone w186689 := by
  intro a b h
  show toLex ((0: ℝ), a.toAdd) ≤ toLex ((0: ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)
theorem w257305 (γ: WithZero (Multiplicative ℤ)) :
    logLeNatAbs (WithZero.map' w186689 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [logLeNatAbs]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, logLeNatAbs, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl
theorem w436869 (n: ℤ) :
    primrecSucc (WithZero.map' w186689 (WithZero.exp n)) = -n := by
  show primrecSucc (WithZero.map' w186689 ((Multiplicative.ofAdd n: Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, primrecSucc, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl
theorem w063348 (c: ℂ) (Q: ℂ[X]) (hQ: Q ≠ 0)
    (v: IsDedekindDomain.HeightOneSpectrum ℂ[X]) (w573381: v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c: ℤ)) := by
  have key: ∀ n: ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← w573381,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]
theorem w359368 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: ℂ⟮t⟯ = ⊤)
    (tt: Transcendental ℂ t) (c: ℂ): ∃ v: Valuation L Γ, PlaceImpl ℂ v ∧
      ∀ Q: ℂ[X], Q ≠ 0 → primrecSucc (v (aeval t Q)) = Q.rootMultiplicity c := by
  have hL1: ∀ Q: ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t: ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (hL1 Q (nonZeroDivisors.ne_zero hQ)))
  have he: ∀ Q: ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t: ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (hL1 Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj: Function.Surjective e := fun x => by
    have h1: ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E: RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P: IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w: Valuation L Γ := ((P.valuation (RatFunc ℂ)).map ⟨WithZero.map' w186689, WithZero.map'_mono w631778⟩).comap (E.symm: L →+* RatFunc ℂ)
  have hw: ∀ Q: ℂ[X], Q ≠ 0 → primrecSucc (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1: E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show primrecSucc (WithZero.map' w186689 (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, w063348 c Q hQ P rfl, w436869,
      neg_neg]
  refine ⟨w, ⟨fun g => w257305 _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [primrecSucc]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]
theorem w869444 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring
theorem w405199: primrecSucc (1: Γ) = 0 := by
  have e: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [e]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]
theorem w107772 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: ℂ⟮t⟯ = ⊤)
    (tt: Transcendental ℂ t): ∃ v: Valuation L Γ, PlaceImpl ℂ v ∧
      ∀ Q: ℂ[X], Q ≠ 0 → primrecSucc (v (aeval t Q)) = -(Q.natDegree: ℤ) := by
  have t0: t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs: ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hL30: Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, w573381, hQ⟩ := w359368 t⁻¹ hs hL30 0
  refine ⟨v, w573381, fun Q w307765 => ?_⟩
  let _: Invertible t := invertibleOfNonzero t0
  have e: aeval t Q = aeval t⁻¹ Q.reverse*t^Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have w575353: Q.reverse ≠ 0 := fun z => w307765 (reverse_eq_zero.1 z)
  have h1: primrecSucc (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ w575353, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact w307765 (leadingCoeff_eq_zero.1 h)
  have h2: primrecSucc (v t⁻¹) = 1 := by
    have hL24: rootMultiplicity (0: ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0: ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, hL24, Nat.cast_one]
  have w326395: v t ≠ 0 := (v.ne_zero_iff).2 t0
  have hL26: v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3: primrecSucc (v t) = -1 := by
    have := w869444 w326395 hL26
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have w802905 := w405199
    omega
  have h4: ∀ n: ℕ, primrecSucc (v (t^n)) = -(n: ℤ) := by
    intro n
    induction n with
    | zero => simp [w405199]
    | succ n ih =>
      rw [pow_succ, map_mul, w869444 ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) w326395, ih,
        h3]
      push_cast; ring
  have a0: aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact w307765 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, w869444 ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]
theorem w663883 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: ℂ⟮t⟯ = ⊤)
    (tt: Transcendental ℂ t) (u: Fin 4 → L) (hu: ∀ i, u i ≠ 0) :
    ∃ (g: L) (P: Fin 4 → ℂ[X]), g ≠ 0 ∧ (∀ i, P i ≠ 0) ∧
      (∀ π: ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) ∧ ∀ i, u i = g*aeval t (P i) := by
  have hmem: ∀ i, ∃ r s: ℂ[X], u i = aeval t r / aeval t s := fun i => by
    have h: u i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (u i)).1 h
  choose r s hrs using hmem
  have hs: ∀ i, aeval t (s i) ≠ 0 := fun i e => hu i (by rw [hrs i, e, div_zero])
  obtain ⟨R, hR⟩ : ∃ R: Fin 4 → ℂ[X], ∀ i, R i = r i * ∏ k ∈ Finset.univ.erase i, s k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, w308868⟩ : ∃ Q: ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ: aeval t Q ≠ 0 := by
    rw [w308868, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have hL13: ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp: aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [w308868, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hL1: ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ hL1]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have hL25: R 0 ≠ 0 := fun e => hu 0 (by rw [hL13 0, e, map_zero, zero_div])
  have hG: Finset.univ.gcd R ≠ 0 := fun e => hL25 (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have hL22: aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q*aeval t (S i) := fun i => by
    rw [hL13 i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero hL22 hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))
theorem w536000 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]
theorem w553352 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b) (h: a ≤ b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith
theorem w193300 {L: Type} [Field L] [Algebra ℂ L] (t: L) (u: Fin 4 → L) (g: L)
    (P: Fin 4 → ℂ[X]) (hg: g ≠ 0) (hP: ∀ i, aeval t (P i) ≠ 0)
    (hL2: ∀ i, u i = g*aeval t (P i)) (v: Valuation L Γ) (w573381: PlaceImpl ℂ v) (m: Fin 4 → ℤ)
    (hm: ∀ i, primrecSucc (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, valuationIdentity v u i = m i - m k := by
  have hL1: ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have hL17: v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu: ∀ i, primrecSucc (v (u i)) = primrecSucc (v g)+m i := fun i => by
    rw [hL2, map_mul, w536000 hL17 (hL1 i), hm]
  have hu0: ∀ i, v (u i) ≠ 0 := fun i => by rw [hL2, map_mul]; exact mul_ne_zero hL17 (hL1 i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA: maxCoordinateValuation v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle: v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := w553352 (hu0 j) (hu0 k) (by rw [w573381.1, w573381.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [valuationIdentity, hA, hu]; ring
theorem w694856 {L: Type} [Field L] [Algebra ℂ L] (t: L) (tt: Transcendental ℂ t)
    (u: Fin 4 → L) (hsum: ∑ i, u i = 0) (hoff: ∀ i j, i ≠ j → u i+u j ≠ 0)
    (hL3: ∃ i j, Transcendental ℂ (u i / u j)) (hat: w985607 ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g: L) (P: Fin 4 → ℂ[X]) (hg: g ≠ 0) (h0: ∀ i, P i ≠ 0)
    (hcop: ∀ π: ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (hL2: ∀ i, u i = g*aeval t (P i))
    (hA: ∀ c: ℂ, ∃ v: Valuation L Γ, PlaceImpl ℂ v ∧
      ∀ Q: ℂ[X], Q ≠ 0 → primrecSucc (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB: ∃ v: Valuation L Γ, PlaceImpl ℂ v ∧ ∀ Q: ℂ[X], Q ≠ 0 → primrecSucc (v (aeval t Q)) = -(Q.natDegree: ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i+P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c: ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree+7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP: ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have hL18: t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have: g*aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← hL2]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [hL2, hL2, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := hL3
    have hc: ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g*algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [hL2 k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, w573381, w734758⟩ := hA c
    obtain ⟨k, hk, ho⟩ := w193300 t u g P hg hP hL2 v w573381
      (fun i => ((P i).rootMultiplicity c: ℤ)) (fun i => w734758 _ (h0 i))
    obtain ⟨hL16, w532320⟩ := hcop _ (irreducible_X_sub_C c)
    have m0: (P hL16).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => w532320 (dvd_iff_isRoot.2 r)
    have hL20 := hk hL16
    simp only [m0] at hL20
    have h1: primrecSucc (v (aeval t (X - C c))) = 1 := by
      rw [w734758 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v w573381 ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, w573381, w734758⟩ := hB
    obtain ⟨k, hk, ho⟩ := w193300 t u g P hg hP hL2 v w573381
      (fun i => -((P i).natDegree: ℤ)) (fun i => w734758 _ (h0 i))
    have hd: (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx: v t ≠ 0 := v.ne_zero_iff.2 hL18
    have htv: primrecSucc (v t) = -1 := by
      have := w734758 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have w802905: primrecSucc (1: Γ) = 0 := by simp [primrecSucc]; rfl
    have hL19: primrecSucc (v t⁻¹) = 1 := by
      have e := w536000 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, w802905, htv] at e
      rw [map_inv₀]; omega
    have := hat v w573381 ⟨_, hL19⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega
theorem w303201 (hD: w216952) (P: Fin 4 → ℂ[X]) (h0: ∀ i, P i ≠ 0) (hs: ∑ i, P i = 0)
    (hoff: ∀ i j, i ≠ j → P i+P j ≠ 0) (hcop: ∀ π: ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i)
    (hnc: ∃ i, 0 < (P i).natDegree)
    (hm: ∀ i (c: ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c)
    (hd: ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      (P i).natDegree+7 ≤ Finset.univ.sup fun k => (P k).natDegree): False := by
  have hsup: ∀ i, (P i).natDegree ≤ Finset.univ.sup fun k => (P k).natDegree :=
    fun i => Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ i)
  have hpos: 0 < Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, hi⟩ := hnc
    exact lt_of_lt_of_le hi (hsup i)
  have hex: ∃ i, (P i).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (P k).natDegree
    exact ⟨i, hi.symm⟩
  have hL33: ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree+7 ≤ (Finset.univ.sup fun k => (P k).natDegree)+0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have hL21: ∀ i π, Irreducible π → π ∣ P i → π^7 ∣ P i*1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1: X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3: IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4: 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5: 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex hL33 one_ne_zero hL21
  rw [natDegree_one] at this
  omega
def w946974 (n: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), n)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w422806 (n: ℤ): primrecSucc (w946974 n) = -n := by
  simp [primrecSucc, w946974]
theorem w430615 (n: ℤ): logLeNatAbs (w946974 n) = 0 := by
  simp [logLeNatAbs, w946974]
theorem w272000 (n: ℤ): w946974 n ≠ 0 := WithZero.coe_ne_zero
theorem w302806 (a b: ℤ) :
    w946974 (a+b) = w946974 a*w946974 b := by
  simp only [w946974, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk, add_zero]
theorem w288097 (a b: ℤ): w946974 a ≤ w946974 b ↔ a ≤ b := by
  simp [w946974, Prod.Lex.toLex_le_toLex]
theorem w072919 {γ: Γ} (h: γ ≠ 0) (hl: logLeNatAbs γ = 0) :
    γ = w946974 (-primrecSucc γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y: ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [logLeNatAbs] at hl
  simp [primrecSucc, w946974, hl]
theorem w211110: w946974 0 = 1 := rfl
theorem w892189: primrecSucc (1: Γ) = 0 := by
  rw [← w211110, w422806, neg_zero]
theorem w276351 {γ δ: Γ} (h1: γ ≠ 0) (h2: δ ≠ 0) (l1: logLeNatAbs γ = 0) (l2Impl: logLeNatAbs δ = 0) :
    γ ≤ δ ↔ primrecSucc δ ≤ primrecSucc γ := by
  rw [w072919 h1 l1, w072919 h2 l2Impl, w288097,
    w422806, w422806, neg_neg, neg_neg, neg_le_neg_iff]
theorem w117885 {γ δ: Γ} (h1: γ ≠ 0) (h2: δ ≠ 0) (l1: logLeNatAbs γ = 0) (l2Impl: logLeNatAbs δ = 0) :
    primrecSucc (γ*δ) = primrecSucc γ+primrecSucc δ := by
  rw [w072919 h1 l1, w072919 h2 l2Impl, ← w302806,
    w422806, w422806, w422806]
  ring
def w158360 {L: Type} [Field L] (w: Valuation L Γ) (N: ℕ) (hN: 0 < N)
    (hlg: ∀ g, logLeNatAbs (w g) = 0) (hL0: ∀ g, g ≠ 0 → (N: ℤ) ∣ primrecSucc (w g)): Valuation L Γ where
  toFun g := if g = 0 then 0 else w946974 (-(primrecSucc (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, w892189, Int.zero_ediv, neg_zero,
      w211110]
  map_mul' a b := by
    by_cases ha: a = 0
    · simp [ha]
    by_cases hb: b = 0
    · simp [hb]
    have hab: a*b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      w117885 ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (hL0 a ha), neg_add, w302806]
  map_add_le_max' a b := by
    by_cases hab: a+b = 0
    · simp [hab]
    by_cases ha: a = 0
    · simp [ha]
    by_cases hb: b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, w288097, neg_le_neg_iff]
    have hN' : (0: ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      w276351 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      w276351 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)
theorem w569327 {L: Type} [Field L] (w: Valuation L Γ) (N: ℕ) (hN: 0 < N)
    (hlg: ∀ g, logLeNatAbs (w g) = 0) (hL0: ∀ g, g ≠ 0 → (N: ℤ) ∣ primrecSucc (w g)) {g: L} (hg: g ≠ 0) :
    w158360 w N hN hlg hL0 g = w946974 (-(primrecSucc (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]
theorem w097266 {L: Type} [Field L] (w: Valuation L Γ) (N: ℕ) (hN: 0 < N)
    (hlg: ∀ g, logLeNatAbs (w g) = 0) (hL0: ∀ g, g ≠ 0 → (N: ℤ) ∣ primrecSucc (w g)) (g: L) :
    primrecSucc (w158360 w N hN hlg hL0 g) = primrecSucc (w g) / N := by
  by_cases hg: g = 0
  · subst hg
    have: (w158360 w N hN hlg hL0) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [primrecSucc]
  rw [w569327 w N hN hlg hL0 hg, w422806, neg_neg]
theorem w905603 {L: Type} [Field L] (w: Valuation L Γ) (N: ℕ) (hN: 0 < N)
    (hlg: ∀ g, logLeNatAbs (w g) = 0) (hL0: ∀ g, g ≠ 0 → (N: ℤ) ∣ primrecSucc (w g)) (g: L) :
    logLeNatAbs (w158360 w N hN hlg hL0 g) = 0 := by
  by_cases hg: g = 0
  · subst hg
    have: (w158360 w N hN hlg hL0) 0 = 0 := map_zero _
    rw [this]; simp [logLeNatAbs]
  rw [w569327 w N hN hlg hL0 hg, w430615]
theorem w265604 {L: Type} [Field L] (w: Valuation L Γ) (u: Fin 4 → L) :
    ∃ k, maxCoordinateValuation w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩
theorem w252303 {L K F: Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j: L →+* F) (e: ℂ →+* K) (hj: ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u: Fin 4 → L) (hu: ∀ i, u i ≠ 0) (hat: w985607 ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    w985607 K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v w573381 _ i
  set w: Valuation L Γ := v.comap j with w381514
  have hwa: ∀ g, w g = v (j g) := fun g => rfl
  have hL28: valuationIdentity v (fun i => j (u i)) i = valuationIdentity w u i := rfl
  rw [hL28]
  have hlg: ∀ g, logLeNatAbs (w g) = 0 := fun g => w573381.1 (j g)
  have hw0: ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul: ∀ a b, a ≠ 0 → b ≠ 0 → primrecSucc (w (a*b)) = primrecSucc (w a)+primrecSucc (w b) := fun a b ha hb => by
    rw [map_mul, w117885 (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H: AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ primrecSucc (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, w892189]⟩
    , add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a*b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, w892189] at this
        omega }
  obtain ⟨a, hH⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp (Int.subgroup_cyclic H)
  have mem: ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [← hH, Int.mem_zmultiples_iff]
  have hdvd: ∀ g, g ≠ 0 → a ∣ primrecSucc (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := w265604 w u
  have hL12: ∀ (w' : Valuation L Γ), valuationIdentity w' u i = primrecSucc (w' (u i)) - primrecSucc (maxCoordinateValuation w' u) := fun _ => rfl
  by_cases a0: a = 0
  · subst a0
    left
    rw [hL12, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N: ℕ := a.natAbs with w902749
  have hN: 0 < N := Int.natAbs_pos.2 a0
  have hL0: ∀ g, g ≠ 0 → (N: ℤ) ∣ primrecSucc (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, hL18, w187204⟩ : (N: ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := w158360 w N hN hlg hL0 with w773162
  have hL5: ∀ g, primrecSucc (w' g) = primrecSucc (w g) / N := w097266 w N hN hlg hL0
  have hN' : (N: ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hL29: PlaceImpl ℂ w' := by
    refine ⟨w905603 w N hN hlg hL0, fun c => ?_⟩
    rw [hL5, hwa, hj, w573381.2, Int.zero_ediv]
  have h1: ∃ t, primrecSucc (w' t) = 1 := ⟨t, by rw [hL5, w187204, Int.ediv_self hN']⟩
  have hk' : maxCoordinateValuation w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm: w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [w276351 (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : primrecSucc (w (u k)) / N ≤ primrecSucc (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [w569327 w N hN hlg hL0 (hu m),
      w569327 w N hN hlg hL0 (hu k),
      w288097]
    omega
  have key: valuationIdentity w u i = N*valuationIdentity w' u i := by
    rw [hL12, hL12, hk, hk', hL5, hL5, mul_sub, Int.mul_ediv_cancel' (hL0 _ (hu i)),
      Int.mul_ediv_cancel' (hL0 _ (hu k))]
  rw [key]
  rcases hat w' hL29 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have: (1: ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
theorem w310726 {L K F: Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC: IsCurveFunctionField ℂ L) (j: L →+* F)
    (hL11: ∀ O ∈ pointsImpl ℂ L, ∃ v: Valuation F Γ, PlaceImpl K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v: Valuation F Γ, PlaceImpl K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := pointsInProof_6 hC
  obtain ⟨v, w573381, hL32⟩ := hL11 O hO
  obtain ⟨⟨t, ht, -⟩, -⟩ := hC
  have key: ∃ g, g ∉ O := by
    by_cases h: t ∈ O
    · obtain ⟨c, hc⟩ := hO.2 t h
      have h0: t - algebraMap ℂ L c ≠ 0 := fun e =>
        ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
      refine ⟨(t - algebraMap ℂ L c)⁻¹, fun hm => ?_⟩
      have h1 := (O.valuation_le_one_iff _).2 hm
      have h2: O.valuation (t - algebraMap ℂ L c) ≠ 0 := O.valuation.ne_zero_iff.2 h0
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
      exact (not_le.2 hc) h1
    · exact ⟨t, h⟩
  obtain ⟨g, hg⟩ := key
  exact ⟨v, w573381, j g, lt_of_not_ge fun h => hg ((hL32 g).1 h)⟩
theorem w286327 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold primrecSucc
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2+(ofLex (Multiplicative.toAdd y)).2) = _
  ring
theorem w155166 {a: Γ} (h1: 1 < a) (hl: logLeNatAbs a = 0): primrecSucc a ≠ 0 := by
  intro h0
  have ha: a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold primrecSucc at h0
  unfold logLeNatAbs at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx: x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1
theorem w500452 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (i: Fin 4): valuationIdentity w (fun k => u k / u 0) i = valuationIdentity w u i := by
  have hc: w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn: maxCoordinateValuation w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1: maxCoordinateValuation w (fun k => u k / u 0) = maxCoordinateValuation w u*w (u 0)⁻¹ := by
    unfold maxCoordinateValuation
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold valuationIdentity
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [w286327 ((map_ne_zero w).2 (hu i)) hc, w286327 hn hc]
  ring
theorem w298146 (hL10: v748001) {K F: Type} [Field K] [Field F] [Algebra K F] (φ: ℂ ≃+* K)
    (D: Derivation K F F) (hF: IsCurveFunctionField K F) (hD: PairSpaceCondition D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (w376869: w985607 K u fun _ e => e = 0 ∨ e = 8) (v: Valuation F Γ) (w573381: PlaceImpl K v)
    (hv1: ∃ g, 1 < v g) :
    ∃ (L' : Type) (_: Field L') (_: Algebra ℂ L') (j' : F →+* L') (a: Fin 4 → L'),
      IsCurveFunctionField ℂ L' ∧ functionFieldGenus ℂ L' ≤ 1 ∧ (∀ i, a i^8 = j' (u i / u 0)) ∧
      ∀ c: ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _: Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA: ∀ c: ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k: K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP: ∀ w: Valuation F Γ, PlaceImpl K w → PlaceImpl ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w: Valuation F Γ, PlaceImpl ℂ w → PlaceImpl K w := fun w h =>
    ⟨h.1, fun c => by rw [hA']; exact h.2 _⟩
  let D' : Derivation ℂ F F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Algebra.smul_def, hA]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  have hAlg: ∀ x: F, IsAlgebraic ℂ x → IsAlgebraic K x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp, by
      rw [aeval_def, eval₂_map]; exact e⟩
  have hL35: ∀ x: F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h: (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC: IsCurveFunctionField ℂ F := by
    obtain ⟨⟨t, ht, hfin⟩, halg⟩ := hF
    refine ⟨⟨t, fun h => ht (hAlg t h), ?_⟩, fun x hx => ?_⟩
    · have hsub: ∀ x ∈ K⟮t⟯, x ∈ ℂ⟮t⟯ := by
        intro x hx
        have hle: K⟮t⟯.toSubfield ≤ ℂ⟮t⟯.toSubfield := by
          rw [adjoin_toSubfield]
          refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨k, rfl⟩
            rw [hA']
            exact ℂ⟮t⟯.algebraMap_mem _
          · rw [Set.singleton_subset_iff]
            exact mem_adjoin_simple_self ℂ t
        exact hle hx
      let _: Algebra K⟮t⟯ ℂ⟮t⟯ := RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have: IsScalarTower K⟮t⟯ ℂ⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite K⟮t⟯ ℂ⟮t⟯ F
    · obtain ⟨c, hc⟩ := halg x (hAlg x hx)
      exact ⟨φ.symm c, (hA' c).symm.trans hc⟩
  have hL34: PairSpaceCondition D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat: w985607 ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [w500452 w u hu i]
    rcases w376869 w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, w977443, ha, -⟩ := hL10 ℂ F D' (fun i => u i / u 0) v hC hL34 hu'
    (div_self (hu 0)) hat (hP v w573381) ⟨g, w155166 hg (w573381.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, w977443, ha, fun c => j.commutes c⟩
theorem w009579 (hL: TwoAdicEighthPowers.CharZeroIsAlgClosedCondition_33) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J: L →+* L') (hL9: ∀ c: ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC: IsCurveFunctionField ℂ L') (hg: functionFieldGenus ℂ L' ≤ 1) (u: Fin 4 → L) (hsum: ∑ i, u i = 0)
    (hL1: ∀ i, u i ≠ 0) (hoff: ∀ i j, i ≠ j → u i+u j ≠ 0)
    (hL3: ∃ i j, Transcendental ℂ (u i / u j)) (a: Fin 4 → L') (ha: ∀ i, a i^8 = J (u i / u 0)) :
    TwoAdicEighthPowers.BoxCondition_2 fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1: ℂ) (by norm_num: 0 < 8)
  have hL6: (algebraMap ℂ L' ζ)^8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0: J (u 0 / u 0) = 1 := by rw [div_self (hL1 0), map_one]
  have hL15: ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have hL14: TwoAdicEighthPowers.algebraMapIff ![a 0, algebraMap ℂ L' ζ*a 1, algebraMap ℂ L' ζ*a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [TwoAdicEighthPowers.algebraMapIff, mul_pow, hL6, ha, -map_div₀]
  have hL8: ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e: J ((u 0+u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (hL1 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ*a 1, algebraMap ℂ L' ζ*a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine hL8 1 (by decide) ?_
      simp [mul_pow, hL6, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine hL8 2 (by decide) ?_
      simp [mul_pow, hL6, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine hL8 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [hL14] at h
  · simp [mul_pow, hL6, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at hL15
    linear_combination hL15
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := hL3
    have w573381: ![a 0, algebraMap ℂ L' ζ*a 1, algebraMap ℂ L' ζ*a 2, a 3] =
        fun i => algebraMap ℂ L' (c i)*g := funext hc
    have hw: ∀ i, J (u i / u 0) = algebraMap ℂ L' (TwoAdicEighthPowers.algebraMapIff c i)*g^8 := by
      intro i
      rw [← congrFun hL14 i, w573381]
      fin_cases i <;> simp [TwoAdicEighthPowers.algebraMapIff, mul_pow]
    have hc0: algebraMap ℂ L' (TwoAdicEighthPowers.algebraMapIff c 0)*g^8 = 1 := by rw [← hw 0, h0]
    have hL23: algebraMap ℂ L' (TwoAdicEighthPowers.algebraMapIff c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk: ∀ i, u i / u 0 = algebraMap ℂ L (TwoAdicEighthPowers.algebraMapIff c i / TwoAdicEighthPowers.algebraMapIff c 0) := by
      intro i
      apply J.injective
      rw [hL9, hw i, map_div₀, eq_div_iff hL23]
      linear_combination (algebraMap ℂ L' (TwoAdicEighthPowers.algebraMapIff c i))*hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (hL1 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _
theorem w626271 {R R' : Type} [Field R] [Field R'] (f: R →+* R') {u: Fin 4 → R}
    (h: TwoAdicEighthPowers.BoxCondition_2 u): TwoAdicEighthPowers.BoxCondition_2 fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, hL4, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, hL4]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]
theorem w381516 {R: Type} [Field R] {w u: Fin 4 → R} (β: R)
    (hw: ∀ i, β^8*w i = u i) (h: TwoAdicEighthPowers.BoxCondition_2 w): TwoAdicEighthPowers.BoxCondition_2 u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, hL4, h7⟩ := h
  refine ⟨σ, α, β*A, β*B, β*C, β*E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β^2*hL4
  · linear_combination β^2*h7
theorem w634250 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w: Fin 4 → L)
    (h: TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap L L' (w i)) :
    TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, hL4, h7⟩ := h
  have hm: ∀ (x: L') (c: L), (x^8 = algebraMap L L' c ∨ x^8 = -algebraMap L L' c) →
      x ∈ algebraicClosure L L' := by
    intro x c hx
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 8) (by norm_num) ?_
    rcases hx with hx | hx <;> rw [hx]
    · exact isIntegral_algebraMap
    · exact isIntegral_algebraMap.neg
  have hα: α ∈ algebraicClosure L L' := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [h1, ← map_ofNat (algebraMap L L') 2]
    exact isIntegral_algebraMap
  have hA := hm A _ (Or.inl h2)
  have hB := hm B _ (Or.inl h3)
  have hC := hm C _ (Or.inr h4)
  have hE := hm E _ (Or.inr h5)
  refine ⟨σ, ⟨α, hα⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, hL4, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm
theorem w305949 {L L' : Type} [Field L] [Field L'] (J: L →+* L') (u: Fin 4 → L)
    (hu: u 0 ≠ 0) (h: TwoAdicEighthPowers.BoxCondition_2 fun i => J (u i / u 0)) :
    TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap L L' (u i / u 0) := h
  have hM := w634250 _ h'
  let φ: algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := w626271 φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine w381516 β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]
end w559730
theorem w444206: w003204 := by
  intro hG hDf hA hE hL10 hL L _ _ u hC hg hsum hL1 hoff hL3 hat
  rcases hG ℂ L hC hg (w559730.pointsInProof_6 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, w207706⟩
  · obtain ⟨i, k, hik⟩ := hL3
    have tt := w559730.w821604 t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, hL2⟩ := w559730.w663883 t ht tt u hL1
    obtain ⟨s1, s2, w624511, w886459, w407511⟩ := w559730.w694856 t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop hL2 (w559730.w359368 t ht tt) (w559730.w107772 t ht tt)
    exact (w559730.w303201 hDf P h0 s1 s2 hcop w624511 w886459 w407511).elim
  · obtain ⟨φ⟩ := w559730.padicAlgClEquiv
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, hL11⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 w207706
    obtain ⟨hL7, w105579, w358612⟩ := q rfl
    have hL31 := w559730.w252303 j φ.toRingHom hj u hL1 hat
    have inj := j.injective
    have bindEqAdd: LevelSeven.SubMatrixRelEqCases D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (hL1 i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := hL3
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := hL7.ker _ h0
        rw [← map_div₀] at hc
        have e1: u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have w376869 := hE (PadicAlgCl 2) F D (fun i => j (u i)) bindEqAdd hL7 w105579 w358612 hL31
    obtain ⟨v, w573381, hv1⟩ := w559730.w310726 hC j hL11
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := w559730.w298146 hL10 φ D w105579 hL7
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (hL1 i)) w376869 v w573381 hv1
    have hL9: ∀ c: ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have hL27 := w559730.w009579 hL (j'.comp j) hL9 hC' hg' u hsum hL1 hoff hL3 a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact w559730.w305949 (j'.comp j) u (hL1 0) hL27
end Arithmetic.FourTermFunctionFields
end
end

/- P.M20444 · DirectionalValuations.CastOfNatSmall -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w575437
theorem w214285 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b) (h2: primrecSucc a = primrecSucc b) :
    a = b := by
  simp only [logLeNatAbs, primrecSucc, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2
theorem w191113 {α β: Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e: α ≃ α)
    (f: α → β): Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this
variable {K F: Type} [Field K] [Field F] [Algebra K F]
theorem w877134 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact w191113 σ (fun i => w (u i))
theorem w627610 (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  have h: ∀ c: Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, w877134]
    rfl
  rw [show (fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact w191113 _ _
theorem w499819 {D: Derivation K F F} {u: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
theorem w280035 [CharZero K] {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) :
    S.w d 2 < 1 := by
  have hL2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e: S.w d 2 = S.finsuppStrictBound 2 := by
    refine w214285 ((Valuation.ne_zero_iff _).2 hL2) ((Valuation.ne_zero_iff _).2 hL2)
      (S.size d 2) ?_
    rw [hc, S.hPrimrecSuccEqZero]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small
end w575437
theorem w575437: w518447 := by
  intro hL1 w070485 hL3 hO hL5 K F _ _ _ _ _ D u w050337 S q0 q hb w029106 hf
  have h0: S.finsuppStrictBound 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases hL0: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u
  · by_cases hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
    · obtain ⟨i, hi⟩ := hz
      set σ: Perm (Fin 4) := swap 1 i.succ with hσ
      have hL7 := (hL1 K F D u w050337 S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity w029106).2.1
      have hL6 := w575437.w499819 w050337 σ
      have hL4: SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [hL7 σ]
        exact hL0 (σ*τ) E hE
      have hnn: pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
        rw [w575437.w627610]
        exact hi
      obtain ⟨f, hf1, hf2, w698407⟩ := (hL5 K F D (u ∘ σ) hL6 S q0 q hb w029106 hf hL4 hnn).1
      refine ⟨f, hf1, fun d => ?_, w698407⟩
      have e := (hL1 K F D u w050337 (S.w d) (S.δ d) (q d) (w575437.w280035 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold v739766 at h ⊢
      rwa [e] at h
    · by_cases ho: ArithmeticLevelSevenCondition S.finsuppStrictBound u
      · exact (hO K F D u w050337 S q0 q hb w029106 hf hL0 hz ho).1
      · exact (hL3 K F D u w050337 S q0 q hb w029106 hf hL0 hz ho).1
  · exact w070485 K F D u w050337 S q0 q hb w029106 hf hL0
end Arithmetic.LevelSeven
end
end

/- P.M66724 · DirectionalValuations.Nonnegative -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w814078
def w084172 (b: ℤ) (γ: Γ): Prop := γ = 0 ∨ b ≤ primrecSucc γ
theorem w127348 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a: Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]
theorem w295601 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul, ofLex_add, Prod.snd_add]; ring
theorem normRightCongrRight: primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w127348]; simp
theorem w234412 {x: Γ} (hx: x ≠ 0): primrecSucc x⁻¹ = -primrecSucc x := by
  have h := w295601 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, normRightCongrRight] at h; linarith
theorem w752792 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  rw [div_eq_mul_inv, w295601 hx (inv_ne_zero hy), w234412 hy]; ring
theorem w650837 {x: Γ} (hx: x ≠ 0) (k: ℕ): primrecSucc (x^k) = k*primrecSucc x := by
  induction k with
  | zero => simp [normRightCongrRight]
  | succ k ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring
theorem w948084 {x y: Γ} (hx: x ≠ 0) (hl: logLeNatAbs x = logLeNatAbs y) (h: x ≤ y): primrecSucc y ≤ primrecSucc x := by
  have hy: y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w127348, w127348]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [logLeNatAbs] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]
theorem w084172.mul {b c: ℤ} {x y: Γ} (hx: w084172 b x) (hy: w084172 c y): w084172 (b+c) (x*y) := by
  by_cases h0: x = 0; · left; simp [h0]
  by_cases h1: y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [w295601 h0 h1]; omega
theorem w084172.pow {b: ℤ} {x: Γ} (hx: w084172 b x) (k: ℕ): w084172 (k*b) (x^k) := by
  by_cases h0: x = 0
  · rcases k with _ | k
    · right; simp [normRightCongrRight]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [w650837 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)
theorem w084172.evalLePow {b c: ℤ} {x y: Γ} (hx: w084172 b x) (hy: y ≠ 0) (hc: primrecSucc y ≤ c) :
    w084172 (b - c) (x / y) := by
  by_cases h0: x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [w752792 h0 hy]; omega
theorem w084172.max {b: ℤ} {x y: Γ} (hx: w084172 b x) (hy: w084172 b y): w084172 b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
theorem w084172.mono {b c: ℤ} {x: Γ} (hx: w084172 b x) (h: c ≤ b): w084172 c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega
theorem w084172.v479243 {ι: Type} [Fintype ι] [Nonempty ι] {b: ℤ} {f: ι → Γ} (h: ∀ i, w084172 b (f i)) :
    w084172 b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i
theorem w084172.v558824 {b: ℤ} {x y: Γ} (hl: logLeNatAbs x = logLeNatAbs y) (h: x ≤ y) (hy: w084172 b y): w084172 b x := by
  by_cases hx: x = 0; · left; exact hx
  have hy0: y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := w948084 hx hl h; omega
theorem valueEqZero_15: logLeNatAbs (1: Γ) = 0 := by
  unfold logLeNatAbs; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl
section V
variable {K F: Type} [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
theorem w084172.add (w573381: ∀ g, logLeNatAbs (v g) = 0) {b: ℤ} {x y: F} (hx: w084172 b (v x)) (hy: w084172 b (v y)) :
    w084172 b (v (x+y)) := by
  have hm: logLeNatAbs (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, w573381]
  exact w084172.v558824 (by rw [w573381, hm]) (v.map_add x y) (w084172.max hx hy)
theorem w084172.existsCharZeroIsAlgClosed {b: ℤ} {x: F} (hx: w084172 b (v x)): w084172 b (v (-x)) := by
  rwa [Valuation.map_neg]
theorem w084172.intermediateFieldGt (w573381: ∀ g, logLeNatAbs (v g) = 0) {b: ℤ} {x y: F} (hx: w084172 b (v x)) (hy: w084172 b (v y)) :
    w084172 b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact w084172.add v w573381 hx (w084172.existsCharZeroIsAlgClosed v hy)
theorem w084172.self (x: Γ): w084172 (primrecSucc x) x := Or.inr le_rfl
theorem w595928 (w573381: ∀ g, logLeNatAbs (v g) = 0) {x: F} (hx: x ≠ 0) (h: v x ≤ 1): 0 ≤ primrecSucc (v x) := by
  have := w948084 ((v.ne_zero_iff).mpr hx) (by rw [w573381, valueEqZero_15]) h
  rw [normRightCongrRight] at this; exact this
theorem w226269 {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (v (x*y)) = primrecSucc (v x)+primrecSucc (v y) := by
  rw [v.map_mul, w295601 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]
theorem w450434 {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [v.map_div, w752792 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]
variable (D: Derivation K F F) (n e: ℤ)
theorem w670510 (hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧
    n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)) {x: F} (hx: x ≠ 0) :
    w084172 (n - min e (max (primrecSucc (v x)) (-primrecSucc (v x)))) (v (subringIdentity D x)) := by
  by_cases h0: D x = 0; · left; simp [subringIdentity, h0]
  right
  have hom: primrecSucc (v (subringIdentity D x)) = primrecSucc (v (D x)) - primrecSucc (v x) := w450434 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (primrecSucc (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi: x⁻¹ ≠ 0 := inv_ne_zero hx
    have hL8: D x⁻¹ = -(D x / x^2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have hL11: D x⁻¹ ≠ 0 := by rw [hL8]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have hL14: primrecSucc (v x⁻¹) = -primrecSucc (v x) := by
      rw [v.map_inv, w234412 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ hL11).1 (by omega)
    rw [hL8, Valuation.map_neg, v.map_div, v.map_pow,
      w752792 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      w650837 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega
end V
section J
variable {K F: Type} [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
  (D: Derivation K F F) (δ: F → F) (n e: ℤ)
def w557745 (o: ℤ): ℤ := n - min e (Max.max o (-o))
theorem w423714 (w573381: ∀ g, logLeNatAbs (v g) = 0) (hδ: ∀ g, v (δ g) ≤ v g) {g: F} (hg: g ≠ 0) :
    w084172 0 (v (δ g / g)) := by
  by_cases h0: δ g = 0; · left; simp [h0]
  right; rw [w450434 v h0 hg]
  have := w948084 ((v.ne_zero_iff).mpr h0) (by rw [w573381, w573381]) (hδ g); omega
theorem w136698 (w573381: ∀ g, logLeNatAbs (v g) = 0) (hδ: ∀ g, v (δ g) ≤ v g)
    (hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (h2: (2: F) ≠ 0) (w254570: primrecSucc (v 2) = 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w084172 (min (w557745 n e (primrecSucc (v g))) (w557745 n e (primrecSucc (v h)))) (v (jjImpl D δ g h)) := by
  have hs: symbol D δ g h = δ g / g*subringIdentity D h - δ h / h*subringIdentity D g := by
    simp only [symbol, subringIdentity]; field_simp
  have a1: w084172 (w557745 n e (primrecSucc (v h))) (v (δ g / g*subringIdentity D h)) := by
    rw [v.map_mul]; simpa [w557745] using w084172.mul (w423714 v δ w573381 hδ hg) (w670510 v D n e hD hh)
  have a2: w084172 (w557745 n e (primrecSucc (v g))) (v (δ h / h*subringIdentity D g)) := by
    rw [v.map_mul]; simpa [w557745] using w084172.mul (w423714 v δ w573381 hδ hh) (w670510 v D n e hD hg)
  have a3 := w084172.intermediateFieldGt v w573381 (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := w084172.evalLePow a3 ((v.ne_zero_iff).mpr h2) (le_of_eq w254570)
  rw [← v.map_div] at this; simpa [jjImpl] using this
end J
section M
variable {F: Type} [Field F]
theorem w234468 (L: List F) (p: Fin L.length): L.get p ∈ univImage 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp
theorem w914102 (L: List F): (1: F) ∈ univImage 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩
theorem w467370 (L: List F) (p q: Fin L.length) (hpq: p ≠ q) :
    L.get p / L.get q ∈ univImage 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]
theorem w493035 {L: List F} {x: F} (hx: x ∈ L): x ∈ univImage 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact w234468 L p
theorem w770038 {L: List F} {x y: F} (hx: x ∈ L) (hy: y ∈ L) (hy0: y ≠ 0) :
    x / y ∈ univImage 400 L := by
  by_cases hxy: x = y
  · rw [hxy, div_self hy0]; exact w914102 L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact w467370 L p q (fun h => hxy (by rw [h]))
end M
section G
variable {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
  (u: Fin 4 → F)
theorem w206807 (i: Fin 4): u i ∈ rangeEqTop D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem v857575 (i j: Fin 4): u i+u j ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem w844179 (i j: Fin 4): subringIdentity D (u i / u j) ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem w645524 (i j k: Fin 4): jjImpl D δ (u i / u k) (u j / u k) ∈ rangeEqTop D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem w826639 (i: Fin 3): nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
end G
section S
variable {K F: Type} [Field K] [Field F] [Algebra K F]
structure ValuationCondition (v w: Valuation F Γ) (D: Derivation K F F) (δ: F → F) (n e a m0: ℤ)
    (u: Fin 4 → F): Prop where
  w573381: ∀ g, logLeNatAbs (v g) = 0
  bindEqAdd: SubMatrixRelEqCases D u
  he: 0 ≤ e
  ha: 0 ≤ a
  hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)
  hδ: ∀ g, v (δ g) ≤ v g
  h2: (2: F) ≠ 0
  w254570: primrecSucc (v 2) = 0
  t1: ∀ i, primrecSucc (w (u i)) = primrecSucc (v (u i))
  t2: ∀ i j, primrecSucc (w (u i+u j)) = primrecSucc (v (u i+u j))
  w823203: ∀ i j, primrecSucc (w (subringIdentity D (u i / u j))) = primrecSucc (v (subringIdentity D (u i / u j)))
  w748634: ∀ i j k, primrecSucc (w (jjImpl D δ (u i / u k) (u j / u k))) = primrecSucc (v (jjImpl D δ (u i / u k) (u j / u k)))
  x1: ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  w838305: ∀ i j k, w ((u i+u j) / u k) ≤ 1 → v ((u i+u j) / u k) ≤ 1
  hnA: primrecSucc (maxCoordinateValuation w u) = m0
  ord: ∀ i, primrecSucc (v (u i)) - m0 = 0 ∨ a ≤ primrecSucc (v (u i)) - m0
theorem w877134 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w499819 {D: Derivation K F F} {u: Fin 4 → F} (h: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
theorem ValuationCondition.v639631 {v w: Valuation F Γ} {D: Derivation K F F} {δ: F → F} {n e a m0: ℤ}
    {u: Fin 4 → F} (h: ValuationCondition v w D δ n e a m0 u) (σ: Perm (Fin 4)) :
    ValuationCondition v w D δ n e a m0 (u ∘ σ) where
  w573381 := h.w573381
  bindEqAdd := w499819 h.bindEqAdd σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  w254570 := h.w254570
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  w823203 i j := h.w823203 (σ i) (σ j)
  w748634 i j k := h.w748634 (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  w838305 i j k := h.w838305 (σ i) (σ j) (σ k)
  hnA := by rw [w877134]; exact h.hnA
  ord i := h.ord (σ i)
theorem w084172.v159054 {v w: Valuation F Γ} {b: ℤ} {x: F} (ht: primrecSucc (w x) = primrecSucc (v x)) (h: w084172 b (v x)) :
    w084172 b (w x) := by
  by_cases hx: x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega
end S
section D
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ}
  {D: Derivation K F F} {δ: F → F} {n e a m0: ℤ} {u: Fin 4 → F}
theorem ValuationCondition.w542918 (h: ValuationCondition v w D δ n e a m0 u): maxCoordinateValuation w u ≠ 0 := by
  have: w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne 0))) this)
theorem ValuationCondition.aevalIff (h: ValuationCondition v w D δ n e a m0 u): ∃ j, primrecSucc (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold FourTermSeventhPowers.maxCoordinateValuation; rw [hj]
theorem ValuationCondition.v585129 (h: ValuationCondition v w D δ n e a m0 u) (i: Fin 4): 0 ≤ primrecSucc (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]
theorem ValuationCondition.w061647 (h: ValuationCondition v w D δ n e a m0 u) {x y: F} (_hx: x ≠ 0) (_hy: y ≠ 0)
    (hxy: x+y ≠ 0): min (primrecSucc (v x)) (primrecSucc (v y)) ≤ primrecSucc (v (x+y)) := by
  have := w084172.add v h.w573381 ((w084172.self (v x)).mono (min_le_left _ _))
    ((w084172.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'
theorem ValuationCondition.w473195 (h: ValuationCondition v w D δ n e a m0 u) {i j: Fin 4} (hij: i ≠ j) :
    min (primrecSucc (v (u i))) (primrecSucc (v (u j))) ≤ primrecSucc (v (u i+u j)) :=
  h.w061647 (h.bindEqAdd.ne i) (h.bindEqAdd.ne j) (h.bindEqAdd.off i j hij)
theorem ValuationCondition.w881442 (h: ValuationCondition v w D δ n e a m0 u) {i j: Fin 4} (hij: i ≠ j) :
    min (primrecSucc (v (u i+u j))) (primrecSucc (v (u j))) ≤ primrecSucc (v (u i)) := by
  have := h.w061647 (h.bindEqAdd.off i j hij) (neg_ne_zero.mpr (h.bindEqAdd.ne j)) (by simpa using h.bindEqAdd.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this
theorem ValuationCondition.w224517 (h: ValuationCondition v w D δ n e a m0 u): u 0+u 1 = -(u 2+u 3) := by
  have := h.bindEqAdd.eq; rw [Fin.sum_univ_four] at this; linear_combination this
theorem ValuationCondition.aevalIdentity_8 (h: ValuationCondition v w D δ n e a m0 u) :
    ¬ (0 < primrecSucc (v (u 0)) - m0 ∧ 0 < primrecSucc (v (u 1)) - m0 ∧ 0 < primrecSucc (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2: u 2 = -(u 0+u 1+u 3) := by
    have := h.bindEqAdd.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l: ∀ i, 0 < primrecSucc (v (u i)) - m0 → w084172 (m0+1) (v (u i)) := fun i hi => by
    right; omega
  have := w084172.existsCharZeroIsAlgClosed v (w084172.add v h.w573381 (w084172.add v h.w573381 (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.bindEqAdd.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.aevalIff
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  fin_cases j <;> simp at hj <;> omega
end D
section C
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ}
  {D: Derivation K F F} {δ: F → F} {n e a m0: ℤ} {u: Fin 4 → F}
theorem ValuationCondition.w690878 (h: ValuationCondition v w D δ n e a m0 u) (k: ℕ): primrecSucc (maxCoordinateValuation w u^k) ≤ k*m0 := by
  rw [w650837 h.w542918, h.hnA]
theorem ValuationCondition.w426214 (h: ValuationCondition v w D δ n e a m0 u) (i: Fin 4): w084172 (primrecSucc (v (u i))) (w (u i)) := by
  have := w084172.self (w (u i)); rwa [h.t1] at this
theorem ValuationCondition.w236026 (h: ValuationCondition v w D δ n e a m0 u) (i j: Fin 4) :
    w084172 (w557745 n e (primrecSucc (v (u i)) - primrecSucc (v (u j)))) (w (subringIdentity D (u i / u j))) := by
  refine w084172.v159054 (h.w823203 i j) ?_
  have := w670510 v D n e h.hD (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))
  rwa [w450434 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)] at this
theorem ValuationCondition.pp (h: ValuationCondition v w D δ n e a m0 u) (i j: Fin 4) :
    w084172 (7*n+min (a - 7*e) 0) (LevelSeven.pp D w u i j) := by
  unfold LevelSeven.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (w084172.evalLePow (((h.w426214 i).mul (h.w426214 j)).mul ((h.w236026 i j).pow 7)) (pow_ne_zero 2 h.w542918)
    (h.w690878 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [w557745]; push_cast; omega
theorem ValuationCondition.maxWronskianRatio (h: ValuationCondition v w D δ n e a m0 u): w084172 (7*n+min (a - 7*e) 0) (LevelSeven.maxWronskianRatio D w u) :=
  w084172.v479243 fun c => h.pp c.1 c.2
theorem ValuationCondition.pairedWronskianRatio (h: ValuationCondition v w D δ n e a m0 u): w084172 (7*n+min (a - 7*e) 0) (LevelSeven.pairedWronskianRatio D w u) :=
  w084172.max (h.pp 0 1) (h.pp 2 3)
theorem ValuationCondition.w573462 (h: ValuationCondition v w D δ n e a m0 u): LevelSeven.maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.bindEqAdd.atTopAlgebraMap
  have hp: LevelSeven.pp D w u i j ≠ 0 := by
    unfold LevelSeven.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.w542918)
    exact mul_ne_zero (mul_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j))))
  have: LevelSeven.pp D w u i j ≤ LevelSeven.maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)
theorem ValuationCondition.w336867 (h: ValuationCondition v w D δ n e a m0 u) :
    w084172 (primrecSucc (v (u 0))+primrecSucc (v (u 1))+primrecSucc (v (u 2))+primrecSucc (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.w426214 0).mul (h.w426214 1)).mul (h.w426214 2)).mul (h.w426214 3)
theorem ValuationCondition.w779108 (h: ValuationCondition v w D δ n e a m0 u) (i j k: Fin 4) :
    w084172 (min (w557745 n e (primrecSucc (v (u i)) - primrecSucc (v (u k)))) (w557745 n e (primrecSucc (v (u j)) - primrecSucc (v (u k)))))
      (w (jjImpl D δ (u i / u k) (u j / u k))) := by
  refine w084172.v159054 (h.w748634 i j k) ?_
  have := w136698 v D δ n e h.w573381 h.hδ h.hD h.h2 h.w254570 (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne k))
    (div_ne_zero (h.bindEqAdd.ne j) (h.bindEqAdd.ne k))
  rwa [w450434 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne k), w450434 v (h.bindEqAdd.ne j) (h.bindEqAdd.ne k)] at this
theorem ValuationCondition.matrixIdentityEqToP (h: ValuationCondition v w D δ n e a m0 u) :
    w084172 (7*n+min (a - 7*e) 0) (LevelSeven.matrixIdentityEqToP D w δ u) := by
  unfold LevelSeven.matrixIdentityEqToP
  rw [w.map_mul, w.map_pow]
  refine (w084172.evalLePow (h.w336867.mul ((h.w779108 1 2 3).pow 7)) (pow_ne_zero 4 h.w542918) (h.w690878 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  simp only [w557745]; push_cast; omega
end C
section Z
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ}
  {D: Derivation K F F} {δ: F → F} {n e a m0: ℤ} {u: Fin 4 → F}
theorem ValuationCondition.w021883 (h: ValuationCondition v w D δ n e a m0 u) (i j: Fin 4) :
    primrecSucc (Max.max (w (u i)) (w (u j))) = min (primrecSucc (v (u i))) (primrecSucc (v (u j))) := by
  have key: ∀ i j, w (u i) ≤ w (u j) → primrecSucc (v (u j)) ≤ primrecSucc (v (u i)) := fun i j hle => by
    have h1: w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne j)))]; exact hle
    have := w595928 v h.w573381 (div_ne_zero (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)) (h.x1 i j h1)
    rw [w450434 v (h.bindEqAdd.ne i) (h.bindEqAdd.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega
theorem ValuationCondition.smallerPairValuationRatio (h: ValuationCondition v w D δ n e a m0 u): smallerPairValuationRatio w u ≠ 0 ∧ 0 ≤ primrecSucc (smallerPairValuationRatio w u) ∧
    primrecSucc (smallerPairValuationRatio w u) ≤ primrecSucc (v (u 0+u 1)) - m0 := by
  have hm: ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.bindEqAdd.ne _)
  have s1 := h.w473195 (i := 0) (j := 1) (by decide)
  have s2 := h.w473195 (i := 2) (j := 3) (by decide)
  have hL13: primrecSucc (v (u 0+u 1)) = primrecSucc (v (u 2+u 3)) := by rw [h.w224517, Valuation.map_neg]
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  unfold FourTermSeventhPowers.smallerPairValuationRatio
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.w542918, ?_⟩
    rw [w752792 (hm 0 1) h.w542918, h.w021883, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.w542918, ?_⟩
    rw [w752792 (hm 2 3) h.w542918, h.w021883, h.hnA]; omega
theorem ValuationCondition.w305471 (h: ValuationCondition v w D δ n e a m0 u) (hN: CondSuccCondition D w u)
    (hj: primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u))) :
    w084172 (7*n+min (a - 7*e) 0) (w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7)*maxCoordinateValuation w u^3) := by
  have hL2: u 0+u 1 ≠ 0 := h.bindEqAdd.off 0 1 (by decide)
  have cr: ∀ k, w (u 0+u 1) < w (u k) → primrecSucc (v (u k)) ≤ primrecSucc (v (u 0+u 1)) := fun k hk => by
    have h1: w ((u 0+u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.bindEqAdd.ne k)))]
      exact le_of_lt hk
    have := w595928 v h.w573381 (div_ne_zero hL2 (h.bindEqAdd.ne k)) (h.w838305 0 1 k h1)
    rw [w450434 v hL2 (h.bindEqAdd.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have hL15 := cr 3 hN.2.2
  have hL3: w084172 (primrecSucc (v (u 0+u 1))+min (w557745 n e (primrecSucc (v (u 1)) - primrecSucc (v (u 3))))
      (w557745 n e (primrecSucc (v (u 0+u 1)) - primrecSucc (v (u 3)))) - (primrecSucc (v (u 1))+primrecSucc (v (u 3))))
      (v (nonnegativeMaxNonnegative D δ u)) := by
    have := w136698 v D δ n e h.w573381 h.hδ h.hD h.h2 h.w254570 (div_ne_zero (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3))
      (div_ne_zero hL2 (h.bindEqAdd.ne 3))
    rw [w450434 v (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3), w450434 v hL2 (h.bindEqAdd.ne 3)] at this
    have hd := w084172.evalLePow ((w084172.self (v (u 0+u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3)))
      (le_of_eq (w226269 v (h.bindEqAdd.ne 1) (h.bindEqAdd.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [nonnegativeMaxNonnegative] using hd
  have hw := w084172.v159054 hj hL3
  rw [w.map_mul, w.map_pow]
  refine ((h.w336867.mul (hw.pow 7)).mul (w084172.self (maxCoordinateValuation w u^3))).mono ?_
  rw [w650837 h.w542918, h.hnA]
  have t := h.w881442 (i := 0) (j := 1) (by decide)
  have s := h.w473195 (i := 0) (j := 1) (by decide)
  have w456816 := h.aevalIdentity_8
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.v585129 0; have := h.v585129 1; have := h.v585129 2; have := h.v585129 3
  simp only [w557745]; push_cast; omega
end Z
section R
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ}
  {D: Derivation K F F} {δ: F → F} {n e a m0: ℤ} {u: Fin 4 → F}
omit [Field F] in
theorem w623313 (x: Fin 4 → F) :
    existsFrameFlat x = x ∘ ⇑(Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3) := by
  funext i; fin_cases i <;> rfl
theorem ValuationCondition.w464955 (h: ValuationCondition v w D δ n e a m0 u)
    (hj: CondSuccCondition D w u → primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u)))
    (hL5: ValuationCondition v w D δ n e a m0 (existsFrameFlat u)) :
    w084172 (7*n+min (a - 7*e) 0) (LevelSeven.maxNonnegative D w δ u) := by
  unfold LevelSeven.maxNonnegative
  split_ifs with hN
  · exact h.w305471 hN (hj hN)
  · exact h.matrixIdentityEqToP
  · exact hL5.matrixIdentityEqToP
theorem ValuationCondition.w886556 (h: ValuationCondition v w D δ n e a m0 u)
    (hj: CondSuccCondition D w u → primrecSucc (w (nonnegativeMaxNonnegative D δ u)) = primrecSucc (v (nonnegativeMaxNonnegative D δ u)))
    (hL5: ValuationCondition v w D δ n e a m0 (existsFrameFlat u)) :
    w084172 (14*(7*n+min (a - 7*e) 0)) (LevelSeven.maxNonnegative_2 D w δ u) ∧ LevelSeven.maxNonnegative_2 D w δ u ≠ 0 := by
  obtain ⟨hL4, w396678, w892879⟩ := h.smallerPairValuationRatio
  have hjs := h.w464955 hj hL5
  have hL2: u 0+u 1 ≠ 0 := h.bindEqAdd.off 0 1 (by decide)
  have hX: w (u 0+u 1) / maxCoordinateValuation w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr hL2) h.w542918
  have hL9: primrecSucc (w (u 0+u 1) / maxCoordinateValuation w u) = primrecSucc (v (u 0+u 1)) - m0 := by
    rw [w752792 ((w.ne_zero_iff).mpr hL2) h.w542918, h.t2, h.hnA]
  have hL10: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*LevelSeven.maxWronskianRatio D w u^2 / FourTermSeventhPowers.smallerPairValuationRatio w u^5)^7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.w573462))
      (pow_ne_zero _ hL4))
  have he := h.he; have ha := h.ha
  unfold LevelSeven.maxNonnegative_2
  refine ⟨w084172.max (w084172.max ?_ ?_) (w084172.max ?_ ?_), ?_⟩
  · exact ((h.maxWronskianRatio.mul h.pairedWronskianRatio).pow 7).mono (by push_cast; omega)
  · refine ((w084172.evalLePow (((w084172.self _).pow 7).mul (h.maxWronskianRatio.pow 2)) (pow_ne_zero 5 hL4)
      (le_of_eq (w650837 hL4 5))).pow 7).mono ?_
    rw [hL9]; push_cast; omega
  · exact (((((w084172.self (FourTermSeventhPowers.smallerPairValuationRatio w u)).mono w396678).mul h.maxWronskianRatio).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hL10) (le_max_of_le_left (le_max_right _ _)))
theorem ValuationCondition.dEqAdd (h: ValuationCondition v w D δ n e a m0 u)
    (hj: ∀ t: Fin 3, CondSuccCondition D w (toFunInvFun t u) →
      primrecSucc (w (nonnegativeMaxNonnegative D δ (toFunInvFun t u))) = primrecSucc (v (nonnegativeMaxNonnegative D δ (toFunInvFun t u)))) :
    w084172 (14*(7*n+min (a - 7*e) 0)) (LevelSeven.dEqAdd D w δ u) ∧ LevelSeven.dEqAdd D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold LevelSeven.dEqAdd
  split_ifs with hz
  · have g: ValuationCondition v w D δ n e a m0 (toFunInvFun hz.choose u) := h.v639631 _
    have ga: ValuationCondition v w D δ n e a m0 (existsFrameFlat (toFunInvFun hz.choose u)) := by
      rw [w623313]; exact g.v639631 _
    exact g.w886556 (hj _) ga
  · refine ⟨((w084172.max h.maxWronskianRatio (w084172.v479243 fun k => (h.v639631 (Equiv.swap 0 k)).matrixIdentityEqToP)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.w573462)
      (le_max_left _ _)))⟩
end R
end w814078
theorem w814078: SubmonoidEndPlaceCondition := by
  intro K F _ _ _ _ _ D u hL0 w δ v n e a hP he ha hD hδ w472461 hL7
  have w573381: ∀ g, logLeNatAbs (v g) = 0 := hP.1
  have hmem: ∀ g ∈ rangeEqTop D δ u, primrecSucc (w g) = primrecSucc (v g) := fun g hg =>
    (hL7 g (w814078.w493035 hg)).1
  have hx: ∀ x y, x ∈ rangeEqTop D δ u → y ∈ rangeEqTop D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (hL7 _ (w814078.w770038 hx hy hy0)).2
  have h2: (2: F) ≠ 0 := by
    have: algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have w254570: primrecSucc (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨hL1, -, w462557⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨hL6, -, hL3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw: ∀ i, primrecSucc (v (u hL1)) ≤ primrecSucc (v (u i)) := fun i => by
    have hle: w (u i) ≤ w (u hL1) := by
      rw [← w462557]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1: w (u i / u hL1) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (hL0.ne hL1)))]; exact hle
    have := w814078.w595928 v w573381 (div_ne_zero (hL0.ne i) (hL0.ne hL1))
      (hx _ _ (w814078.w206807 D δ u i) (w814078.w206807 D δ u hL1) (hL0.ne hL1) h1)
    rw [w814078.w450434 v (hL0.ne i) (hL0.ne hL1)] at this; omega
  have lv: ∀ i, primrecSucc (v (u hL6)) ≤ primrecSucc (v (u i)) := fun i => by
    have hle: v (u i) ≤ v (u hL6) := by
      rw [← hL3]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact w814078.w948084 ((v.ne_zero_iff).mpr (hL0.ne i)) (by rw [w573381, w573381]) hle
  have hL12: primrecSucc (maxCoordinateValuation v u) = primrecSucc (maxCoordinateValuation w u) := by
    unfold FourTermSeventhPowers.maxCoordinateValuation; rw [w462557, hL3, hmem _ (w814078.w206807 D δ u hL1)]
    have := lw hL6; have := lv hL1; omega
  have G: w814078.ValuationCondition v w D δ n e a (primrecSucc (maxCoordinateValuation w u)) u :=
    { w573381 := w573381, bindEqAdd := hL0, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, w254570 := w254570
      t1 := fun i => hmem _ (w814078.w206807 D δ u i)
      t2 := fun i j => hmem _ (w814078.v857575 D δ u i j)
      w823203 := fun i j => hmem _ (w814078.w844179 D δ u i j)
      w748634 := fun i j k => hmem _ (w814078.w645524 D δ u i j k)
      x1 := fun i j => hx _ _ (w814078.w206807 D δ u i) (w814078.w206807 D δ u j) (hL0.ne j)
      w838305 := fun i j k =>
        hx _ _ (w814078.v857575 D δ u i j) (w814078.w206807 D δ u k) (hL0.ne k)
      hnA := rfl
      ord := fun i => by have := w472461 i; unfold LevelSeven.valuationIdentity at this; rwa [hL12] at this }
  obtain ⟨h1, h0⟩ := G.dEqAdd (fun t _ => hmem _ (w814078.w826639 D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega
end Arithmetic.LevelSeven
end
end

/- P.M46528 · DirectionalValuations.PadicAlgCl -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w881148
section
theorem w051171 (γ: Γ) (h: γ ≠ 0) (h0: logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -primrecSucc γ)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]
theorem w650837 (γ: Γ) (n: ℕ): primrecSucc (γ^n) = n*primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, primrecSucc]
      split_ifs with h
      · simp
      · exact rfl
    · simp [primrecSucc]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp
theorem w721335 (γ: Γ) (h: γ ≠ 0) (h0: logLeNatAbs γ = 0) (h1: primrecSucc γ = 1) (n: ℤ) :
    γ^n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rw [w051171 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl
variable {F: Type} [Field F] {v: Valuation F Γ} {t: F}
theorem w087482 (ht: primrecSucc (v t) = 1): v t ≠ 0 := by
  intro h; rw [h] at ht; simp [primrecSucc] at ht
theorem w226623 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1) (n: ℤ): primrecSucc (v t^n) = n := by
  rw [w721335 _ (w087482 ht) (w573381 t) ht n]
  simp [primrecSucc]
theorem w814202 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1): v t < 1 := by
  have := w721335 _ (w087482 ht) (w573381 t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩
theorem v994837 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1) {g: F} (hg: g ≠ 0) :
    v g = v t^primrecSucc (v g) := by
  rw [w721335 _ (w087482 ht) (w573381 t) ht, ← w051171 _ ((map_ne_zero v).mpr hg) (w573381 g)]
theorem v171196 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1) {g: F} (hg: g ≠ 0) (n: ℤ) :
    v g ≤ v t^n ↔ n ≤ primrecSucc (v g) := by
  rw [v994837 w573381 ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (w087482 ht))
      (w814202 w573381 ht),
    ← v994837 w573381 ht hg]
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v: Valuation F Γ} {t: F}
structure w579524 (D: Derivation K F F) (δ q: F → F) (v: Valuation F Γ) (t: F): Prop where
  w473521: ∀ g, logLeNatAbs (v g) = 0
  ht: primrecSucc (v t) = 1
  hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g)
  hδ: ∀ g, v (δ g) ≤ v g
  hq: ∀ g, v (q g) ≤ v g^2
  two: v 2 = 1
section
variable (ht: primrecSucc (v t) = 1) (w573381: ∀ g, logLeNatAbs (v g) = 0)
include ht w573381
theorem w221899 {x y: F} {a b: ℤ} (hx: v x ≤ v t^a) (hy: v y ≤ v t^b) :
    v (x*y) ≤ v t^(a+b) := by
  rw [map_mul, zpow_add₀ (w087482 ht)]; exact mul_le_mul' hx hy
theorem w202979 {x: F} {a b: ℤ} (hx: v x ≤ v t^a) (hb: b ≤ a): v x ≤ v t^b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (w087482 ht)) (w814202 w573381 ht).le hb)
theorem w925231 {x y: F} {a b c: ℤ} (hx: v x ≤ v t^a) (hy: v y ≤ v t^b) (ha: c ≤ a)
    (hb: c ≤ b) :
    v (x+y) ≤ v t^c :=
  v.map_add_le (w202979 ht w573381 hx ha) (w202979 ht w573381 hy hb)
theorem v381367 {x y: F} {a b c: ℤ} (hx: v x ≤ v t^a) (hy: v y ≤ v t^b) (ha: c ≤ a)
    (hb: c ≤ b) :
    v (x - y) ≤ v t^c :=
  v.map_sub_le (w202979 ht w573381 hx ha) (w202979 ht w573381 hy hb)
theorem v057790 {x: F} {a: ℤ} (hx: v x ≤ v t^a) (n: ℕ): v (x^n) ≤ v t^(n*a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n
theorem w837168 {g: F} (hg: g ≠ 0): v g ≤ v t^primrecSucc (v g) := le_of_eq (v994837 w573381 ht hg)
theorem w038499 {g: F} (hg: g ≠ 0): v g⁻¹ ≤ v t^(-primrecSucc (v g)) := by
  rw [map_inv₀, v994837 w573381 ht hg, zpow_neg, w226623 w573381 ht]
end
variable {D: Derivation K F F} {δ q: F → F}
theorem w956954 (e: w579524 D δ q v t) {x: F} {a: ℤ} (hx: v x ≤ v t^a): v (x / 2) ≤ v t^a := by
  rw [map_div₀, e.two, div_one]; exact hx
theorem w365524 (e: w579524 D δ q v t) (g: F): v (δ g / g) ≤ v t^(0: ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)
theorem w810407 (e: w579524 D δ q v t) (g: F): v (q g / g^2) ≤ v t^(0: ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)
theorem w879403 (e: w579524 D δ q v t) {g: F} (hg: g ≠ 0) (n: ℤ) (hn: 1 ≤ n ∨ (0 ≤ n ∧ primrecSucc (v g) = 0)) :
    v (subringIdentity D g) ≤ v t^(-n) := by
  unfold subringIdentity
  by_cases hL9: D g = 0
  · simp [hL9]
  have h12 := e.hD g hL9
  rw [map_div₀, v994837 e.w473521 e.ht hL9, v994837 e.w473521 e.ht hg, ← zpow_sub₀ (w087482 e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (w087482 e.ht)) (w814202 e.w473521 e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega
theorem w160069 (e: w579524 D δ q v t) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) {n: ℤ}
    (h1: v (subringIdentity D g) ≤ v t^(-n)) (h2: v (subringIdentity D h) ≤ v t^(-n)): v (jjImpl D δ g h) ≤ v t ^
        (-n) := by
  have: jjImpl D δ g h = (δ g / g*subringIdentity D h - δ h / h*subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity; field_simp
  rw [this]
  refine w956954 e (v381367 e.ht e.w473521 (w221899 e.ht e.w473521 (w365524 e g) h2) (w221899 e.ht e.w473521
      (w365524 e h) h1) ?_ ?_) <;> omega
theorem w438391 (e: w579524 D δ q v t) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) {n: ℤ}
    (h1: v (subringIdentity D g) ≤ v t^(-n)) (h2: v (subringIdentity D h) ≤ v t^(-n)) :
    v (natDegreeIdentity D δ q g h) ≤ v t^(-n + -n) := by
  have hj := w160069 e hg hh h1 h2
  unfold natDegreeIdentity
  have ht := e.ht; have w573381 := e.w473521
  refine w925231 (c := -n + -n) ht w573381 (w925231 (c := -n + -n) ht w573381 (w925231 (c := -n + -n) ht w573381 (v057790 ht w573381 hj 2)
    (w221899 ht w573381 (w810407 e g) (v057790 ht w573381 h2 2)) ?_ ?_) (w221899 ht w573381 (w810407 e h) (v057790 ht w573381 h1 2)) ?_ ?_)
    (w221899 ht w573381 h1 h2) ?_ ?_ <;> push_cast <;> omega
end
section
variable {F: Type} [Field F]
theorem w947218 {L: List F} {x: F} (hx: x ∈ L) {N: ℕ} (n: ℤ) (hn: |n| ≤ N) :
    x^n ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
theorem w569029 {L: List F} (e: Fin L.length → ℤ) (h: ∏ i, L.get i^e i ≠ 0)
    (i: Fin L.length)
    (hi: L.get i = 0): e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))
theorem w168715 {L: List F} {a b: ℕ} {g h: F} (hg: g ∈ univImage a L) (hh: h ∈ univImage b L)
    (w586492: g ≠ 0)
    (h0: h ≠ 0): g*h ∈ univImage (a+b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', hL30, rfl⟩ := hh
  refine ⟨e+e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hL30 i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [w569029 e w586492 i hi, w569029 e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]
theorem v319936 {L: List F} {a b: ℕ} (hab: a ≤ b) {g: F}
    (hg: g ∈ univImage a L): g ∈ univImage b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
theorem w471959 {x: F} (hx: x ∈ L): x ∈ univImage 400 L := by
  have := w947218 hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this
theorem w752792 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [map_div₀, v994837 w573381 ht hx, v994837 w573381 ht hy, ← zpow_sub₀ (w087482 ht)]
  simp only [w226623 w573381 ht]
theorem w345936 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1)
    (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y: F} (hx: x ∈ L) (hy: y ∈ L) (x0: x ≠ 0) (hL7: y ≠ 0) (hxy: w x ≤ w y) :
    primrecSucc (v y) ≤ primrecSucc (v x) := by
  have hm: x*y^(-1: ℤ) ∈ univImage 400 L := by
    have := w168715 (w947218 hx (N := 1) 1 (by norm_num)) (w947218 hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ hL7)
    rw [zpow_one] at this
    exact v319936 (by norm_num) this
  have hw: w (x*y^(-1: ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr hL7))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hL7))] at hv1
  rwa [v994837 w573381 ht hL7, v171196 w573381 ht x0] at hv1
theorem w911380 (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y: F} (hx: x ∈ L) (hy: y ∈ L) (hxy: w x = w y): primrecSucc (v x) = primrecSucc (v y) := by
  rw [← (hT x (w471959 hx)).1, ← (hT y (w471959 hy)).1, hxy]
theorem w705004 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1)
    (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X: F} (hX: X ∈ univImage 400 L) (w214124: X ≠ 0) {N: ℤ} (hN: v X ≤ v t^N): N ≤ primrecSucc (w X) := by
  rw [(hT X hX).1]; exact (v171196 w573381 ht w214124 N).mp hN
end
end w881148
end Arithmetic.LevelSeven
end
end
end
