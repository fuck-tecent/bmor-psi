import Conjectures.Goldbach.AlreadFourTerm.Geometry.PowerOfTwoOrders1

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
namespace w624849
theorem w020717 {R X T Θ t: Γ} (hR1: R ≤ 1) (hX1: X ≤ 1) (hL24: X ≠ 0)
    (hT: R*T^7 ≤ max (t^7*Θ^4 / X^3) (Θ^7)) (ht: t < 1) (hΘ: Θ ≠ 0)
    (hL6: Θ < 1): (R*X*T^2)^4 < Θ^2 := by
  refine w821943 ?_ (w894716 hΘ hL6 ht)
  calc (R*X*T^2)^7 = R^5*(X^7*(R*T^7)^2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R^7 = R^5*R^2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X^7*(R*T^7)^2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t^14*Θ^8) (Θ^14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have hL128: X^7*(t^7*Θ^4 / X^3)^2 = X*(t^14*Θ^8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X^7 = X*X^(3*2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ hL24)]
          rw [hL128]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
theorem w180093 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (s: Fin 4 → F) (Θ: Γ) (hs: s 0+s 1+s 2+s 3 = 0)
    (hL0: ∀ i, s i ≠ 0) (hl: s 3*D (s 1) - s 1*D (s 3) ≠ 0)
    (h0: w (s 0) = maxCoordinateValuation w s) (h1: w (s 1) = maxCoordinateValuation w s) (h23: w (s 2) ≤ w (s 3))
    (h3: w (s 3) ≤ w (s 1)) (hH: SubDegLowFlagData D w δ (existsFrameFlat s) Θ) (hΘ: Θ ≠ 0) (hL6: Θ < 1)
    (h2: w 2 < 1) (hz: w574720 D w (existsFrameFlat s) ≤ w 2^4*Θ^2) :
    w (v930430 D s 1)^4 < Θ^2 := by
  have hw: ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL0 i)
  have hs0 := hL0 0
  have hs1 := hL0 1
  have hL48 := hL0 2
  have hL15 := hL0 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [w749077]; exact h1)
  have hT' : w (s 2 / s 3)*w (w563421 D (existsFrameFlat s))^7 ≤
      max (w 2^7*Θ^4 / w (s 3 / s 1)^3) (Θ^7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c: F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3)*w (s 3 / s 1)^2*w (v930430 D (existsFrameFlat s) c)^4 ≤ w 2^4*Θ^2 := by
    have e: s 2*s 3*s 1*v930430 D (existsFrameFlat s) c^4 / s 0^3 =
        s 2 / s 3*(s 3 / s 1)^2*v930430 D (existsFrameFlat s) c^4*(s 1 / s 0)^3 := by
      field_simp
    have hL42: w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2: w574720 D w (existsFrameFlat s) = w (s 2*s 3*s 1*v930430 D (existsFrameFlat s) c^4 / s 0^3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), hL42, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have hL17: lam D s ≠ 0 := by
    intro hL9
    apply hl
    have: D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := hL9
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hL15)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hL15))
    · simpa [smul_eq_mul] using h''
  have hwr := w017049 D s hs hL0 hl
  rw [w361131 D s hs1 hL15] at hwr
  have e2: v930430 D (existsFrameFlat s) 1 = v930430 D (existsFrameFlat s) c+(1 - c)*w563421 D (existsFrameFlat s)^2 := by
    simp only [v930430]; ring
  have hk: s 0*v930430 D s 1+s 2*v930430 D (existsFrameFlat s) 1 = 0 := by
    have hL93: (s 1*s 3*lam D s^3)*(s 0*v930430 D s 1+s 2*v930430 D (existsFrameFlat s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hL93 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hL15) (pow_ne_zero _ hL17))
    · exact h
  have w694113: v930430 D s 1 = -(s 2 / s 3*(s 3 / s 1)*(s 1 / s 0)) *
      (v930430 D (existsFrameFlat s) c+(1 - c)*w563421 D (existsFrameFlat s)^2) := by
    rw [← e2, show s 2 / s 3*(s 3 / s 1)*(s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have hL42: w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with hL40
  set R := w (s 2 / s 3) with w528665
  set T := w (w563421 D (existsFrameFlat s)) with w416322
  set Z := w (v930430 D (existsFrameFlat s) c) with w675658
  have hL24: X ≠ 0 := by rw [hL40, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1: X ≤ 1 := by
    rw [hL40, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1: R ≤ 1 := by
    rw [w528665, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1: w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := w122033 w h2
      have hL90: (7: F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle: w (v930430 D s 1) ≤ max (R*X*Z) (R*X*T^2) := by
    rw [w694113, map_mul, Valuation.map_neg, map_mul, map_mul, hL42, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (v930430 D (existsFrameFlat s) c)) (w ((1 - c)*w563421 D (existsFrameFlat s)^2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hL94: w 8 < 1 := by
    rw [show (8: F) = 2^3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA: (R*X*Z)^4 < Θ^2 := w474809 hR1 hX1 hz' h2 hΘ
  have hB: (R*X*T^2)^4 < Θ^2 := w020717 hR1 hX1 hL24 hT' h2 hΘ hL6
  calc w (v930430 D s 1)^4 ≤ (max (R*X*Z) (R*X*T^2))^4 := pow_le_pow_left' hle 4
    _ < Θ^2 := by
      rcases le_total (R*X*Z) (R*X*T^2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA
theorem w501353 {F: Type} [Field F] (w: Valuation F Γ) (u b: Fin 4 → F)
    (hL0: ∀ i, u i ≠ 0) (hb: b ∈ [u, existsFrameFlat u]) (i: Fin 4): w859662 w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hL0
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hL0 _
  unfold w859662
  exact hb' _
theorem w068483 {F: Type} (s: Fin 4 → F): existsFrameFlat (existsFrameFlat s) = s := by
  funext i; fin_cases i <;> rfl
theorem w246282 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (hl: lam D s ≠ 0): s 3*D (s 1) - s 1*D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, subringIdentity, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]
theorem w362121 {a b c: Γ} (ha: a^4 < c) (hb: b^4 < c): (max a b)^4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha
theorem w737155 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (Θ: Γ) (hL0: ∀ i, s i ≠ 0)
    (h0: w (s 0) = maxCoordinateValuation w s) (h1: w (s 1) = maxCoordinateValuation w s) (h23: w (s 2) ≤ w (s 3))
    (h3: w (s 3) ≤ w (s 1)) (h2: w 2 < 1) (hΘ: Θ ≠ 0) (hz: w574720 D w s ≤ w 2^4*Θ^2) :
    w (v930430 D s 1)^4 < Θ^2 := by
  have hs0 := hL0 0
  have hs1 := hL0 1
  have hL48 := hL0 2
  have hL15 := hL0 3
  have hc: ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2: w574720 D w s = w (s 0*s 1*s 3*v930430 D s 1^4 / s 2^3) := by
    simp only [w574720, hc, ite_false]
  have e: v930430 D s 1^4 = s 0*s 1*s 3*v930430 D s 1^4 / s 2^3 *
      (s 2^3 / (s 0*s 1*s 3)) := by
    field_simp
  have hL12: w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21: w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq: w (s 2^3 / (s 0*s 1*s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) hL15))), map_pow, map_mul, map_mul]
    calc w (s 2)^3 = w (s 2)*w (s 2)*w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0)*w (s 1)*w (s 3) := mul_le_mul' (mul_le_mul' hL12 h21) h23
  have hL94: w 8 < 1 := by
    rw [show (8: F) = 2^3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (v930430 D s 1)^4 = w (v930430 D s 1^4) := (map_pow _ _ _).symm
    _ = w (s 0*s 1*s 3*v930430 D s 1^4 / s 2^3)*w (s 2^3 / (s 0*s 1*s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0*s 1*s 3*v930430 D s 1^4 / s 2^3) := mul_le_of_le_one_right' hq
    _ ≤ w 2^4*Θ^2 := by rw [← hz2]; exact hz
    _ < Θ^2 := w802642 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)
theorem w317698 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) {L Θ: Γ} (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u)
    (d: S.Dir) (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  have hsum: ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := w593607 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne: ∀ i, w859662 S.finsuppStrictBound b i ≠ 0 := w501353 S.finsuppStrictBound u b hu.ne hb
  have hL33: w859662 S.finsuppStrictBound b 0+w859662 S.finsuppStrictBound b 1+w859662 S.finsuppStrictBound b 2+w859662 S.finsuppStrictBound b 3 = 0 := by
    have := w532358 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, w823203⟩ := w003442 S.finsuppStrictBound u b hsum hb h3
  have hA: maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := w509598 S.finsuppStrictBound u b hb
  obtain ⟨-, h23⟩ := w910518 S.finsuppStrictBound b
  have hL56: u ∈ [u, existsFrameFlat u] := by simp
  have hL14: SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (w859662 S.finsuppStrictBound b)) Θ ∧ lam D (w859662 S.finsuppStrictBound b) ≠ 0 ∧
      (w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b) ∨
        w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound b))) := by
    obtain ⟨hL86, -, -, -, -, ⟨hL20, -, hL32, hL62⟩, -⟩ := hN
    have hL17: lam D (w859662 S.finsuppStrictBound u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hL20; exact hL86 hL20.symm
    have hL64: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound u) ∨
        w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound u)) := by
      unfold w476996; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hL62, hL17, hL64⟩
    · rw [List.mem_singleton.1 h, w783618, w068483,
        w361131 D _ (w501353 S.finsuppStrictBound u u hu.ne hL56 1)
          (w501353 S.finsuppStrictBound u u hu.ne hL56 3)]
      exact ⟨hL32, neg_ne_zero.2 hL17, hL64.symm⟩
  set s := w859662 S.finsuppStrictBound b with w361782
  have hL9: S.finsuppStrictBound (s 0) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t0
  have hL16: S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have h31: S.finsuppStrictBound (s 3) ≤ S.finsuppStrictBound (s 1) := by rw [t1]; exact le_of_lt w823203
  obtain ⟨-, -, hL4, -, hL34, -, -⟩ := hN
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w503105: S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hL6: Θ < 1 := hL34
  have hl := w246282 D s hL14.2.1
  have htA: S.finsuppStrictBound (w563421 D s)^4 < Θ^2 := w821943
    (w498069 D S.finsuppStrictBound S.δ0 s Θ hL33 hsne hl hL9 hL16 h23 h31 hL14.1)
    (w297111 hL4 hL6 w503105)
  have hL83: S.finsuppStrictBound (v930430 D s 1)^4 < Θ^2 := by
    rcases hL14.2.2 with h | h
    · exact w737155 D S.finsuppStrictBound s Θ hsne hL9 hL16 h23 h31 w503105 hL4 (by rw [← h]; exact hL1.1)
    · exact w180093 D S.finsuppStrictBound S.δ0 s Θ hL33 hsne hl hL9 hL16 h23 h31 hL14.1 hL4 hL6 w503105
        (by rw [← h]; exact hL1.1)
  have hL100: S.finsuppStrictBound (w563421 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hL6 (by norm_num))))
  have hL54: D (w563421 D s) / lam D s = v930430 D s 1 - w563421 D s - w563421 D s^2 := by simp only [v930430]; ring
  have hL38: S.finsuppStrictBound (D (w563421 D s) / lam D s)^4 < Θ^2 := by
    rw [hL54]
    have hsq: S.finsuppStrictBound (w563421 D s^2) ≤ S.finsuppStrictBound (w563421 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hL100
    have hle: S.finsuppStrictBound (v930430 D s 1 - w563421 D s - w563421 D s^2) ≤ max (S.finsuppStrictBound (v930430 D s 1)) (S.finsuppStrictBound (w563421 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (w362121 hL83 htA)
  have hM: (max (S.finsuppStrictBound (w563421 D s)) (S.finsuppStrictBound (D (w563421 D s) / lam D s)))^4 < Θ^2 :=
    w362121 htA hL38
  have hnA: maxCoordinateValuation S.finsuppStrictBound s ≠ 0 := by
    rw [← hL9]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc: S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (w281531 D S.δ0 s 0)^4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e: w680947 D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (w281531 D S.δ0 s 0)^4 := by
      show S.finsuppStrictBound (s 0*s 1*w281531 D S.δ0 s (if S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) then 1 / 7 else 0)^4) /
        maxCoordinateValuation S.finsuppStrictBound s^2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, hL9, hL16, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have hL169: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hL5
  have hlt: S.finsuppStrictBound 2*max (S.finsuppStrictBound (w563421 D s)) (S.finsuppStrictBound (D (w563421 D s) / lam D s)) <
      S.finsuppStrictBound (w281531 D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 hL169))) hyc
  have hL49 := w601689 S d s (hsne 1) (hsne 3) hL14.2.1
  have hL39: w281531 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx: s 0*s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hL59: w281531 D (S.δ d) s 0 - w281531 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hL59]
  · exact w943752 S d (s 0*s 1) (w281531 D (S.δ d) s 0) (w281531 D S.δ0 s 0) hx hL39
      (w425041 ((Valuation.ne_zero_iff _).2 hL59) ((Valuation.ne_zero_iff _).2 hL39)
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (lt_of_le_of_lt hL49 hlt))
theorem w729308 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w859662 w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      w859662 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold w859662; split_ifs <;> simp [Equiv.swap_apply_def]
theorem w155926 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (b: Fin 4 → F) (hL0: ∀ i, b i ≠ 0) (d: S.Dir)
    (h0: w859662 (S.w d) b 0 = w859662 S.finsuppStrictBound b 0) (h1: w859662 (S.w d) b 1 = w859662 S.finsuppStrictBound b 1)
    (hs: w859662 (S.w d) b ≠ w859662 S.finsuppStrictBound b) :
    S.finsuppStrictBound (w859662 S.finsuppStrictBound b 2) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) ∧
      S.w d (w859662 S.finsuppStrictBound b 3) < S.w d (w859662 S.finsuppStrictBound b 2) ∧
      w859662 (S.w d) b = w859662 S.finsuppStrictBound b ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4)) := by
  have hlt: ∀ {i j: Fin 4}, S.finsuppStrictBound (b i) < S.finsuppStrictBound (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply w982526 ((Valuation.ne_zero_iff _).2 (hL0 j))
    rw [S.size, S.size]
    exact w425041 ((Valuation.ne_zero_iff _).2 (hL0 i)) ((Valuation.ne_zero_iff _).2 (hL0 j))
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  obtain ⟨d2, d3⟩ := w729308 (S.w d) b
  obtain ⟨c2, w915672⟩ := w729308 S.finsuppStrictBound b
  have key: ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have hL113: w859662 (S.w d) b 2 = w859662 S.finsuppStrictBound b 2 ∧ w859662 (S.w d) b 3 = w859662 S.finsuppStrictBound b 3 := by
      rw [d2, d3, c2, w915672]
      by_cases hc0: S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2)
      · simp [hc0, hlt hc0]
      · have hcd: ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hL113.1
    · exact hL113.2
  obtain ⟨hc0, hcd⟩ := key
  have hL2: S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, w915672]
  simp only [hc0, ite_false]
  refine ⟨hL2, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, w915672, hc0, hcd]
  · simp [d3, c2, hc0, hcd]
theorem w505628 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) {L Θ: Γ} (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u)
    (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (w859662 S.finsuppStrictBound b)) Θ ∧ lam D (w859662 S.finsuppStrictBound b) ≠ 0 ∧
      (w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b) ∨ w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound b))) ∧
      S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b))^4 < Θ^2 ∧
      S.finsuppStrictBound (D (w563421 D (w859662 S.finsuppStrictBound b)) / lam D (w859662 S.finsuppStrictBound b))^4 < Θ^2 ∧
      S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (w281531 D S.δ0 (w859662 S.finsuppStrictBound b) 0)^4 := by
  have hsum: ∑ i, u i = 0 := hu.eq
  have hsne: ∀ i, w859662 S.finsuppStrictBound b i ≠ 0 := w501353 S.finsuppStrictBound u b hu.ne hb
  have hL33: w859662 S.finsuppStrictBound b 0+w859662 S.finsuppStrictBound b 1+w859662 S.finsuppStrictBound b 2+w859662 S.finsuppStrictBound b 3 = 0 := by
    have := w532358 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, w823203⟩ := w003442 S.finsuppStrictBound u b hsum hb h3
  have hc0: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA: maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := w509598 S.finsuppStrictBound u b hb
  obtain ⟨-, h23⟩ := w910518 S.finsuppStrictBound b
  have hL56: u ∈ [u, existsFrameFlat u] := by simp
  have hL14: SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (w859662 S.finsuppStrictBound b)) Θ ∧ lam D (w859662 S.finsuppStrictBound b) ≠ 0 ∧
      (w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b) ∨
        w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound b))) := by
    obtain ⟨hL86, -, -, -, -, ⟨hL20, -, hL32, hL62⟩, -⟩ := hN
    have hL17: lam D (w859662 S.finsuppStrictBound u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hL20; exact hL86 hL20.symm
    have hL64: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound u) ∨
        w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (existsFrameFlat (w859662 S.finsuppStrictBound u)) := by
      unfold w476996; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hL62, hL17, hL64⟩
    · rw [List.mem_singleton.1 h, w783618, w068483,
        w361131 D _ (w501353 S.finsuppStrictBound u u hu.ne hL56 1)
          (w501353 S.finsuppStrictBound u u hu.ne hL56 3)]
      exact ⟨hL32, neg_ne_zero.2 hL17, hL64.symm⟩
  refine ⟨hL14.1, hL14.2.1, hL14.2.2, ?_⟩
  set s := w859662 S.finsuppStrictBound b with w361782
  have hL9: S.finsuppStrictBound (s 0) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t0
  have hL16: S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have h31: S.finsuppStrictBound (s 3) ≤ S.finsuppStrictBound (s 1) := by rw [t1]; exact le_of_lt w823203
  obtain ⟨-, -, hL4, -, hL34, -, -⟩ := hN
  have w503105: S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hL6: Θ < 1 := hL34
  have hl := w246282 D s hL14.2.1
  have htA: S.finsuppStrictBound (w563421 D s)^4 < Θ^2 := w821943
    (w498069 D S.finsuppStrictBound S.δ0 s Θ hL33 hsne hl hL9 hL16 h23 h31 hL14.1)
    (w297111 hL4 hL6 w503105)
  have hL83: S.finsuppStrictBound (v930430 D s 1)^4 < Θ^2 := by
    rcases hL14.2.2 with h | h
    · exact w737155 D S.finsuppStrictBound s Θ hsne hL9 hL16 h23 h31 w503105 hL4 (by rw [← h]; exact hL1.1)
    · exact w180093 D S.finsuppStrictBound S.δ0 s Θ hL33 hsne hl hL9 hL16 h23 h31 hL14.1 hL4 hL6 w503105
        (by rw [← h]; exact hL1.1)
  have hL100: S.finsuppStrictBound (w563421 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hL6 (by norm_num))))
  have hL54: D (w563421 D s) / lam D s = v930430 D s 1 - w563421 D s - w563421 D s^2 := by simp only [v930430]; ring
  have hL38: S.finsuppStrictBound (D (w563421 D s) / lam D s)^4 < Θ^2 := by
    rw [hL54]
    have hsq: S.finsuppStrictBound (w563421 D s^2) ≤ S.finsuppStrictBound (w563421 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hL100
    have hle: S.finsuppStrictBound (v930430 D s 1 - w563421 D s - w563421 D s^2) ≤ max (S.finsuppStrictBound (v930430 D s 1)) (S.finsuppStrictBound (w563421 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (w362121 hL83 htA)
  have hnA: maxCoordinateValuation S.finsuppStrictBound s ≠ 0 := by
    rw [← hL9]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc: S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (w281531 D S.δ0 s 0)^4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e: w680947 D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (w281531 D S.δ0 s 0)^4 := by
      show S.finsuppStrictBound (s 0*s 1*w281531 D S.δ0 s (if S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) then 1 / 7 else 0)^4) /
        maxCoordinateValuation S.finsuppStrictBound s^2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, hL9, hL16, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, hL38, hyc⟩
namespace w615768
theorem w029357 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (s: Fin 4 → F) (Θ: Γ) (hL0: ∀ i, s i ≠ 0)
    (h1: w (s 1) = maxCoordinateValuation w s) (h23: w (s 2) = w (s 3)) (hL23: w (s 2+s 3) = w (s 3))
    (hH: SubDegLowFlagData D w δ (existsFrameFlat s) Θ) (hL6: Θ < 1) (h2: w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (w563421 D (existsFrameFlat s)) < 1 ∧ w (w721339 D δ (existsFrameFlat s)) ≤ 1 := by
  have hw: ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hL0 i)
  obtain ⟨-, -, hT, hL13, hE⟩ := hH (by rw [w749077]; exact h1)
  have hc: ¬ w (existsFrameFlat s 0+existsFrameFlat s 1) < w (existsFrameFlat s 1) := by
    change ¬ w (s 2+s 3) < w (s 3)
    rw [hL23]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3)*w (w563421 D (existsFrameFlat s))^7 ≤
      max (w 2^7*Θ^4 / w (s 3 / s 1)^3) (Θ^7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3)^2*w721339 D δ (existsFrameFlat s)^14) ≤ max (w 2^7) (w (s 2 / s 3)^2) :=
    hL13
  clear hT hL13
  have hR: w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have hL4: Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hL112: w 2^7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e: w 2^7*Θ^4 / Θ^3 = w 2^7*Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 hL4)]
    rw [e] at hT'
    have hm: max (w 2^7*Θ) (Θ^7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' hL6 (by norm_num))
      calc w 2^7*Θ ≤ w 2^7*1 := mul_le_mul' le_rfl hL6.le
        _ = w 2^7 := mul_one _
        _ < 1 := hL112
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right hL112.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))
theorem w483912 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0)
    (hL2: S.finsuppStrictBound g = S.finsuppStrictBound h) (hlt: S.w d h < S.w d g): S.finsuppStrictBound (g+h) = S.finsuppStrictBound h := by
  by_contra hL0
  have hle: S.finsuppStrictBound (g+h) ≤ S.finsuppStrictBound h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq hL2) le_rfl)
  have hL138: S.finsuppStrictBound (g+h) < S.finsuppStrictBound (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle hL0
  have he: g = -h+(g+h) := by ring
  by_cases hz: g+h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, w934988 S d (neg_ne_zero.2 hh)
      (w425041 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hL138), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
theorem w989119 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (Θ: Γ) (hs: s 0+s 1+s 2+s 3 = 0)
    (hL0: ∀ i, s i ≠ 0) (hl: s 3*D (s 1) - s 1*D (s 3) ≠ 0)
    (hL10: w (s 0) = w (s 1)) (h23: w (s 2) = w (s 3)) (hx: w (s 3 / s 1) = Θ)
    (h2: w 2 < 1)
    (hz: w574720 D w s ≤ w 2^4*Θ^2 ∨ w574720 D w (existsFrameFlat s) ≤ w 2^4*Θ^2) :
    w (v930430 D (existsFrameFlat s) 1) ≤ 1 := by
  have hs0 := hL0 0
  have hs1 := hL0 1
  have hL48 := hL0 2
  have hL15 := hL0 3
  have hL17: lam D s ≠ 0 := by
    intro hL9
    apply hl
    have: D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := hL9
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hL15)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hL15))
    · simpa [smul_eq_mul] using h''
  have hwr := w017049 D s hs hL0 hl
  rw [w361131 D s hs1 hL15] at hwr
  have hk: s 0*v930430 D s 1+s 2*v930430 D (existsFrameFlat s) 1 = 0 := by
    have hL93: (s 1*s 3*lam D s^3)*(s 0*v930430 D s 1+s 2*v930430 D (existsFrameFlat s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hL93 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hL15) (pow_ne_zero _ hL17))
    · exact h
  set e := v930430 D (existsFrameFlat s) 1 with he
  have hzs: v930430 D s 1 = -(s 2*e) / s 0 := by
    field_simp; linear_combination hk
  have hc: ¬ w (s 0) < w (s 1) := by rw [hL10]; exact lt_irrefl _
  have hca: ¬ w (existsFrameFlat s 0) < w (existsFrameFlat s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA: w574720 D w (existsFrameFlat s) = w (s 2*s 3*s 1*e^4 / s 0^3) := by
    unfold w574720; simp only [hca, ite_false]; rfl
  have hS: w574720 D w s = w (s 2*s 3*s 1*e^4 / s 0^3) := by
    unfold w574720; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE: s 2*s 3*s 1*e^4 / s 0^3 =
      s 2 / s 3*(s 3 / s 1)^2*(s 1 / s 0)^3*e^4 := by
    field_simp
  have hL42: w (s 1 / s 0) = 1 := by
    rw [map_div₀, hL10, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32: w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 hL15)]
  have w573381: w (s 2*s 3*s 1*e^4 / s 0^3) = Θ^2*w e^4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, hL42, h32, one_pow,
      one_mul, mul_one]
  have hΘ: Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero hL15 hs1)
  have hb: Θ^2*w e^4 ≤ Θ^2*w 2^4 := by
    rw [mul_comm (Θ^2) (w 2^4), ← w573381]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4: w e^4 ≤ w 2^4 := by
    have := mul_le_mul_left hb (Θ^2)⁻¹
    rwa [mul_comm (Θ^2) (w e^4), mul_comm (Θ^2) (w 2^4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1: w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le
theorem w614428 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u b: Fin 4 → F) (Θ: Γ) (hb: b ∈ [u, existsFrameFlat u])
    (hL0: ∀ i, w859662 w b i ≠ 0) (hmax: w680947 D w δ b = w580876 D w δ u)
    (hL10: w (w859662 w b 0) = w (w859662 w b 1)) (h23: w (w859662 w b 2) = w (w859662 w b 3))
    (hx: w (w859662 w b 3 / w859662 w b 1) = Θ) :
    Θ^2*w (w281531 D δ (existsFrameFlat (w859662 w b)) 0)^4 ≤ w (w281531 D δ (w859662 w b) 0)^4 := by
  have hab: w680947 D w δ (existsFrameFlat b) ≤ w680947 D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, w068483]; exact le_max_left _ _
  set s := w859662 w b with hs
  have hc0: ¬ w (s 0) < w (s 1) := by rw [hL10]; exact lt_irrefl _
  have hL44: ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1: w680947 D w δ b = w (s 0*s 1*w281531 D δ s 0^4) / maxCoordinateValuation w s^2 := by
    show w (s 0*s 1*w281531 D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0)^4) / maxCoordinateValuation w s^2 = _
    simp only [hc0, ite_false]
  have e2: w680947 D w δ (existsFrameFlat b) = w (s 2*s 3*w281531 D δ (existsFrameFlat s) 0^4) / maxCoordinateValuation w s^2 := by
    show w822701 D w δ (w859662 w (existsFrameFlat b)) = _
    rw [w783618, ← hs, ← w749077 w s]
    show w (s 2*s 3*w281531 D δ (existsFrameFlat s) (if w (s 2) < w (s 3) then 1 / 7 else 0)^4) /
      maxCoordinateValuation w (existsFrameFlat s)^2 = _
    simp only [hL44, ite_false]
  have hnA: maxCoordinateValuation w s^2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := w148262 w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (hL0 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2*s 3*w281531 D δ (existsFrameFlat s) 0^4) ≤ w (s 0*s 1*w281531 D δ s 0^4) := by
    have := mul_le_mul_left hab (maxCoordinateValuation w s^2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3: w (s 3) = Θ*w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (hL0 1))]
  have hL99: w (s 0)*w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (hL0 0)) ((Valuation.ne_zero_iff _).2 (hL0 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← hL10] at hab'
  have key: (w (s 0)*w (s 0))*(Θ^2*w (w281531 D δ (existsFrameFlat s) 0)^4) ≤
      (w (s 0)*w (s 0))*w (w281531 D δ s 0)^4 := by
    calc (w (s 0)*w (s 0))*(Θ^2*w (w281531 D δ (existsFrameFlat s) 0)^4)
        = Θ*w (s 0)*(Θ*w (s 0))*w (w281531 D δ (existsFrameFlat s) 0)^4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0)*w (s 0)*w (w281531 D δ s 0)^4 := hab'
  rw [hL10] at hL99 key
  have := mul_le_mul_right key (w (s 1)*w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ hL99, inv_mul_cancel_left₀ hL99] at this
theorem w171779 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (hL0: ∀ i, s i ≠ 0) (hl: lam D s ≠ 0)
    (k: F) (hk: k*(1+w563421 D (existsFrameFlat s)) = 1) :
    lam D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) = lam D s*(1+w563421 D (existsFrameFlat s)) ∧
    w563421 D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) = k*w563421 D s ∧
    D (w563421 D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2: Fin 4) 3
        : Perm (Fin 4))) =
      k^2*(D (w563421 D s) / lam D s) - k^3*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s) := by
  have e0: (Equiv.swap (2: Fin 4) 3) 0 = 0 := by decide
  have e1: (Equiv.swap (2: Fin 4) 3) 1 = 1 := by decide
  have w694113: (Equiv.swap (2: Fin 4) 3) 3 = 2 := by decide
  have hom: ∀ a b: F, a ≠ 0 → b ≠ 0 → subringIdentity D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold subringIdentity
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := hL0 0
  have h1 := hL0 1
  have h2 := hL0 2
  have h3 := hL0 3
  have hL: lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, w694113]
    exact hom _ _ h1 h2
  have hL72: lam D (existsFrameFlat s) = -lam D s := by
    unfold lam
    show subringIdentity D (s 3 / s 1) = -subringIdentity D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT: w563421 D (existsFrameFlat s)*lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold w563421
    rw [hL72]
    show subringIdentity D (s 2 / s 3) / -lam D s*lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have hL45: lam D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) =
      lam D s*(1+w563421 D (existsFrameFlat s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu: 1+w563421 D (existsFrameFlat s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have hL150: k = (1+w563421 D (existsFrameFlat s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hL71: w563421 D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) = k*w563421 D s := by
    have: w563421 D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) =
        subringIdentity D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) := by
      unfold w563421
      simp only [Function.comp_apply, e0, e1]
    rw [this, hL45, hL150]
    unfold w563421
    field_simp
  have hL155: D k = -(k^2*D (w563421 D (existsFrameFlat s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have: D k = -(k*D (w563421 D (existsFrameFlat s)))*k := by
      calc D k = D k*(k*(1+w563421 D (existsFrameFlat s))) := by rw [hk, mul_one]
        _ = -(k*D (w563421 D (existsFrameFlat s)))*k := by linear_combination k*h
    rw [this]
    ring
  refine ⟨hL45, hL71, ?_⟩
  rw [hL71, hL45, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hL155]
  set T := w563421 D (existsFrameFlat s)
  have hk' : k*(1+T) = 1 := hk
  field_simp
  linear_combination (D (w563421 D s)*k^2 - k^3*w563421 D s*D T - k*(1+k)*D (w563421 D s) +
    k^2*(1+k)*w563421 D s*D T)*hk'
theorem w744411 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (s: Fin 4 → F) (hL0: ∀ i, s i ≠ 0): lam D (existsFrameFlat s) = -lam D s := by
  have h1 := hL0 1
  have h3 := hL0 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem w885802 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (s: Fin 4 → F) (hL0: ∀ i, s i ≠ 0) (hl: lam D s ≠ 0) (h2: (2: F) ≠ 0)
    (k: F) (hk: k*(1+w563421 D (existsFrameFlat s)) = 1) :
    w281531 D δ (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 0 =
      k*w281531 D δ s 0 - k^2*w563421 D s*w281531 D δ (existsFrameFlat s) 0 +
      k^2*(2*w721339 D δ (existsFrameFlat s)) *
        (D (w563421 D s) / lam D s - k*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s)) +
      (w563421 D s*(δ k+k^2*δ (w563421 D (existsFrameFlat s))) +
        (δ (k*w563421 D s) - k*δ (w563421 D s) - w563421 D s*δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3)+δ (s 2 / s 3) / (s 2 / s 3)) *
          (k^2*(D (w563421 D s) / lam D s) - k^3*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1)+δ (s 1 / s 3) / (s 1 / s 3)) *
          (k^2*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s)+w563421 D (existsFrameFlat s) *
            (k^2*(D (w563421 D s) / lam D s) - k^3*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s))))
                := by
  have h0 := hL0 0
  have h1 := hL0 1
  have h2' := hL0 2
  have h3 := hL0 3
  obtain ⟨-, hL71, hP⟩ := w171779 D s hL0 hl k hk
  have e1: (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113: (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have hL72: lam D (existsFrameFlat s) = -lam D s := w744411 D s hL0
  have hL180: lam D (existsFrameFlat s) ≠ 0 := by rw [hL72]; exact neg_ne_zero.2 hl
  have hh: D (s 3 / s 1) = s 3 / s 1*lam D (existsFrameFlat s) := by
    rw [show lam D (existsFrameFlat s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT: D (s 2 / s 3) = s 2 / s 3*(w563421 D (existsFrameFlat s)*lam D (existsFrameFlat s)) := by
    rw [show w563421 D (existsFrameFlat s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (existsFrameFlat s) from rfl]
    field_simp
  have hj: 2*w721339 D δ (existsFrameFlat s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1)*w563421 D (existsFrameFlat s) := by
    rw [show w721339 D δ (existsFrameFlat s) = (δ (s 2 / s 3)*D (s 3 / s 1) - δ (s 3 / s 1)*D (s 2 / s 3)) /
      (s 2 / s 3*(s 3 / s 1)) / 2 / lam D (existsFrameFlat s) from rfl, hT, hh]
    field_simp
  have hL144: w281531 D δ (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 0 =
      δ (k*w563421 D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k^2*(D (w563421 D s) / lam D s) - k^3*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s)) := by
    simp only [w281531, zero_mul, add_zero]
    rw [mul_div_assoc, hP, hL71, e1, w694113]
  have hya: w281531 D δ (existsFrameFlat s) 0 = δ (w563421 D (existsFrameFlat s)) -
      δ (s 3 / s 1) / (s 3 / s 1)*D (w563421 D (existsFrameFlat s)) / lam D (existsFrameFlat s) := by
    simp only [w281531, zero_mul, add_zero]
    rfl
  have hL141: w281531 D δ s 0 = δ (w563421 D s) -
      δ (s 1 / s 3) / (s 1 / s 3)*D (w563421 D s) / lam D s := by
    simp only [w281531, zero_mul, add_zero]
  rw [hL144, hya, hj, hL141, hL72]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k*(D (w563421 D s) / lam D s) - k^2*w563421 D s*(D (w563421 D (existsFrameFlat s)) / lam D s)))*hk
theorem w652911 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ g⁻¹ / g⁻¹+δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g+δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2: w ((2: ℕ): F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv: ∀ x: F, x ≠ 0 → w (δ x⁻¹ / x⁻¹+δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e: δ x⁻¹ / x⁻¹+δ x / x = δ 1 - (δ 1 - x*δ x⁻¹ - x⁻¹*δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh: g / h ≠ 0 := div_ne_zero hg hh
  have hw: w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5: w ((δ (g / h) - g*δ h⁻¹ - h⁻¹*δ g)*(g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2*w (g / h)*(w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e: δ (g / h) / (g / h) - δ g / g+δ h / h =
      (δ (g / h) - g*δ h⁻¹ - h⁻¹*δ g)*(g / h)⁻¹+(δ h⁻¹ / h⁻¹+δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))
theorem w693494 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    {T k: F} (hT: w T < 1) (hk: k*(1+T) = 1): w (δ k+k^2*δ T) ≤ w 2 := by
  have hL103: w ((2: ℕ): F) = w 2 := by norm_num
  have hL126: w (1+T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk: w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, hL126, mul_one, Valuation.map_one] at this
  have hL57: w (δ 1 - k*δ (1+T) - (1+T)*δ k) ≤ w 2 := by
    have := hδ.mul k (1+T)
    rwa [hk, hwk, hL126, mul_one, mul_one, hL103] at this
  have hL37: w (δ (1+T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, hL103] at this
  have hL106: w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, hL103] at this
    have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key: δ k+k^2*δ T = k*δ 1 - k^2*δ 1 - k^2*(δ (1+T) - δ 1 - δ T) -
      k*(δ 1 - k*δ (1+T) - (1+T)*δ k) := by
    linear_combination (-δ k)*hk
  rw [key]
  have hL104: w (k^2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact hL106
  · rw [Valuation.map_mul, hL104, one_mul]; exact hL106
  · rw [Valuation.map_mul, hL104, one_mul]; exact hL37
  · rw [Valuation.map_mul, hwk, one_mul]; exact hL57
theorem w515525 {a b c e Θ: Γ} (ha: a^4 < Θ^2) (hb: b^4 < Θ^2)
    (he: e ≠ 0) (hc: e^4*Θ^2 ≤ c^4): e*max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (w362121 ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc
theorem w961762 {F: Type} [Field F] (w: Valuation F Γ)
    (Y Y' w243389 k t T w192082 J hL3 q w926895 E2 w209888 w608183: F) (Θ: Γ) (hL12: w 2 ≠ 0)
    (hT: w T < 1) (hk: k*(1+T) = 1) (hL13: w J ≤ 1) (hq: w q ≤ 1)
    (ht: w t^4 < Θ^2) (hQ: w hL3^4 < Θ^2)
    (hY: w 2^4*Θ^2 ≤ w Y^4) (hL63: Θ^2*w w192082^4 ≤ w Y^4)
    (hL57: w w926895 ≤ w 2) (hL37: w E2 ≤ w 2*(w k*w t)) (hL69: w w209888 ≤ w 2)
    (hL73: w w608183 ≤ w 2)
    (hL49: w (Y' - w243389) ≤ w 2*max (w (k*t)) (w (k^2*hL3 - k^3*t*q)))
    (hF: w243389 = k*Y - k^2*t*w192082+k^2*(2*J)*(hL3 - k*t*q) +
      (t*w926895+E2 - w209888*(k^2*hL3 - k^3*t*q) +
        w608183*(k^2*t*q+T*(k^2*hL3 - k^3*t*q)))) :
    w (Y' - Y) < w Y := by
  have hB: w 2*max (w t) (w hL3) < w Y := w515525 ht hQ hL12 hY
  have hL7: w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk: w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have hL68: w t ≤ max (w t) (w hL3) := le_max_left _ _
  have hL67: w hL3 ≤ max (w t) (w hL3) := le_max_right _ _
  have hL98: w (t*q) ≤ max (w t) (w hL3) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) hL68
  have hP: w (k^2*hL3 - k^3*t*q) ≤ max (w t) (w hL3) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact hL67
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact hL98
  have hP2: w (hL3 - k*t*q) ≤ max (w t) (w hL3) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le hL67 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact hL98
  have hle: ∀ x: F, w x ≤ w 2*max (w t) (w hL3) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e: Y' - Y = (Y' - w243389)+((k - 1)*Y - k^2*t*w192082 +
      k^2*(2*J)*(hL3 - k*t*q)+(t*w926895+E2 - w209888*(k^2*hL3 - k^3*t*q) +
        w608183*(k^2*t*q+T*(k^2*hL3 - k^3*t*q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans hL49 (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact hL68
  · have hL149: k - 1 = -(k*T) := by linear_combination hk
    rw [hL149, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact w802642 hT hL7
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya: w w192082 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 hL7
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) hL63
  · apply hle
    have e2: w (k^2*(2*J)*(hL3 - k*t*q)) = w 2*w J*w (hL3 - k*t*q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2*w J*w (hL3 - k*t*q) ≤ w 2*1*max (w t) (w hL3) :=
          mul_le_mul' (mul_le_mul' le_rfl hL13) hP2
      _ = w 2*max (w t) (w hL3) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t*w w926895 ≤ max (w t) (w hL3)*w 2 := mul_le_mul' hL68 hL57
      _ = w 2*max (w t) (w hL3) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at hL37
    exact le_trans hL37 (mul_le_mul' le_rfl hL68)
  · apply hle
    rw [map_mul]; exact mul_le_mul' hL69 hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' hL73 ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact hL98
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP
theorem w128561 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (s: Fin 4 → F) (Θ: Γ) (hL0: ∀ i, s i ≠ 0)
    (hl: lam D s ≠ 0) (h2: (2: F) ≠ 0) (hΘ: Θ ≠ 0)
    (hT: S.finsuppStrictBound (w563421 D (existsFrameFlat s)) < 1) (hL13: S.finsuppStrictBound (w721339 D S.δ0 (existsFrameFlat s)) ≤ 1)
    (hZc: S.finsuppStrictBound (v930430 D (existsFrameFlat s) 1) ≤ 1)
    (htA: S.finsuppStrictBound (w563421 D s)^4 < Θ^2) (hL38: S.finsuppStrictBound (D (w563421 D s) / lam D s)^4 < Θ^2)
    (hY: S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (w281531 D S.δ0 s 0)^4)
    (hL63: Θ^2*S.finsuppStrictBound (w281531 D S.δ0 (existsFrameFlat s) 0)^4 ≤ S.finsuppStrictBound (w281531 D S.δ0 s 0)^4) :
    S.finsuppStrictBound (w281531 D (S.δ d)
        (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 0 - w281531 D S.δ0 s 0) < S.finsuppStrictBound (w281531 D S.δ0 s 0)
        := by
  have hL12: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL79: 1+w563421 D (existsFrameFlat s) ≠ 0 := by
    intro h
    have h' := congrArg S.finsuppStrictBound h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk: (1+w563421 D (existsFrameFlat s))⁻¹*(1+w563421 D (existsFrameFlat s)) = 1 := inv_mul_cancel₀ hL79
  obtain ⟨eL, w368920, hL54⟩ := w171779 D s hL0 hl _ hk
  have hF := w885802 D S.δ0 s hL0 hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl hL79
  have hL49 := w601689 S d (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using hL0 1) (by simpa [Equiv.swap_apply_def] using hL0 2) hl'
  rw [hL54, w368920] at hL49
  have hq: S.finsuppStrictBound (D (w563421 D (existsFrameFlat s)) / lam D s) ≤ 1 := by
    have e: D (w563421 D (existsFrameFlat s)) / lam D s =
        -(v930430 D (existsFrameFlat s) 1 - w563421 D (existsFrameFlat s) - 1*w563421 D (existsFrameFlat s)^2) := by
      simp only [v930430, w361131 D s (hL0 1) (hL0 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have hL57 := w693494 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hT hk
  have hL37 := S.subgroupEquivIdentity.mul (1+w563421 D (existsFrameFlat s))⁻¹ (w563421 D s)
  rw [Nat.cast_ofNat] at hL37
  have h13: s 1 / s 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have h23: s 2 / s 3 ≠ 0 := div_ne_zero (hL0 2) (hL0 3)
  obtain ⟨hL73, -⟩ := w652911 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h13 h23
  obtain ⟨-, hL69⟩ := w652911 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h13 h23
  rw [inv_div] at hL73
  have hL162: s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (hL0 3)]
  rw [hL162] at hL69
  exact w961762 S.finsuppStrictBound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ hL12 hT hk hL13 hq htA hL38 hY hL63
    hL57 hL37 hL69 hL73 hL49 hF
end w615768
theorem w056116 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S: DualNumberInProof 2 K F D) {L Θ: Γ} (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u])
    (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
    (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u)
    (hL2: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 2) = S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3))
    (hlt: S.w d (w859662 S.finsuppStrictBound b 3) < S.w d (w859662 S.finsuppStrictBound b 2))
    (hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  have hsum: ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := w593607 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨hL14, hl, hL161, htA, hL38, hyc⟩ := w505628 hu S hN hL1 hY hb hmax h3
  have hsne: ∀ i, w859662 S.finsuppStrictBound b i ≠ 0 := w501353 S.finsuppStrictBound u b hu.ne hb
  have hL33: w859662 S.finsuppStrictBound b 0+w859662 S.finsuppStrictBound b 1+w859662 S.finsuppStrictBound b 2+w859662 S.finsuppStrictBound b 3 = 0 := by
    have := w532358 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := w003442 S.finsuppStrictBound u b hsum hb h3
  have hL63 := w615768.w614428 D S.finsuppStrictBound S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) hL2
  have hA: maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := w509598 S.finsuppStrictBound u b hb
  have e0: (w859662 S.finsuppStrictBound b ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 0 = w859662 S.finsuppStrictBound b 0 := by simp
      [Equiv.swap_apply_def]
  have e1: (w859662 S.finsuppStrictBound b ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 1 = w859662 S.finsuppStrictBound b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := w859662 S.finsuppStrictBound b with w361782
  have hL16: S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have hL23: S.finsuppStrictBound (s 2+s 3) = S.finsuppStrictBound (s 3) :=
    w615768.w483912 S d (hsne 2) (hsne 3) hL2 hlt
  obtain ⟨-, -, hL4, -, hL34, -, -⟩ := hN
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w503105: S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hL6: Θ < 1 := hL34
  obtain ⟨hx, hT, hL13⟩ := w615768.w029357 D S.finsuppStrictBound S.δ0 s Θ hsne hL16 hL2 hL23 hL14 hL6 w503105
  have hZc: S.finsuppStrictBound (v930430 D (existsFrameFlat s) 1) ≤ 1 :=
    w615768.w989119 D S.finsuppStrictBound s Θ hL33 hsne (w246282 D s hl) (by rw [t0, t1]) hL2 hx
      w503105 (by
        rcases hL161 with h | h
        · left; rw [← h]; exact hL1.1
        · right; rw [← h]; exact hL1.1)
  have hlt' := w615768.w128561 S d s Θ hsne hl hL5 hL4 hT hL13 hZc htA hL38 hyc (hL63 hx)
  have hL39: w281531 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0*s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hL59: w281531 D (S.δ d) (s ∘ (Equiv.swap (2: Fin 4) 3: Perm (Fin 4))) 0 - w281531 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hL59]
  · exact w943752 S d (s 0*s 1) _ _ hx' hL39
      (w425041 ((Valuation.ne_zero_iff _).2 hL59) ((Valuation.ne_zero_iff _).2 hL39)
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt')
theorem w622093 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) {L Θ: Γ}
    (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) (hY: w749538 u S Θ) (hM: ¬ MatrixAlgCondition u S) {b: Fin 4 → F}
    (hb: b ∈ [u, existsFrameFlat u]) (hmax: w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u) (d: S.Dir)
    (h3: ¬ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
  by_cases hs: w859662 (S.w d) b = w859662 S.finsuppStrictBound b
  · exact w317698 hu S hN hL1 hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := w593607 S u b hu.eq hb hu.ne h3 d
    have hL84: ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨hL2, hlt, w221939⟩ := w155926 S b hL84 d h0 h1 hs
    exact w056116 hu S hN hL1 hY hb hmax d h3 hL2 hlt w221939
end w624849
theorem w624849: w940889 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hL1 hY hM b hb hmax
  obtain ⟨i, w802658, w759487⟩ := w624849.w887355 S u hu.ne hM
  have hL171: ∀ d: S.Dir, S.w d (w859662 (S.w d) b 0*w859662 (S.w d) b 1*w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0)^4) =
    S.w d (w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
      (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4) := by
    intro d
    by_cases h3: S.finsuppStrictBound (w859662 S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u
    · by_cases hz: w476996 D S.finsuppStrictBound u = w574720 D S.finsuppStrictBound (w859662 S.finsuppStrictBound b)
      · rcases w624849.w368585 hu S hN hL1 hY hM hb hmax d h3 with hs | ⟨hL2, hlt, hs⟩
        · by_cases hc: (S.w d (w859662 S.finsuppStrictBound b 0) < S.w d (w859662 S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound
            (w859662 S.finsuppStrictBound b 1))
          · by_cases ht: S.finsuppStrictBound (w563421 D (w859662 S.finsuppStrictBound b)) ≤ 1
            · exact w624849.w646127 hu S hN hL1 hY hM hb hmax d h3 hz hs hc ht
            · exact w624849.w824399 hu S hN hL1 hY hM hb hmax d h3 hz hs hc ht
          · exact w624849.w574309 hu S hN hL1 hY hM hb hmax d h3 hz hs hc
        · exact w624849.w026808 hu S hN hL1 hY hM hb hmax d h3 hz hL2 hlt hs
      · exact w624849.w844391 hu S hN hL1 hY hM hb hmax d h3 hz
    · exact w624849.w622093 hu S hN hL1 hY hM hb hmax d h3
  set hL50 := w859662 S.finsuppStrictBound b 0*w859662 S.finsuppStrictBound b 1*w281531 D S.δ0 (w859662 S.finsuppStrictBound b)
    (if S.finsuppStrictBound (w859662 S.finsuppStrictBound b 0) < S.finsuppStrictBound (w859662 S.finsuppStrictBound b 1) then 1 / 7 else 0)^4 with w076856
  have hya: ∀ d, w680947 D (S.w d) (S.δ d) b = S.w d (hL50 / u i^2) := by
    intro d
    rw [map_div₀, map_pow, ← w759487 d, ← w624849.w509598 (S.w d) u b hb, ← hL171 d]
    rfl
  have hL102: w680947 D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (hL50 / u i^2) := by
    rw [map_div₀, map_pow, w802658, ← w624849.w509598 S.finsuppStrictBound u b hb]
    rfl
  have hL5: (2: F) ≠ 0 := by
    have h: algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG: hL50 / u i^2 ≠ 0 := by
    intro h0
    have h1: S.finsuppStrictBound 2^4*Θ^2 ≤ S.finsuppStrictBound (hL50 / u i^2) := by rw [← hL102, hmax]; exact hY.1
    have h2: S.finsuppStrictBound 2^4*Θ^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hL5)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle: ∀ d, S.w d (hL50 / u i^2) ≤ S.finsuppStrictBound (hL50 / u i^2) := by
    intro d
    rw [← hya d, ← hL102, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold w580876
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, w624849.w965760 S hG hle d, ← hL102, hmax]
end Arithmetic.FourTermFunctionFields
end
end

/- P.M22240 · FourTermFunctionFields.MatrixBound -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w880159
section
theorem multiplicativeIff {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a ≤ b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b ≤ primrecSucc
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff
theorem w089301 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a = logLeNatAbs b) (h' : primrecSucc a = primrecSucc b): a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (.inr ⟨h, h'.ge⟩)) ((multiplicativeIff hb ha).2 (.inr ⟨h.symm, h'.le⟩))
theorem w589295 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc
    a) := by
  rw [← not_le, multiplicativeIff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs a) (logLeNatAbs b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega
theorem w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _
theorem valueEqZero_15: logLeNatAbs 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem normRightCongrRight: primrecSucc 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this
theorem w814998 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n h => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w650837 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n h => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w259413 (r: ℝ): ∃ Y: Γ, Y ≠ 0 ∧ logLeNatAbs Y = r ∧ primrecSucc Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)): Multiplicative (ℝ ×ₗ ℤ)): Γ), WithZero.coe_ne_zero, by
      simp [logLeNatAbs], by simp [primrecSucc]⟩
variable {K F: Type} [Field K] [Field F] [Algebra K F]
theorem w749994 (N: ℕ) (L: List F): (univImage N L).Finite := by
  have h: {e: Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N: ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i^e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩
theorem w439672 {N: ℕ} (hN: 0 < N) {L: List F} {a: F} (ha: a ∈ L): a ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual
theorem w467370 {N: ℕ} (hN: 0 < N) {L: List F} {a b: F} (ha: a ∈ L) (hb: b ∈ L) (h0: b
    ≠ 0) :
    a / b ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h: i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]
theorem w411942 (u: Fin 4 → F): (LevelSeven.algebraMapIdentity u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c: Fin 4 × Fin 4 => u c.1+u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]
theorem w009693 (D: Derivation K F F) (δ: F → F) (u: Fin 4 → F) (i: Fin 4): u i ∈ LevelSeven.rangeEqTop
    D δ u := by
  unfold LevelSeven.rangeEqTop
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))
theorem v323729 {D: Derivation K F F} {δ: F → F} {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h: ∀ g ∈ LevelSeven.algebraMapIff D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i: Fin 4): valuationIdentity w u i
        = valuationIdentity v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have w573381: maxCoordinateValuation v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (w467370 (by norm_num) (w009693 D δ u k) (w009693 D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (w439672 (by norm_num) (w009693 D δ u k))).1
  unfold valuationIdentity
  rw [w573381, show maxCoordinateValuation w u = w (u j) from hj, e, e]
variable {D: Derivation K F F}
theorem w283269 {p: ℕ} (S: DualNumberInProof p K F D) (d: S.Dir) {g h: F} (H: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g
    < S.w d h := by
  have hh: h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w589295 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]; exact lt_irrefl _)
theorem w091661 {ι: Type} {f: ι → ℤ} (hf: f.support.Finite) (h0: ∀ i, 0 ≤ f i) (hs: ∑ᶠ
    i, f i ≤ 0)
    (i: ι): f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)
variable {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
theorem w780093 (P: C.V → Prop) (h: ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x: C.V} (hx: P x)
    (y: C.V) :
    P y := by
  have key: ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)
theorem w663540 (val: (Σ x, (C.S x).Dir) → Γ) (b: ℝ → Prop) (hb: ∀ r s, b r → r ≤ s → b s)
    (h1: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d'⟩) =
        logLeNatAbs (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ primrecSucc (val ⟨x, d'⟩)) → ∀ d', primrecSucc (val ⟨x, d'⟩) = 0))
    (h2: ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) -
        l*primrecSucc (val e))
    (h3: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e)) {e0} (n0: val e0 ≠ 0) (hL93: b (logLeNatAbs (val e0))) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A: Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (logLeNatAbs (val ⟨x, d⟩))}
  let m: C.V → ℝ := fun x => if h: x ∈ A then logLeNatAbs (val ⟨x, h.choose⟩) else 0
  have hm: ∀ x d, val ⟨x, d⟩ ≠ 0 → b (logLeNatAbs (val ⟨x, d⟩)) → m x = logLeNatAbs (val ⟨x, d⟩) := fun x d n c => by
    have h: x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, w747348⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, hL93⟩
  rw [hm x0 d0 n1 w747348] at hx
  set M := logLeNatAbs (val ⟨x0, d0⟩)
  have top: ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M ∧ primrecSucc (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have: (primrecSucc (val ⟨x, d'⟩): ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt: M < logLeNatAbs (val e') := by rw [el, (p d').2, c]; nlinarith
      have hL32 := hb _ _ w747348 lt.le
      exact absurd (hm e'.1 e'.2 n' hL32 ▸ hx e'.1 ⟨e'.2, n', hL32⟩) (not_le.2 lt)
    · exact h
  have all := w780093 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ logLeNatAbs (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show primrecSucc (val e) = 0 from o, show logLeNatAbs (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have hL38 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hL38, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; w089301 n n1 c (o.trans
      hL38.symm)⟩
theorem w620796 {e e'} (he: C.Edge e e') {g: F} (hg: g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n: (C.S e.1).w e.2 g ≠ 0): (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧
      logLeNatAbs ((C.S e'.1).w e'.2 g) = logLeNatAbs ((C.S e.1).w e.2 g) - l*primrecSucc ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩
theorem w499819 {u: Fin 4 → F} (s: LevelSeven.SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): LevelSeven.SubMatrixRelEqCases D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  atTopAlgebraMap := have ⟨i, j, h⟩ := s.atTopAlgebraMap; ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w336489 {u: Fin 4 → F} (s: LevelSeven.SubMatrixRelEqCases D u) (hB: LevelSeven.algebraMapIdentity u ⊆ B) (x: C.V): Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.atTopAlgebraMap
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w780093 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x
theorem w971804 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = (w ((∏ i, u i)^2 / u (σ 0))*w E^7)^7 := by
  unfold isUnitIffEval
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end
theorem w763456 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (S: DualNumberInProof 2 K F D) (hS: ¬ MatrixAlgCondition u S) (d: S.Dir)
    (k: Fin 4): S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1: ∀ c: K, S.finsuppStrictBound (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0: S.finsuppStrictBound (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd: S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [multiplicativeIff n0 one_ne_zero] at h
    rw [multiplicativeIff nd one_ne_zero, S.size, S.const, normRightCongrRight]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2: ∀ g, S.finsuppStrictBound g < 1 → S.w d g < 1 := fun g h => by
    simpa using w283269 S d (g := g) (h := 1) (by simpa using h)
  have hle: ∀ m, S.finsuppStrictBound (u m) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun m =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ m)
  have pos: ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold MatrixAlgCondition at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm: S.finsuppStrictBound (u m) = maxCoordinateValuation S.finsuppStrictBound u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1: S.finsuppStrictBound (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1: S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
        have := S.finsuppStrictBound.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt: S.finsuppStrictBound (u m) < S.finsuppStrictBound (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (w283269 S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.finsuppStrictBound (u i)
    have lt: S.finsuppStrictBound (u k) < S.finsuppStrictBound (u i) := by
      have: S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (w283269 S d lt))
theorem w253623 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {B: Set F} (hB: w257818 D u ⊆ B)
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u): ∃ x, MatrixAlgCondition u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem: ∀ (δ: F → F) (m k: Fin 4), u m / u k ∈ v013067 D δ u := fun δ m k =>
    w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u m))
      (List.mem_append_left _ (w009693 D δ u k)) (hu k)
  have conv: ∀ (w: Valuation F Γ) (m k: Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).finsuppStrictBound (u i)
  have top: ∀ x, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := by
    intro x
    refine w780093 C (fun x => (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (w763456 hu _ (hno e.1) e.2 i).1 h
    refine (w763456 hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD: ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((w763456 hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.atTopAlgebraMap
  apply hab
  have e: u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp
theorem w661927 {len: ℝ} {a a' b b' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a)
    (hb: (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len*primrecSucc b) :
    (a*b = 0 ↔ a' * b' = 0) ∧ primrecSucc (a' * b') = -primrecSucc (a*b) ∧
      logLeNatAbs (a' * b') = logLeNatAbs (a*b) - len*primrecSucc (a*b) := by
  by_cases h0: a = 0 ∨ b = 0
  · have hL31: a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1: a*b = 0 := mul_eq_zero.2 h0
    have e2: a' * b' = 0 := mul_eq_zero.2 hL31
    rw [e1, e2]
    simp [primrecSucc, logLeNatAbs]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have hL14: b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' hL14)⟩, ?_, ?_⟩
    · rw [w295601 na' hL14, w295601 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [w309752 na' hL14, w309752 h0.1 h0.2, w295601 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring
theorem w376821 {len: ℝ} {a a' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a) (n: ℕ) :
    (a^n = 0 ↔ a' ^ n = 0) ∧ primrecSucc (a' ^ n) = -primrecSucc (a^n) ∧
      logLeNatAbs (a' ^ n) = logLeNatAbs (a^n) - len*primrecSucc (a^n) := by
  induction n with
  | zero => simp [normRightCongrRight, valueEqZero_15]
  | succ n ih => rw [pow_succ, pow_succ]; exact w661927 ih ha
theorem w289090 {len: ℝ} {a a' b b' : Γ}
    (ha: (a = 0 ↔ a' = 0) ∧ primrecSucc a' = -primrecSucc a ∧ logLeNatAbs a' = logLeNatAbs a - len*primrecSucc a)
    (hb: (b = 0 ↔ b' = 0) ∧ primrecSucc b' = -primrecSucc b ∧ logLeNatAbs b' = logLeNatAbs b - len*primrecSucc b) (nb: b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ primrecSucc (a' / b') = -primrecSucc (a / b) ∧
      logLeNatAbs (a' / b') = logLeNatAbs (a / b) - len*primrecSucc (a / b) := by
  have hL14: b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv: ∀ c: Γ, c ≠ 0 → primrecSucc c⁻¹ = -primrecSucc c ∧ logLeNatAbs c⁻¹ = -logLeNatAbs c := fun c hc => by
    have h1 := w295601 (inv_ne_zero hc) hc
    have h2 := w309752 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, normRightCongrRight] at h1
    rw [inv_mul_cancel₀ hc, valueEqZero_15] at h2
    exact ⟨by linarith, by linarith⟩
  have hi: (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ primrecSucc b'⁻¹ = -primrecSucc b⁻¹ ∧
      logLeNatAbs b'⁻¹ = logLeNatAbs b⁻¹ - len*primrecSucc b⁻¹ := by
    refine ⟨by simp [nb, hL14], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' hL14).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' hL14).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w661927 ha hi
theorem w227388 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (w w' : Valuation F Γ) (δ: F → F)
    (len: ℝ) (H: ∀ g ∈ v013067 D δ u, primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b: Fin 4 → F) (hb: b ∈ [u, existsFrameFlat u]) :
    primrecSucc (w680947 D w' δ b) = -primrecSucc (w680947 D w δ b) ∧
      logLeNatAbs (w680947 D w' δ b) = logLeNatAbs (w680947 D w δ b) - len*primrecSucc (w680947 D w δ b) := by
  have G: ∀ g ∈ v013067 D δ u, (w g = 0 ↔ w' g = 0) ∧ primrecSucc (w' g) = -primrecSucc (w g) ∧
      logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu: ∀ i, u i ∈ v013067 D δ u := fun i =>
    w439672 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
  have hA: ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u j))
      (List.mem_append_left _ (w009693 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB: ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ: Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2*swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hL9: w859662 w (u ∘ ρ) = w859662 w' (u ∘ ρ) := by
    simp only [w859662, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ: Perm (Fin 4), w859662 w (u ∘ ρ) = u ∘ τ := by
    unfold w859662
    split_ifs
    · exact ⟨ρ*swap 0 1*swap 2 3, rfl⟩
    · exact ⟨ρ*swap 0 1*1, rfl⟩
    · exact ⟨ρ*1*swap 2 3, rfl⟩
    · exact ⟨ρ*1*1, rfl⟩
  unfold w680947
  rw [← hL9, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn: maxCoordinateValuation w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : maxCoordinateValuation w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my: ∀ c ∈ ({1 / 7, 0}: Set F), w281531 D δ (u ∘ τ) c ∈ v013067 D δ u := fun c hc => by
    refine w439672 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold w822701
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := w289090 (w661927 (w661927 (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (w376821 gy 4)) (w376821 (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩
theorem w246540 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) {B: Set F}
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) (e e' : Σ x, (C.S x).Dir) (he: C.Edge e e') :
    ∃ len: ℝ, 0 < len ∧ ∀ b ∈ [u, existsFrameFlat u],
      primrecSucc (w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -primrecSucc (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      logLeNatAbs (w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = logLeNatAbs (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len*primrecSucc (w680947 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact w227388 hs _ _ _ len (fun g hg => H g hg) b hb
theorem w444884 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h2, Equiv.swap_apply_def]
theorem w140962 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (R: Subalgebra K F) (w: Valuation F Γ) (δ: F → F)
    (hR: ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ primrecSucc (w g)) (s: Fin 4 → F)
    (hs: ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl: (lam D s)⁻¹ ∈ R): 0 ≤ primrecSucc (w822701 D w δ s) := by
  have hc: ∀ c: K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2: (2: F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2: F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd: ∀ a b: F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hL15: ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom: ∀ i j, subringIdentity D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hL15 i j).1).1 (hL15 i j).2
  have htA: w563421 D s ∈ R := hd _ _ (hom 0 1) hl
  have hL46: w721339 D δ s ∈ R := by
    have a := hL15 0 1
    have b := hL15 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc: ∀ c: F, c ∈ R → w281531 D δ s c ∈ R := fun c hc' => by
    have b := hL15 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) hL46)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold w822701
  rw [show maxCoordinateValuation w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2
theorem w630630 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL4: w938812) (x: C.V) (d: (C.S
        x).Dir)
    (hd: ¬ ∃ e', C.Edge ⟨x, d⟩ e'): ∀ b ∈ [u, existsFrameFlat u], 0 ≤ primrecSucc (w680947 D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = existsFrameFlat u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist: ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [existsFrameFlat]⟩, ⟨3, by simp [existsFrameFlat]⟩, ⟨0, by simp [existsFrameFlat]⟩,
          ⟨1, by simp [existsFrameFlat]⟩]
    have hL9: ∀ i, ∃ k, w859662 ((C.S x).w d) b i = u k := fun i => by
      simp only [w859662, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := hL9 1
    obtain ⟨c, hc⟩ := hL9 3
    have hl: lam D (w859662 ((C.S x).w d) b) = subringIdentity D (u a / u c) := by unfold lam; rw [ha, hc]
    refine w140962 R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := hL9 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := hL4 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold w680947
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [w444884]; exact (h2 _ (by simp)).2.1
theorem w619760 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]
theorem w767266 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (g: F) (a: Fin 4 → F): primrecSucc (S.finsuppStrictBound g / maxCoordinateValuation S.finsuppStrictBound a^2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.finsuppStrictBound (a i)
  unfold maxCoordinateValuation
  rw [hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _
theorem w626061 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F): primrecSucc (w580876 D S.finsuppStrictBound S.δ0 u) = 0 := by
  unfold w580876
  rcases max_choice (w680947 D S.finsuppStrictBound S.δ0 u) (w680947 D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h] <;>
    · unfold w680947 w822701; exact w767266 S _ _
theorem w242383 {a Y: Γ} (ha: a ≠ 0): logLeNatAbs a ≤ logLeNatAbs (max a Y) := by
  have hm: max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (multiplicativeIff ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le
theorem w918959 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {B: Set F} (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u)
    (y z: C.V): (C.S y).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2 := by
  have h2 := w619760 (K := K) (F := F)
  have hc: ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine w780093 C (fun x => (C.S x).finsuppStrictBound 2 = (C.S z).finsuppStrictBound 2) (fun e e' he h => ?_) rfl y
  have hm: (2: F) ∈ v013067 D ((C.S e.1).δ e.2) u := by
    unfold v013067
    exact w439672 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
  have n: (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := w620796 C he hm n
  rw [← h]
  refine w089301 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).hPrimrecSuccEqZero, (C.S _).hPrimrecSuccEqZero])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp
theorem w700041 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL4: w938812) (x: C.V)
    (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u): w749538 u (C.S x) Θ := by
  have h2 := w619760 (K := K) (F := F)
  have hw := w918959 C
  have hΘ: Θ ≠ 0 := (hN x).2.2.1
  have hL99: (C.S x).finsuppStrictBound 2^4*Θ^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have hL63: ∀ y, (C.S y).finsuppStrictBound 2^4*Θ^2 = (C.S x).finsuppStrictBound 2^4*Θ^2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := w253623 hs hB C
  have hL40: (C.S x).finsuppStrictBound 2^4*Θ^2 ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
    (hL63 z).symm.le.trans (((hL5 K F D u hs (C.S z) L Θ (hN z) (hL1 z)).1 hz).trans (hx z))
  have hL7: w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 hL99).trans_le hL40).ne'
  have hL80 := w626061 (C.S x) u
  have key: ∀ y, ∃ Y: Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, existsFrameFlat u],
      logLeNatAbs (max (w680947 D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ logLeNatAbs (w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, hL11, -, hL25, hY⟩ := (hL5 K F D u hs (C.S y) L Θ (hN y) (hL1 y)).2
    refine ⟨Y, hL11, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb: w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b ≤ w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle: max (w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b) Y ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (hL25.le.trans (max_le (hx y) ((hL63 y).le.trans hL40)))
    have hm0: max (w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 hL11).trans_le (le_max_right _ _)).ne'
    rcases (multiplicativeIff hm0 hL7).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨hL40, fun d => ?_⟩
  have hb: ∀ b ∈ [u, existsFrameFlat u],
      w680947 D ((C.S x).w d) ((C.S x).δ d) b ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha: w680947 D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (w242383 (Y := Y) ha).trans (hY d b hb)
    rcases (w589295 hL7 ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [hL80] at ho
    by_cases he: ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', w681963⟩ := he
      obtain ⟨len, hlen, hB'⟩ := w246540 hs C ⟨x, d⟩ e' w681963
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : w680947 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show primrecSucc (0: Γ) = 0 by simp [primrecSucc]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have l2Impl := (w242383 (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr: ((primrecSucc (w680947 D ((C.S x).w d) ((C.S x).δ d) b): ℤ): ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (w630630 hs hu hB C hN hL1 hL4 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (existsFrameFlat u) (by simp))
theorem w552867 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (b: Fin 4 → F): ∃ g, w680947 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (w859662 w b i)
  unfold w680947 w822701
  refine ⟨w859662 w b 0*w859662 w b 1*w281531 D δ (w859662 w b)
    (if w (w859662 w b 0) < w (w859662 w b 1) then 1 / 7 else 0)^4 / w859662 w b j^2, ?_⟩
  rw [map_div₀, map_pow]
  unfold maxCoordinateValuation
  rw [hj]
theorem w297321 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w w' : Valuation F Γ} (δ: F → F) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (hc: ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h: w680947 D w δ b ≠ 0) :
    w680947 D w' δ b ≠ 0 := by
  have hs: w859662 w b = w859662 w' b := by unfold w859662; simp only [hc 1 0, hc 3 2]
  obtain ⟨hL35, e0⟩ : ∃ k, w859662 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨w456038, e1⟩ : ∃ k, w859662 w' b 1 = b k := ⟨_, rfl⟩
  unfold w680947 w822701 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc hL35 w456038] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold maxCoordinateValuation
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb hL35
theorem w823698 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u)
    (hu: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B: Set F} (hB: w257818 D u ⊆ B)
    (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ} (hN: ∀ x, w582286 u (C.S x) L Θ)
    (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4: w938812)
    (e e' : Σ x, (C.S x).Dir) (he: C.Edge e e')
    (hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u)
    (hnm: ¬ MatrixAlgCondition u (C.S e.1)) :
    w580876 D (C.S e'.1).finsuppStrictBound (C.S e'.1).δ0 u = w580876 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u with hM
  have hT := w700041 hs hu hB C hN hL1 hL5 hL4 x hx
  have h2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have w503105: ∀ w: Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ: Θ ≠ 0 := (hN x).2.2.1
  have hL27: (C.S x).finsuppStrictBound 2^4*Θ^2 ≤ M := hT.1
  have hL7: M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (w503105 _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ hL27) zero_le')
  have hL23: ∀ z: C.V, ∀ b, primrecSucc (w680947 D (C.S z).finsuppStrictBound (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := w552867 D (C.S z).finsuppStrictBound (C.S z).δ0 b
    rw [hg]
    exact (C.S z).hPrimrecSuccEqZero g
  obtain ⟨b, hL19, hb⟩ : ∃ b ∈ [u, existsFrameFlat u], w680947 D (C.S x).finsuppStrictBound (C.S x).δ0 b = M := by
    rcases max_choice (w680947 D (C.S x).finsuppStrictBound (C.S x).δ0 u) (w680947 D (C.S x).finsuppStrictBound (C.S x).δ0 (existsFrameFlat u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, w580876]; exact h.symm⟩
    · exact ⟨existsFrameFlat u, by simp, by simp only [hM, w580876]; exact h.symm⟩
  have hMod: primrecSucc M = 0 := hb ▸ hL23 x b
  have hL42 := hL13 K F D u hs (C.S x) L Θ (hN x) (hL1 x) hT hnm b hL19 hb d
  obtain ⟨len, -, hBe⟩ := w246540 hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨hL18, hL16⟩ := hBe b hL19
  dsimp only at hL18 hL16
  rw [hL42, hMod] at hL18 hL16
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hL18 hL16
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have hL50: (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu: ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL19
    rcases hL19 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hL21: ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem: ∀ i j, b j / b i ∈ v013067 D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u k'))
      (List.mem_append_left _ (w009693 D _ u k)) (hs.ne k)
  have hcmp: ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hL21 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hL21 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : w680947 D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← hL50]
    exact w297321 D _ hL21 hcmp (hL42 ▸ hL7)
  have hL82: (C.S y).finsuppStrictBound 2 = (C.S x).finsuppStrictBound 2 := by
    have hL92: (2: F) ∈ v013067 D ((C.S x).δ d) u :=
      w439672 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.rangeEqTop; simp))
    obtain ⟨-, w667311, -⟩ := hg 2 hL92
    dsimp only at w667311
    have hc: ∀ z (w396367: (C.S z).Dir), primrecSucc ((C.S z).w w396367 2) = 0 := fun z w396367 => by
      have := (C.S z).const w396367 2
      rwa [map_ofNat] at this
    rw [hc] at w667311
    simp only [Int.cast_zero, mul_zero, sub_zero] at w667311
    apply w089301 (w503105 _) (w503105 _)
    · rw [← (C.S y).size d' 2, w667311, (C.S x).size d 2]
    · rw [(C.S y).hPrimrecSuccEqZero, (C.S x).hPrimrecSuccEqZero]
  obtain ⟨-, Y, hL11, w691647, hL25, w427586⟩ := hL5 K F D u hs (C.S y) L Θ (hN y) (hL1 y)
  have hL24: Y < M := lt_of_lt_of_le hL25 (max_le (hx y) (by rw [hL82]; exact hL27))
  have hL44: logLeNatAbs Y < logLeNatAbs M := by
    rcases (w589295 hL11 hL7).1 hL24 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, w691647] at h
      exact absurd h (lt_irrefl _)
  have hL97: max (w680947 D ((C.S y).w d') ((C.S y).δ d') b) Y =
      w680947 D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((w589295 hL11 hne').2 (.inl (hL16 ▸ hL44))).le
  have hy := w427586 d' b hL19
  rw [hL97, hL16] at hy
  have hy0: Y < w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b := by
    rcases lt_or_ge Y (w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq: w680947 D (C.S y).finsuppStrictBound (C.S y).δ0 b = M :=
    w089301 (zero_le'.trans_lt hy0).ne' hL7 hy.symm (by rw [hL23, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL19
  rcases hL19 with h | h <;> rw [h] <;> unfold w580876
  exacts [le_max_left _ _, le_max_right _ _]
theorem w802862 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hu: w985607 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B: Set F} (hB: w257818 D u ⊆ B) (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) {L Θ: Γ}
    (hN: ∀ x, w582286 u (C.S x) L Θ) (hL1: ∀ x, w526652 u (C.S x) Θ) (hL5: w731940) (hL13: w940889) (hL4 :
        w938812) :
    ∃ x, MatrixAlgCondition u (C.S x) ∧ ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S x).finsuppStrictBound (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ: Set C.V)
    (fun y => w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra hL0
  simp only [not_exists, not_and, not_forall, not_le] at hL0
  have step: ∀ e e', C.Edge e e' →
      w580876 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u = w580876 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u →
      w580876 D (C.S e'.1).finsuppStrictBound (C.S e'.1).δ0 u = w580876 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u := by
    intro e e' he h
    have hx: ∀ y, w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u ≤ w580876 D (C.S e.1).finsuppStrictBound (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm: ¬ MatrixAlgCondition u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := hL0 _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [w823698 hs hu hB C hN hL1 hL5 hL13 hL4 e e' he hx hnm, h]
  obtain ⟨hL77, hm⟩ := w253623 hs hB C
  have hL26 := w780093 C (fun y => w580876 D (C.S y).finsuppStrictBound (C.S y).δ0 u =
    w580876 D (C.S x0).finsuppStrictBound (C.S x0).δ0 u) step rfl hL77
  obtain ⟨y, hy⟩ := hL0 hL77 hm
  exact absurd (hL26 ▸ hx0 y trivial) (not_le.2 hy)
theorem w522311 {F: Type} {u b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (i: Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]
theorem w337157 {F: Type} [Field F] {u b: Fin 4 → F} (hsum: ∑ i, u i = 0)
    (hb: b ∈ [u, existsFrameFlat u]) (w: Valuation F Γ) :
    w (b 0+b 1) = w (u 0+u 1) ∧ w (b 2+b 3) = w (u 0+u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e: w (u 2+u 3) = w (u 0+u 1) := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩
theorem w508688 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F) (N: Γ)
    (hle: ∀ i, w (a i) ≤ N) (hex: ∃ i, w (a i) = N) (hL3: w (a 0+a 1) < N)
    (h23: w (a 2+a 3) < N) (h: w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0: w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd hL3 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd hL3 (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
theorem w467989 {F: Type} [Field F] (w: Valuation F Γ) {u b: Fin 4 → F}
    (hsum: ∑ i, u i = 0) (hb: b ∈ [u, existsFrameFlat u]) (hL3: w (u 0+u 1) < maxCoordinateValuation w u)
    (h: w (b 0) < maxCoordinateValuation w u ∨ w (b 1) < maxCoordinateValuation w u) :
    w (b 0) < maxCoordinateValuation w u ∧ w (b 1) < maxCoordinateValuation w u ∧ w (b 2) = maxCoordinateValuation w u ∧ w (b 3) = maxCoordinateValuation w u := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨hL88, w959590⟩ := w337157 hsum hb w
  obtain ⟨k, hk⟩ := (w522311 hb j).2
  exact w508688 w b _
    (fun i => by obtain ⟨l, hl⟩ := (w522311 hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [hL88]; exact hL3) (by rw [w959590]; exact hL3) h
theorem w943678 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (hL3: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (h: (S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u) ∨
      (S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u)): ¬ MatrixAlgCondition u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]; exact hL3
  have hL112: S.finsuppStrictBound (u 1+u 0) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact hL3
  have h32: S.finsuppStrictBound (u 3+u 2) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h23
  have hL0: ∀ k, u k ≠ 0 := hs.ne
  have pos: 0 < S.finsuppStrictBound (u i) := zero_lt_iff.2 ((map_ne_zero S.finsuppStrictBound).2 (hL0 i))
  have no: S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => (ne_of_lt c) hi
  have c0: S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1: j = i → False := fun c => hj 1 (by
    rw [c, div_self (hL0 i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2: S.finsuppStrictBound (u j+u i) < maxCoordinateValuation S.finsuppStrictBound u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (hL0 i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨hL75, l1⟩ | ⟨l2Impl, expLeNorm⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no hL75
        | exact no l1
        | exact c0 hL75
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no l2Impl
        | exact no expLeNorm
        | exact c0 l2Impl
        | exact c0 expLeNorm
        | exact c2 hL3
        | exact c2 hL112
theorem w871859 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (hL3: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (hM: MatrixAlgCondition u S) (k: Fin 4): S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hu: u ∈ [u, existsFrameFlat u] := List.mem_cons_self ..
  have ha: existsFrameFlat u ∈ [u, existsFrameFlat u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply w943678 hs S hL3 _ hM
  fin_cases k
  · have r := w467989 S.finsuppStrictBound hs.eq hu hL3 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := w467989 S.finsuppStrictBound hs.eq hu hL3 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := w467989 S.finsuppStrictBound hs.eq ha hL3 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := w467989 S.finsuppStrictBound hs.eq ha hL3 (.inr lt); exact .inr ⟨r.1, r.2.1⟩
theorem w356980 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (hL3: S.finsuppStrictBound (u 0+u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (hlt: S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 3)) :
    ¬ MatrixAlgCondition u S ∧ S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
  have hL111: S.finsuppStrictBound (b 3) ≤ maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨l, hl⟩ := (w522311 hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ l)
  obtain ⟨w575353, r1, r2, w080042⟩ :=
    w467989 S.finsuppStrictBound hs.eq hb hL3 (.inr (lt_of_lt_of_le hlt hL111))
  refine ⟨w943678 hs S hL3 ?_, r2.trans w080042.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨w575353, r1⟩
  · rw [List.mem_singleton.1 h] at w575353 r1; exact .inr ⟨w575353, r1⟩
theorem w125480 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (δ: F → F) (a: Fin 4 → F): primrecSucc (w822701 D S.finsuppStrictBound δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.finsuppStrictBound (a i)
  unfold w822701
  rw [show maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) from hk, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _
theorem w137045 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (δ: F → F) (u: Fin 4 → F): primrecSucc (w580876 D S.finsuppStrictBound δ u) = 0 := by
  unfold w580876 w680947
  rcases max_choice (w822701 D S.finsuppStrictBound δ (w859662 S.finsuppStrictBound u)) (w822701 D S.finsuppStrictBound δ (w859662 S.finsuppStrictBound (existsFrameFlat u))) with h | h <;>
    rw [h] <;> exact w125480 S δ _
theorem w161177 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) (δ: F → F) {u b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) :
    w680947 D w δ b ≤ w580876 D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _
theorem w817716 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 = S.finsuppStrictBound 2 := by
  have h2: (2: F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have hL0: (2: F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine w089301 ((map_ne_zero _).2 hL0) ((map_ne_zero _).2 hL0) (S.size d 2) ?_
  rw [S.hPrimrecSuccEqZero, h2]; exact S.const d 2
theorem w870627 {F: Type} [Field F] (w: Valuation F Γ) {a c: F} (ha: a ≠ 0)
    (hc: c ≠ 0): primrecSucc (w (a / c)) = primrecSucc (w a) - primrecSucc (w c) := by
  have h := w295601 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega
theorem w850165 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (k l: Fin 4): u k / u l ∈ v013067 D δ u :=
  w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u k))
    (List.mem_append_left _ (w009693 D δ u l)) (hu l)
theorem w899962 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {B: Set F} (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u) (hu: ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he: C.Edge e e') (k l: Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (w850165 D _ hu l k)).2.2
  have p: ∀ v: Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]
theorem w704475 {F: Type} [Field F] (w w' : Valuation F Γ) (b: Fin 4 → F)
    (h: ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))): w859662 w b = w859662 w' b := by
  unfold w859662; simp only [h 1 0, h 3 2]
theorem w116604 {F: Type} [Field F] (w: Valuation F Γ) (b: Fin 4 → F) :
    w859662 w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    w859662 w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    w859662 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def]
theorem w288146 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  funext i
  by_cases h1: w (u 1) < w (u 0) <;> by_cases h2: w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, existsFrameFlat, h1, h2, Equiv.swap_apply_def]
theorem w811713 (K: Type) {F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  rw [show (2: F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
theorem w891335 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {B: Set F} (C: ValuationEvalCondition D B fun δ _ => v013067 D δ u)
    {e e' : Σ x, (C.S x).Dir} (he: C.Edge e e'): (C.S e'.1).finsuppStrictBound 2 = (C.S e.1).finsuppStrictBound 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (w439672 (by norm_num) (List.mem_append_left _
      (by unfold LevelSeven.rangeEqTop; simp)))).2.1
  have o: ∀ (S: DualNumberInProof 2 K F D) d, primrecSucc (S.w d 2) = 0 := fun S d => by
    rw [w817716]; exact S.hPrimrecSuccEqZero 2
  have n: ∀ (S: DualNumberInProof 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (w811713 K)
  rw [← w817716 (C.S e'.1) e'.2, ← w817716 (C.S e.1) e.2]
  exact w089301 (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])
theorem w580226 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w w' : Valuation F Γ) (δ: F → F) {u b: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (hL22: ∀ i, ∃ k, b i = u k) (hcmp: ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h: w680947 D w δ b ≠ 0): w680947 D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := hL22 i; obtain ⟨l, hl⟩ := hL22 j; rw [hk, hl]; exact hcmp k l
  have hL56: ∀ i, ∃ k, w859662 w' b i = u k := fun i => by unfold w859662; exact hL22 _
  have ha' : ∀ i j, (w (w859662 w' b i) < w (w859662 w' b j) ↔ w' (w859662 w' b i) < w' (w859662 w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := hL56 i; obtain ⟨l, hl⟩ := hL56 j; rw [hk, hl]; exact hcmp k l
  have ha0: ∀ i, w859662 w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := hL56 i; rw [hk]; exact hu k
  unfold w680947 w822701 at h ⊢
  rw [w704475 w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (w859662 w' b i)) (Finset.mem_univ 0))).ne'
theorem w291184 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u) (hL5: w731940) {L Θ :
        Γ}
    (S: DualNumberInProof 2 K F D) (hN: w582286 u S L Θ) (hL1: w526652 u S Θ) {M: Γ} (hL7: M ≠ 0)
    (hMod: primrecSucc M = 0) (hL27: S.finsuppStrictBound 2^4*Θ^2 ≤ M) (hL30: w580876 D S.finsuppStrictBound S.δ0 u ≤ M)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (d: S.Dir) (hd: w680947 D (S.w d) (S.δ d) b = M) :
    w680947 D S.finsuppStrictBound S.δ0 b = M := by
  obtain ⟨-, Y, hL11, w691647, hL25, w427586⟩ := hL5 K F D u hs S L Θ hN hL1
  have hL24: Y < M := lt_of_lt_of_le hL25 (max_le hL30 hL27)
  have hL44: logLeNatAbs Y < logLeNatAbs M := by
    rcases (w589295 hL11 hL7).1 hL24 with h | h
    · exact h
    · rw [hMod, w691647] at h; exact absurd h.2 (lt_irrefl _)
  have e := w427586 d b hb
  rw [hd, max_eq_left hL24.le] at e
  have hz: primrecSucc (w680947 D S.finsuppStrictBound S.δ0 b) = 0 := w125480 S S.δ0 _
  rcases le_or_gt (w680947 D S.finsuppStrictBound S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact w089301 (lt_of_le_of_lt zero_le c).ne' hL7 e.symm (by rw [hz, hMod])
theorem w794730 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hs: LevelSeven.SubMatrixRelEqCases D u)
    (hu: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ: Γ} (hL4: w938812) (S: DualNumberInProof 2 K F D)
    (hN: w582286 u S L Θ) (d: S.Dir) (q: F → F) (hL17: ValuationPlaceCondition S q (v013067 D (S.δ d) u) d)
    {b: Fin 4 → F} (hb: b ∈ [u, existsFrameFlat u]) (hpos: 0 < primrecSucc (S.w d (b 1 / b 3)))
    (hlg: logLeNatAbs (S.w d (b 2)) = logLeNatAbs (S.w d (b 3))) :
    primrecSucc (S.w d (w859662 (S.w d) b 0 / w859662 (S.w d) b 1)) ≠ 0 := by
  have hL2: ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (w522311 hb i).1; rw [hk]; exact hs.ne k
  have hmem: w859662 (S.w d) b ∈ [w859662 (S.w d) u, existsFrameFlat (w859662 (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, w288146]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((hL4 K F D u hs S L Θ hN hu d q hL17) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := w116604 (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have hL86: primrecSucc (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ primrecSucc (S.w d (b 3)) := by
    split_ifs with h
    · rcases (w589295 ((map_ne_zero _).2 (hL2 3)) ((map_ne_zero _).2 (hL2 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have hL43: (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact hL2 _
  generalize hc3: (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = w915672 at h13 hL86 hL43
  rw [w870627 _ (hL2 1) (hL2 3)] at hpos
  by_cases hL3: S.w d (b 1) < S.w d (b 0)
  · rw [if_pos hL3, if_pos hL3, w870627 _ (hL2 1) (hL2 0)]
    rw [if_pos hL3, w870627 _ (hL2 0) hL43] at h13
    omega
  · rw [if_neg hL3, w870627 _ (hL2 1) hL43] at h13
    omega
end w880159
end Arithmetic.FourTermFunctionFields
end
end
end
