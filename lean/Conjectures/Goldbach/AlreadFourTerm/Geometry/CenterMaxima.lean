import Conjectures.Goldbach.AlreadFourTerm.Geometry.CenterOrders3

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
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w526036
theorem w286140 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (M a: Γ)
    (h0: w (u 0) ≤ M) (h1: w (u 1) ≤ M) (hL44: M < a) (h2: w (u 2) = a) (h3: w (u 3) = a)
    (hL1: w (u 0+u 1) = M) (h23: w (u 2+u 3) = M) (i j k: Fin 4) (hij: i ≠ j)
    (hki: k ≠ i) (hkj: k ≠ j): ¬ (w (u i+u j) < w (u j) ∧ w (u i+u j) < w (u k)) := by
  have m: ∀ p r, w (u p) < a → w (u r) = a → w (u p+u r) = a ∧ w (u r+u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have hL77: w (u 1+u 0) = M := by rw [add_comm]; exact hL1
  have h32: w (u 3+u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨hL262, w739633⟩ := m 0 2 (lt_of_le_of_lt h0 hL44) h2
  obtain ⟨hL259, w687945⟩ := m 0 3 (lt_of_le_of_lt h0 hL44) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 hL44) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 hL44) h3
  rintro ⟨hA, hB⟩
  have hc: ∀ n: Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order
theorem w352220 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) (hV: max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u)
    (hbe: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u) (hL6: smallerPairValuationRatio w u < 1) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) :
    False := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL7: (2: F) ≠ 0 := two_ne_zero
  have hL0 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos: ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hL0 i)
  obtain ⟨a, w437290⟩ : ∃ a, maxCoordinateValuation w u = a := ⟨_, rfl⟩
  rw [w437290] at hV hbe
  have hL104: w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have hL138: w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle: ∀ i, w (u i) ≤ a := fun i =>
    w437290 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb: w (u 0+u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have hL13: w (u 2+u 3) = w (u 0+u 1) := by
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hsum, Valuation.map_neg]
  have hL260: w (u 2+u 3) < a := hL13 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans w437290
  have hL64: ∀ n: Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23: w (u 2) = a ∧ w (u 3) = a := by
    rcases hL64 k with rfl | rfl | rfl | rfl
    · exact absurd hk' hL104.ne
    · exact absurd hk' hL138.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2+u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2+u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨hL9, h3a⟩ := h23
  have ha: 0 < a := hL9 ▸ hpos 2
  have hsa: smallerPairValuationRatio w u*a = max (w (u 0)) (w (u 1)) := by
    unfold smallerPairValuationRatio
    rw [w437290, div_mul_cancel₀ _ ha.ne', hL9, h3a, max_self]
    exact min_eq_left hV.le
  set s := smallerPairValuationRatio w u with w361782
  have hL57: w (u 0) ≤ s*a := hsa ▸ le_max_left _ _
  have hL72: w (u 1) ≤ s*a := hsa ▸ le_max_right _ _
  have hs0: 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have hL44: s*a < a := mul_lt_of_lt_one_left ha hL6
  have hL20 := hS K F D u hu w δ q h2 hδ hq
  have hL12: dEqAdd D w δ u = maxNonnegative_2 D w δ u := hL20.2.2 hnn
  set E := maxWronskianRatio D w u with w426862
  set N := pairedWronskianRatio D w u with w070265
  set X := E*N with w660390
  have hL88: 0 < X := zero_lt_iff.2 fun h => hL20.1 (by rw [hR, h]; simp)
  have hE: 0 < E := lt_of_le_of_lt zero_le hnn
  have hL25: (s*E)^2 ≤ X := by
    have h1: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*E^2 / s^5)^7 ≤ dEqAdd D w δ u := by
      rw [hL12]; unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
    have e: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*E^2 / s^5)^7 = ((s*E)^2)^7 := by
      rw [hbe, w437290]
      field_simp
    rw [e, hR] at h1
    exact w591319 h1
  have hjs: maxNonnegative D w δ u^2 ≤ X := by
    have h1: maxNonnegative D w δ u^14 ≤ dEqAdd D w δ u := by
      rw [hL12]; unfold maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
    rw [show maxNonnegative D w δ u^14 = (maxNonnegative D w δ u^2)^7 by rw [← pow_mul], hR] at h1
    exact w591319 h1
  have hpp: ∀ i j, pp D w u i j = w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 / a^2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, w437290]
  have hL52: ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hL177: E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set w886707 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have hL135: pp D w u 0 1 ≤ w886707 := le_max_of_le_left (le_max_left _ _)
    have hL79: pp D w u 2 3 ≤ w886707 := le_max_of_le_left (le_max_right _ _)
    have hL96: pp D w u 0 3 ≤ w886707 := le_max_of_le_right (le_max_left _ _)
    have hL99: pp D w u 1 3 ≤ w886707 := le_max_of_le_right (le_max_right _ _)
    have hL136: pp D w u 0 2 ≤ w886707 :=
      (w239102 D w u hL0 a w437290 hL9 h3a 0 (hle 0)).trans (max_le hL96 hL79)
    have hL153: pp D w u 1 2 ≤ w886707 :=
      (w239102 D w u hL0 a w437290 hL9 h3a 1 (hle 1)).trans (max_le hL99 hL79)
    have hsy: ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      w420150 D w u i j (hL0 i) (hL0 j)
    have hL212: ∀ i, pp D w u i i ≤ w886707 := fun i =>
      (w458539 D w u i (hL0 i)).le.trans zero_le
    have hL167: E ≤ w886707 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ w886707
      rcases hL64 i with rfl | rfl | rfl | rfl <;> rcases hL64 j with rfl | rfl | rfl | rfl <;>
        first
          | exact hL212 _
          | exact hL135
          | exact hL79
          | exact hL96
          | exact hL99
          | exact hL136
          | exact hL153
          | exact (hsy _ _).trans_le hL135
          | exact (hsy _ _).trans_le hL79
          | exact (hsy _ _).trans_le hL96
          | exact (hsy _ _).trans_le hL99
          | exact (hsy _ _).trans_le hL136
          | exact (hsy _ _).trans_le hL153
    exact (le_max_iff.1 hL167).resolve_left (not_le.2 hnn)
  have hsN: s^2*E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E*(s^2*E) = (s*E)^2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact hL25
  have w759487 := w857912 D u hL0 hsum
  have hL152: pp D w u 2 3 ≤ pp D w u 0 1 := by
    have hL36: pp D w u 2 3 = w (subringIdentity D (u 2 / u 3))^7 := by
      rw [hpp, hL9, h3a]; field_simp
    have hL147: w (u 2*subringIdentity D (u 2 / u 3)) = a*w (subringIdentity D (u 2 / u 3)) := by rw [map_mul, hL9]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi: w (u 1) = s*a := by rw [hsa, max_eq_right hl]
      refine w225700 ha hs0 hL6 hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (hL52 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) hL36 rfl hsN
      rw [← hL147, w759487.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi: w (u 0) = s*a := by rw [hsa, max_eq_left hl]
      refine w225700 ha hs0 hL6 hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (hL52 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) hL36 rfl hsN
      rw [← hL147, w759487.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have hL76: N = pp D w u 0 1 := max_eq_left hL152
  have hL228: 0 < pp D w u 0 1 := by
    rw [← hL76]; exact zero_lt_iff.2 fun h => hL88.ne' (by rw [w660390, h, mul_zero])
  have hL145: w (subringIdentity D (u 2 / u 3)) < w (subringIdentity D (u 0 / u 1)) := by
    have hL36: pp D w u 2 3 = w (subringIdentity D (u 2 / u 3))^7 := by rw [hpp, hL9, h3a]; field_simp
    have hL146: 0 < w (subringIdentity D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => hL228.ne' (by rw [hpp, h]; simp)
    have hL241: pp D w u 0 1 ≤ s^2*w (subringIdentity D (u 0 / u 1))^7 := by
      have e: pp D w u 0 1 = (w (u 0) / a)*(w (u 1) / a)*w (subringIdentity D (u 0 / u 1))^7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 hL57) ((div_le_iff₀ ha).2 hL72)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← hL36]
    exact lt_of_le_of_lt (hL152.trans hL241)
      (mul_lt_of_lt_one_left (pow_pos hL146 7) (pow_lt_one₀ zero_le hL6 (by norm_num)))
  have hL5 := w038090 D hδ hL7 (div_ne_zero (hL0 1) (hL0 3)) (div_ne_zero (hL0 0) (hL0 3))
  rw [one_div_div, div_div_div_cancel_right₀ (hL0 3)] at hL5
  have hL54: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) := by
    rw [show jjImpl D δ (u 1 / u 3) (u 0 / u 3) = (jjImpl D δ (u 3 / u 1) (u 0 / u 1) +
      jjImpl D δ (u 1 / u 3) (u 0 / u 3)) - jjImpl D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right hL5) (le_max_left _ _))
  have hL89: maxNonnegative D w δ u = w (u 0)*w (u 1)*w (jjImpl D δ (u 3 / u 1) (u 0 / u 1))^7 / a^2 := by
    unfold maxNonnegative
    rw [if_neg hN, if_neg (by rw [w437290]; exact hL104.ne)]
    unfold matrixIdentityEqToP existsFrameFlat
    have hnA: maxCoordinateValuation w ![u 2, u 3, u 0, u 1] = a := w412530 w _ a
      (fun i => by rcases hL64 i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [hL9])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, hL9, h3a]
    field_simp
  have hK: (w (u 0)*w (u 1)*w (jjImpl D δ (u 1 / u 3) (u 0 / u 3))^7 / a^2)^2 ≤ X := by
    have mono: ∀ t, w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0)*w (u 1)*w (jjImpl D δ (u 1 / u 3) (u 0 / u 3))^7 / a^2 ≤
          w (u 0)*w (u 1)*t^7 / a^2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) with hm | hm <;> rw [hm] at hL54
    · exact (pow_le_pow_left₀ zero_le ((mono _ hL54).trans_eq hL89.symm) 2).trans hjs
    · rcases max_choice (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at hL54
      · refine (pow_le_pow_left₀ zero_le ((mono _ hL54).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← hL76, pow_two, w660390]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ hL54).trans ?_) 2).trans hL25
        have e: w (u 0)*w (u 1)*w (subringIdentity D (u 1 / u 3))^7 / a^2 =
            (w (u 0) / a)*pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 hL57) (hL52 1 3)
  have hL151: pp D w u 0 3 = w (u 0)*a*w (subringIdentity D (u 0 / u 3))^7 / a^2 := by rw [hpp, h3a]
  have hL155: pp D w u 1 3 = w (u 1)*a*w (subringIdentity D (u 1 / u 3))^7 / a^2 := by rw [hpp, h3a]
  have hL68: (s*(w (u 0)*a*w (subringIdentity D (u 0 / u 3))^7 / a^2))^2 ≤ X := by
    rw [← hL151]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hL52 0 3)) 2).trans hL25
  have hL73: (s*(w (u 1)*a*w (subringIdentity D (u 1 / u 3))^7 / a^2))^2 ≤ X := by
    rw [← hL155]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hL52 1 3)) 2).trans hL25
  have hL123: ∀ (σ: Perm (Fin 4)) (i: Fin 3), ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ i hL130
    have hg: Function.Injective (fun n => σ (Equiv.swap (1: Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact w286140 w u (s*a) a hL57 hL72 hL44 hL9 h3a hbe (hL13.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨hL130.2.1, hL130.2.2⟩
  rcases le_max_iff.1 hL177 with w303042 | w303042
  ·
    set v := u ∘ ⇑(Equiv.swap (0: Fin 4) 1) with w624778
    have hL4: v 0 = u 1 := by simp [w624778]
    have hv1: v 1 = u 0 := by simp [w624778]
    have hL17: v 2 = u 2 := by simp [w624778, Equiv.swap_apply_of_ne_of_ne]
    have hL3: v 3 = u 3 := by simp [w624778, Equiv.swap_apply_of_ne_of_ne]
    have hL133: w (subringIdentity D (u 1 / u 0)) = w (subringIdentity D (u 0 / u 1)) := by
      rw [w678539 D (hL0 1) (hL0 0), w678539 D (hL0 0) (hL0 1),
        ← Valuation.map_neg, neg_sub]
    have hL196: X ≤ (w (u 0)*a*w (subringIdentity D (u 0 / u 3))^7 / a^2) *
        (w (u 1)*w (u 0)*w (subringIdentity D (u 0 / u 1))^7 / a^2) := by
      rw [← hL151, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← hL76, w660390]
      exact mul_le_mul' w303042 le_rfl
    have hL37 := w633866 D w δ q v (fun i => hL0 _) hL7 hδ hq a s X ha
      (by rw [hL17]; exact hL9) (by rw [hL3]; exact h3a) (by rw [hL4]; exact hL72)
      (by rw [hv1]; exact hL57) hL6 hL88
      (by rw [hL4, hv1, hL3, w997818 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [hL4, hL3]; exact hL73) (by rw [hv1, hL3]; exact hL68)
      (by rw [hL4, hv1, hL3, hL133]; exact hL196) (by rw [hL4, hv1, hL17, hL3, hL133]; exact hL145)
    have hnA: maxCoordinateValuation w v = a := w412530 w v a (fun i => hle _) 2 (by rw [hL17]; exact hL9)
    have hIs: GamEquivCondition D w δ q v (v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2 +
        subringIdentity D (v 1 / v 3)*gam D v / v 2) :=
      Or.inr ⟨fun i => hL123 _ i, Or.inr ⟨by rw [hnA, hL4]; exact hL138, by rw [hnA, hL17]; exact hL9,
        by rw [hnA, hL3]; exact h3a, rfl⟩⟩
    have hL2 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at hL2
    exact absurd (lt_of_le_of_lt hL37 hL2) (lt_irrefl _)
  ·
    have hL218: X ≤ (w (u 1)*a*w (subringIdentity D (u 1 / u 3))^7 / a^2) *
        (w (u 0)*w (u 1)*w (subringIdentity D (u 0 / u 1))^7 / a^2) := by
      rw [← hL155, ← hpp 0 1, ← hL76, w660390]
      exact mul_le_mul' w303042 le_rfl
    have hL37 := w633866 D w δ q u hL0 hL7 hδ hq a s X ha hL9 h3a hL57 hL72 hL6 hL88 hK hL68
      hL73 hL218 hL145
    have hIs: GamEquivCondition D w δ q u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2 +
        subringIdentity D (u 1 / u 3)*gam D u / u 2) :=
      Or.inr ⟨fun i => hL123 1 i, Or.inr ⟨by rw [w437290]; exact hL104, by rw [w437290]; exact hL9,
        by rw [w437290]; exact h3a, rfl⟩⟩
    have hL2: isUnitIffEval w u _ < dEqAdd D w δ u := hL 1 _ hIs
    rw [hR] at hL2
    exact absurd (lt_of_le_of_lt hL37 hL2) (lt_irrefl _)
theorem w257908 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (τ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ τ) ≤ maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
theorem w819210 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (τ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  refine le_antisymm (w257908 w u τ) ?_
  have h := w257908 w (u ∘ τ) τ.symm
  have e: (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h
theorem w162803 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [w819210 w u τ]
  rfl
theorem w131904 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ τ) ≤ maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  rw [w162803 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))
theorem w563168 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ τ) = maxWronskianRatio D w u := by
  refine le_antisymm (w131904 D w u τ) ?_
  have h := w131904 D w (u ∘ τ) τ.symm
  have e: (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h
theorem w254508 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (τ: Perm (Fin 4)) (hu: SubMatrixRelEqCases D u): SubMatrixRelEqCases D (u ∘ τ) := by
  obtain ⟨heq, hL0, hoff, w495259⟩ := hu
  refine ⟨?_, fun i => hL0 _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := w495259
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩
theorem w450310 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (τ: Perm (Fin 4))
    (hR: dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u) (hL: SubmoduleCondition D w δ q u): SubmoduleCondition D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ*σ) E hE
theorem w712896 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) (hV: max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u)
    (hbe: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u) (hL6: smallerPairValuationRatio w u < 1) (hR: dEqAdd D w δ u = (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7) :
    False := by
  obtain ⟨τ, e0, e1, e2, w694113⟩ : ∃ τ: Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2*Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0: (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1: (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2: (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have hL80: (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, w694113]
  have hu' := w254508 D u τ hu
  have hL121: dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := w819210 w u τ
  have hep := w563168 D w u τ
  have hnn' : pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [w162803, w162803, e0, e1, e2, w694113, max_comm]
  have hL45: smallerPairValuationRatio w (u ∘ τ) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hnA, c0, c1, c2, hL80, min_comm]
  have hs: ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb: w (u 0+u 1) = w (u 2+u 3) := by
    rw [show u 0+u 1 = -(u 2+u 3) by linear_combination hs, Valuation.map_neg]
  refine w352220 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (w450310 D w δ q u τ hL121 hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, hL45, hnA, ← hb]; exact hbe) (by rw [hL45]; exact hL6)
    (by rw [hL121, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold CondSuccCondition at hN' ⊢
  rw [c0, c1, hL80, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩
theorem w440714 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w391973 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {V c: F}
    (hV: V ≠ 0) (hc: c ≠ 0) :
    w (jjImpl D δ (-1 / V) (c*(-1 / V))+jjImpl D δ V c) ≤ max (w (subringIdentity D V)) (w (subringIdentity D c)) := by
  have e2: w ((2: ℕ): F) = w 2 := by norm_num
  have hU: (-1 / V: F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV: -1 / V*V = -1 := by field_simp
  have hL141: D (-1 / V) = D V / V^2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have hL219: δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hL164: w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have hL186: w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, hL219, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) hL164
  have key: 2*(jjImpl D δ (-1 / V) (c*(-1 / V))+jjImpl D δ V c) =
      -(D c / c)*((-1 / V)*δ V+V*δ (-1 / V)) -
        (δ (c*(-1 / V)) - c*δ (-1 / V) - (-1 / V)*δ c) / (c*(-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [jjImpl, symbol, Derivation.leibniz, smul_eq_mul, hL141]
    field_simp
    ring
  have hL224: w (-1 / V)*w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2: w ((-1 / V)*δ V+V*δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, hL224, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V)*δ V - V*δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V)*δ V - V*δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le hL186 h
  have hA1: w ((δ (c*(-1 / V)) - c*δ (-1 / V) - (-1 / V)*δ c) / (c*(-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have hL254: w (D (-1 / V) / (-1 / V)) = w (subringIdentity D V) := by
    rw [hL141, show D V / V^2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have hL168: w 2*w (jjImpl D δ (-1 / V) (c*(-1 / V))+jjImpl D δ V c) ≤
      w 2*max (w (subringIdentity D V)) (w (subringIdentity D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, hL254]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd hL168 (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))
end w526036
end Arithmetic.LevelSeven
end
end

/- P.M76781 · DirectionalValuations.MaxNonnegativeValuePos -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w526036
theorem w180929 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F) (hsum: u 0+u 1+u 2+u 3 = 0) (hL0: ∀ i, u i ≠ 0)
    (h23: u 2+u 3 ≠ 0) :
    ((u 2+u 3) / u 1)^2*natDegreeIdentity D δ q (-u 3 / u 1) ((u 2+u 3) / u 1) +
        (u 2+u 3) / u 1*subringIdentity D (-u 3 / u 1)*(subringIdentity D ((u 2+u 3) / u 1) - subringIdentity D (-u 3 / u 1)) =
      -(u 0*(u 0+u 1)*subringIdentity D (u 1 / u 3)^2 / u 1^2) +
        (((u 2+u 3) / u 1)^2*jjImpl D δ (-u 3 / u 1) ((u 2+u 3) / u 1)^2 +
          ((u 2+u 3) / u 1)^2*(q (-u 3 / u 1) / (-u 3 / u 1)^2) *
            subringIdentity D ((u 2+u 3) / u 1)^2 +
          q ((u 2+u 3) / u 1)*subringIdentity D (-u 3 / u 1)^2 +
          ((u 2+u 3) / u 1)^2*subringIdentity D (u 1 / u 3)^2 +
          -(u 0^2*subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1) / u 1^2)) := by
  have h0: u 0 = -(u 1+u 2+u 3) := by linear_combination hsum
  have hL63 := hL0 0
  have hn1 := hL0 1
  have hn2 := hL0 2
  have hn3 := hL0 3
  have hL263: u 1+u 2+u 3 ≠ 0 := fun h => hL63 (by rw [h0, h, neg_zero])
  unfold natDegreeIdentity
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring
theorem w005960 (a c G e n: Γ) (ha: 0 < a) (hc: 0 < c) (he: 0 < e)
    (h: (e*n)^7 < ((G / c)^7*e^2 / (a / c)^5)^7) :
    n*(a^5*c^2) < G^7*e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1: e*n < (G / c)^7*e^2 / (a / c)^5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2: (G / c)^7*e^2 / (a / c)^5*(a^5*c^2) = e*(G^7*e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4
theorem w359600 (a c G e n Y: Γ) (ha: 0 < a) (hc: 0 < c) (hL11: G < a) (hac: a ≤ c)
    (hpp: a*a*Y^7 / c^2 ≤ n) (hK: n*(a^5*c^2) < G^7*e)
    (he: e ≤ a / c*Y^7): False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1: a*a*Y^7 / c^2*(a^5*c^2) = a^7*Y^7 := by field_simp
  have hL93: G^7*(a / c) ≤ a^7 := by
    calc G^7*(a / c) ≤ a^7*1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hL11.le 7) ((div_le_one₀ hc).2 hac)
      _ = a^7 := mul_one _
  have: a^7*Y^7 < a^7*Y^7 := calc
    a^7*Y^7 = a*a*Y^7 / c^2*(a^5*c^2) := e1.symm
    _ ≤ n*(a^5*c^2) := mul_le_mul' hpp le_rfl
    _ < G^7*e := hK
    _ ≤ G^7*(a / c*Y^7) := mul_le_mul' le_rfl he
    _ = G^7*(a / c)*Y^7 := (mul_assoc _ _ _).symm
    _ ≤ a^7*Y^7 := mul_le_mul' hL93 le_rfl
  exact lt_irrefl _ this
theorem w897352 (a c G e n Z: Γ) (ha: 0 < a) (hc: 0 < c) (hL11: G < a) (hac: a ≤ c)
    (hpp: c*c*Z^7 / c^2 ≤ n) (hK: n*(a^5*c^2) < G^7*e)
    (he: e ≤ a / c*Z^7): False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1: c*c*Z^7 / c^2*(a^5*c^2) = (a^5*c^2)*Z^7 := by field_simp
  have hL93: G^7*(a / c) ≤ a^5*c^2 := by
    calc G^7*(a / c) ≤ a^7*1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hL11.le 7) ((div_le_one₀ hc).2 hac)
      _ = a^5*a^2 := by rw [mul_one, ← pow_add]
      _ ≤ a^5*c^2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have: (a^5*c^2)*Z^7 < (a^5*c^2)*Z^7 := calc
    (a^5*c^2)*Z^7 = c*c*Z^7 / c^2*(a^5*c^2) := e1.symm
    _ ≤ n*(a^5*c^2) := mul_le_mul' hpp le_rfl
    _ < G^7*e := hK
    _ ≤ G^7*(a / c*Z^7) := mul_le_mul' le_rfl he
    _ = G^7*(a / c)*Z^7 := (mul_assoc _ _ _).symm
    _ ≤ (a^5*c^2)*Z^7 := mul_le_mul' hL93 le_rfl
  exact lt_irrefl _ this
theorem w624368 (a c G e n X Y: Γ) (ha: 0 < a) (hc: 0 < c) (hac: a ≤ c)
    (hpp: a*a*Y^7 / c^2 ≤ n) (hK: n*(a^5*c^2) < G^7*e)
    (he: e = a / c*X^7): Y*a < G*X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1: a*a*Y^7 / c^2*(a^5*c^2) = (Y*a)^7 := by field_simp
  have h1: a / c*X^7 ≤ X^7 := by
    calc a / c*X^7 ≤ 1*X^7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X^7 := one_mul _
  have: (Y*a)^7 < (G*X)^7 := calc
    (Y*a)^7 = a*a*Y^7 / c^2*(a^5*c^2) := e1.symm
    _ ≤ n*(a^5*c^2) := mul_le_mul' hpp le_rfl
    _ < G^7*e := hK
    _ ≤ G^7*X^7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G*X)^7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this
theorem w107184 (a c G X w847787 e s j: Γ) (ha: 0 < a) (hc: 0 < c) (hG: 0 < G) (hX: 0 < X)
    (hL11: G < a) (hs: s = a / c) (he: e = a / c*X^7)
    (hj: j = a*a*c*c*(G*w847787 / (a*c))^7*c^3)
    (h: (s*e)^6*j^8 ≤ ((G / c)^7*e^2 / s^5)^7): G*w847787^2 < a*X^2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM: 0 < G^49*X^42 / (a^28*c^28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1: (a / c*(a / c*X^7))^6*(a*a*c*c*(G*w847787 / (a*c))^7*c^3)^8 =
      (G*w847787^8)^7*(G^49*X^42 / (a^28*c^28)) := by field_simp
  have e2: ((G / c)^7*(a / c*X^7)^2 / (a / c)^5)^7 =
      (a*X^8)^7*(G^49*X^42 / (a^28*c^28)) := by field_simp
  rw [e1, e2] at h
  have h1: G*w847787^8 ≤ a*X^8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra hL5
  push Not at hL5
  have w694113: (G*w847787^2)^4 = G^3*(G*w847787^8) := by field_simp
  have hL33: (a*X^2)^4 = a^3*(a*X^8) := by field_simp
  have h5: a^3*(a*X^8) ≤ G^3*(a*X^8) := by
    calc a^3*(a*X^8) = (a*X^2)^4 := hL33.symm
      _ ≤ (G*w847787^2)^4 := pow_le_pow_left₀ zero_le hL5 4
      _ = G^3*(G*w847787^8) := w694113
      _ ≤ G^3*(a*X^8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hL11 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))
theorem w294676 (a G X Y w585370: Γ) (ha: 0 < a) (hG: 0 < G) (hX: 0 < X) (hL11: G < a)
    (hL49: Y*a < G*X) (hL5: G*w585370^2 < a*X^2) :
    (G / a)^2*w585370^2 < a*G*X^2 / a^2 ∧
      (G / a)^2*(a*Y / G)^2 < a*G*X^2 / a^2 ∧
      (G / a)^2*X^2 < a*G*X^2 / a^2 ∧
      a^2*X*Y / a^2 < a*G*X^2 / a^2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk: 0 < G / a^2 := div_pos hG (pow_pos ha 2)
  have w717726: a*G*X^2 / a^2 = G / a^2*(a*X^2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1: (G / a)^2*w585370^2 = G / a^2*(G*w585370^2) := by field_simp
    rw [e1, w717726]
    exact mul_lt_mul_of_pos_left hL5 hk
  · have hYX: Y ≤ X := by
      have: Y*a < X*a :=
        lt_of_lt_of_le hL49 (by rw [mul_comm X]; exact mul_le_mul' hL11.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1: (G / a)^2*(a*Y / G)^2 = 1 / a*(Y*(Y*a)) := by field_simp
    have e2: a*G*X^2 / a^2 = 1 / a*(X*(G*X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y*(Y*a) ≤ X*(Y*a) := mul_le_mul' hYX le_rfl
      _ < X*(G*X) := mul_lt_mul_of_pos_left hL49 hX
  · have e1: (G / a)^2*X^2 = G / a^2*(G*X^2) := by field_simp
    rw [e1, w717726]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hL11 (pow_pos hX 2)) hk
  · have e1: a^2*X*Y / a^2 = X / a*(Y*a) := by field_simp
    have e2: a*G*X^2 / a^2 = X / a*(G*X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hL49 (div_pos hX ha)
theorem w417508 (a c G X: Γ) (ha: a ≠ 0) (hc: c ≠ 0) :
    (c*c*a*a)^2*(a*G*X^2 / a^2 / c)^7 / c =
      (G / c)^7*(a / c*X^7)^2 / (a / c)^5 := by
  field_simp
theorem w549181 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F) (w: Valuation F Γ) (hL: SubmoduleCondition D w δ q u)
    (hR: dEqAdd D w δ u = ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7)
    (hnA: maxCoordinateValuation w u = w (u 3)) (hL6: smallerPairValuationRatio w u = w (u 1) / w (u 3))
    (hL30: maxWronskianRatio D w u = w (u 1) / w (u 3)*w (subringIdentity D (u 1 / u 3))^7)
    (hL222: pp D w u 1 3 = w (u 1) / w (u 3)*w (subringIdentity D (u 1 / u 3))^7)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u) (hL74: ∀ j, w (u j) ≤ w (u 3)) (hw0: w (u 0) = w (u 1))
    (w503105: w (u 2) = w (u 3)) (hL13: w (u 2+u 3) = w (u 0+u 1))
    (hL11: w (u 0+u 1) < w (u 1)) (h13: w (u 1) < w (u 3)) (ha: 0 < w (u 1)) (hc: 0 < w (u 3))
    (hwH: w (((u 2+u 3) / u 1)^2*natDegreeIdentity D δ q (-u 3 / u 1) ((u 2+u 3) / u 1) +
        (u 2+u 3) / u 1*subringIdentity D (-u 3 / u 1)*(subringIdentity D ((u 2+u 3) / u 1) - subringIdentity D (-u 3 / u 1))) =
      w (u 1)*w (u 0+u 1)*w (subringIdentity D (u 1 / u 3))^2 / w (u 1)^2)
    (h1b: w (1+(u 2+u 3) / u 1) = 1): False := by
  set X := w (subringIdentity D (u 1 / u 3)) with w836095
  have hL220: ∀ v: Fin 4 → F, pp D w v 3 1 ≤ maxWronskianRatio D w v := fun v =>
    Finset.le_sup (f := fun p: Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ: Equiv.Perm (Fin 4) := Equiv.swap 0 2*Equiv.swap 1 3
  have hs0: σ 0 = 2 := by decide
  have hs1: σ 1 = 3 := by decide
  have hL69: σ 2 = 0 := by decide
  have hL62: σ 3 = 1 := by decide
  have hL28: (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1: (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2: (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hL69]
  have hL32: (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hL62]
  have hH: gam_3 D δ q (u ∘ σ) =
      (((u 2+u 3) / u 1)^2*natDegreeIdentity D δ q (-u 3 / u 1) ((u 2+u 3) / u 1) +
        (u 2+u 3) / u 1*subringIdentity D (-u 3 / u 1)*(subringIdentity D ((u 2+u 3) / u 1) - subringIdentity D (-u 3 / u 1))) /
        (1+(u 2+u 3) / u 1)^2 := by
    simp only [gam_3, hL28, hσ1, hL32]
  have hL188: w (gam_3 D δ q (u ∘ σ)) = w (u 1)*w (u 0+u 1)*X^2 / w (u 1)^2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have hL46: maxCoordinateValuation w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hL74 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have hL98: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [hL46, hnA]; rfl
  have hL22: CondSuccCondition D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have hL14: pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
        unfold Arithmetic.LevelSeven.pairedWronskianRatio; rw [hL98, hL98, hs0, hs1, hL69, hL62, max_comm]
      have hL27: pp D w u 1 3 ≤ maxWronskianRatio D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [hL98, hL62, hs1]]
        exact hL220 (u ∘ σ)
      rw [hL14]
      calc pairedWronskianRatio D w u < maxWronskianRatio D w u := hnn
        _ = pp D w u 1 3 := by rw [hL30, hL222]
        _ ≤ _ := hL27
    · rw [hL28, hσ1, hL13]; exact hL11.trans h13
    · rw [hL28, hσ1, hL32, hL13]; exact hL11
  have hL2 := hL σ (gam_3 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨hL22, rfl⟩)
  unfold isUnitIffEval at hL2
  rw [hR, hnA, hL6, hL30, Fin.prod_univ_four, hL28, hσ1, hσ2, hL32, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, hL188, hw0, w503105,
    ← w417508 (w (u 1)) (w (u 3)) (w (u 0+u 1)) X ha.ne' hc.ne'] at hL2
  exact lt_irrefl _ hL2
theorem w838605 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (h13: w (u 1) < w (u 3)) (hL8: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 < dEqAdd D w δ u)
    (hR: dEqAdd D w δ u = ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7) :
    False := by
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL0 := hu.ne
  have hL63 := hL0 0
  have hn1 := hL0 1
  have hn2 := hL0 2
  have hn3 := hL0 3
  have hL195: (2: F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at h
  have hL85: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL66: u 2+u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hL15: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hL13: w (u 2+u 3) = w (u 0+u 1) := by rw [hL15, Valuation.map_neg]
  have hw0: w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have w503105: w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [hL13]; exact hN.2.2)
  have ha: 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc: 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG: 0 < w (u 0+u 1) := (Valuation.pos_iff w).2 hL85
  have hL11: w (u 0+u 1) < w (u 1) := hN.2.1
  have hL74: ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact w503105.le
    | 3 => exact le_rfl
  have hnA: maxCoordinateValuation w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hL74 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hL6: smallerPairValuationRatio w u = w (u 1) / w (u 3) := by
    unfold smallerPairValuationRatio; rw [hnA, hw0, w503105, max_self, max_self, min_eq_left h13.le]
  have hom: ∀ i j, subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => w440714 D (hL0 i) (hL0 j)
  set X := w (subringIdentity D (u 1 / u 3)) with w836095
  set Y := w (subringIdentity D (u 0 / u 1)) with w850221
  set Z := w (subringIdentity D (u 2 / u 3)) with w508491
  have hm: ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = subringIdentity D (u 0 / u 1)+subringIdentity D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have hL255: ∀ i j, w (subringIdentity D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag: ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (hL0 i)]; simp [subringIdentity]
  have hsym: ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j*u i*(D (u j) / u j - D (u i) / u i)^7 =
      -(u i*u j*(D (u i) / u i - D (u j) / u j)^7) by ring, Valuation.map_neg]
  have hL110: ∀ i j, w (u i)*w (u j) = w (u 1)*w (u 3) →
      pp D w u i j = w (u 1) / w (u 3)*w (subringIdentity D (u i / u j))^7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have hL95: maxWronskianRatio D w u ≤ max (pairedWronskianRatio D w u) (w (u 1) / w (u 3)*max X (max Y Z)^7) := by
    have hL16: ∀ i j, w (u i)*w (u j) = w (u 1)*w (u 3) →
        pp D w u i j ≤ max (pairedWronskianRatio D w u) (w (u 1) / w (u 3)*max X (max Y Z)^7) := by
      intro i j hij
      rw [hL110 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hL255 i j) 7))
    have hL129: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
    have hL131: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left hL129
    | 1, 0 => rw [hsym]; exact le_max_of_le_left hL129
    | 2, 3 => exact le_max_of_le_left hL131
    | 3, 2 => rw [hsym]; exact le_max_of_le_left hL131
    | 0, 2 => exact hL16 0 2 (by rw [hw0, w503105])
    | 0, 3 => exact hL16 0 3 (by rw [hw0])
    | 1, 2 => exact hL16 1 2 (by rw [w503105])
    | 1, 3 => exact hL16 1 3 rfl
    | 2, 0 => exact hL16 2 0 (by rw [w503105, hw0, mul_comm])
    | 2, 1 => exact hL16 2 1 (by rw [w503105, mul_comm])
    | 3, 0 => exact hL16 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact hL16 3 1 (mul_comm _ _)
  have hL134: 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hnn
  have hL31: maxWronskianRatio D w u ≤ w (u 1) / w (u 3)*max X (max Y Z)^7 := by
    rcases le_max_iff.1 hL95 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have hL209: w (u 1) / w (u 3)*X^7 ≤ maxWronskianRatio D w u := by
    rw [← hL110 1 3 rfl]
    exact Finset.le_sup (f := fun p: Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK: pairedWronskianRatio D w u*(w (u 1)^5*w (u 3)^2) < w (u 0+u 1)^7*maxWronskianRatio D w u := by
    have h := hL8
    rw [hR, hnA, hL6] at h
    exact w005960 _ _ _ _ _ ha hc hL134 h
  have hL111: w (u 1)*w (u 1)*Y^7 / w (u 3)^2 ≤ pairedWronskianRatio D w u := by
    have: pp D w u 0 1 = w (u 1)*w (u 1)*Y^7 / w (u 3)^2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have hL244: w (u 3)*w (u 3)*Z^7 / w (u 3)^2 ≤ pairedWronskianRatio D w u := by
    have: pp D w u 2 3 = w (u 3)*w (u 3)*Z^7 / w (u 3)^2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, w503105, hnA]
    rw [← this]; exact le_max_right _ _
  have hL30: maxWronskianRatio D w u = w (u 1) / w (u 3)*X^7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at hL31; exact le_antisymm hL31 hL209
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at hL31
        exact (w359600 _ _ _ _ _ _ ha hc hL11 h13.le hL111 hK hL31).elim
      · rw [hM, hM'] at hL31
        exact (w897352 _ _ _ _ _ _ ha hc hL11 h13.le hL244 hK hL31).elim
  have hL49: Y*w (u 1) < w (u 0+u 1)*X :=
    w624368 _ _ _ _ _ _ _ ha hc h13.le hL111 hK hL30
  have hL108: 0 < X := by
    rcases (zero_le: (0: Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at hL30; simp at hL30; exact absurd hL30 hL134.ne'
  have hL183: dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have hL187: (smallerPairValuationRatio w u*maxWronskianRatio D w u)^6*Arithmetic.LevelSeven.maxNonnegative D w δ u^8 ≤ dEqAdd D w δ u := by
    rw [hL183]; unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_right (le_max_left _ _)
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u = w (u 1)*w (u 1)*w (u 3)*w (u 3) *
      (w (u 0+u 1)*w (jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) / (w (u 1)*w (u 3)))^7 *
        w (u 3)^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, nonnegativeMaxNonnegative, map_mul, map_div₀, map_pow, hw0, w503105]
  have hL225: w (u 0+u 1)*w (jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))^2 < w (u 1)*X^2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact w107184 _ _ _ _ _ _ _ _ ha hc hG hL108 hL11 hL6 hL30 hjs (by rw [← hR']; exact hL187)
  have hcc: w (subringIdentity D ((u 0+u 1) / u 3)) ≤ X := by
    have e: subringIdentity D ((u 0+u 1) / u 3) =
        u 0*subringIdentity D (u 0 / u 1) / (u 0+u 1)+subringIdentity D (u 1 / u 3) := by
      rw [w440714 D hL85 hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact hL49.le
  have hJ1: w (jjImpl D δ (-u 3 / u 1) ((u 2+u 3) / u 1)) ≤
      max (w (jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) X := by
    have hL82: -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have hL100: (u 2+u 3) / u 1 = (u 0+u 1) / u 3*(-1 / (u 1 / u 3)) := by
      rw [hL15]; field_simp
    have hj := w391973 D w δ hδ hL195 (div_ne_zero hn1 hn3) (div_ne_zero hL85 hn3)
    rw [← hL100, ← hL82] at hj
    calc _ = w ((jjImpl D δ (-u 3 / u 1) ((u 2+u 3) / u 1) +
            jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) - jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (jjImpl D δ (-u 3 / u 1) ((u 2+u 3) / u 1) +
            jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) (w (jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have hL236 :
      w (u 0+u 1)*w (jjImpl D δ (-u 3 / u 1) ((u 2+u 3) / u 1))^2 < w (u 1)*X^2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) hL225
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right hL11 (pow_pos hL108 2))
  obtain ⟨r1, r2, w080042, w126696⟩ := w294676 _ _ _ _ _ ha hG hL108 hL11 hL49 hL236
  have hL67: w ((u 2+u 3) / u 1) = w (u 0+u 1) / w (u 1) := by rw [map_div₀, hL13]
  have hL173: subringIdentity D (-u 3 / u 1) = -subringIdentity D (u 1 / u 3) := by
    rw [w440714 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have hL206: subringIdentity D ((u 2+u 3) / u 1) = u 0*subringIdentity D (u 0 / u 1) / (u 0+u 1) := by
    have hD: D (u 2+u 3) = -D (u 0+u 1) := by rw [hL15, map_neg]
    rw [w440714 D hL66 hn1, hD, map_add, hom, hL15]
    field_simp
    ring
  have hL230: w (subringIdentity D ((u 2+u 3) / u 1)) = w (u 1)*Y / w (u 0+u 1) := by
    rw [hL206, map_div₀, map_mul, hw0]
  have hL202: 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have hL40: w (q (-u 3 / u 1) / (-u 3 / u 1)^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos hL202 2)]; exact hq.bound _
  have hL143: w (-(u 0*(u 0+u 1)*subringIdentity D (u 1 / u 3)^2 / u 1^2)) =
      w (u 1)*w (u 0+u 1)*X^2 / w (u 1)^2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH: w (((u 2+u 3) / u 1)^2*natDegreeIdentity D δ q (-u 3 / u 1) ((u 2+u 3) / u 1) +
        (u 2+u 3) / u 1*subringIdentity D (-u 3 / u 1)*(subringIdentity D ((u 2+u 3) / u 1) - subringIdentity D (-u 3 / u 1))) =
      w (u 1)*w (u 0+u 1)*X^2 / w (u 1)^2 := by
    rw [w180929 D δ q u hsum hL0 hL66]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans hL143
    rw [hL143]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, hL67]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, hL67, hL230]
      calc _ ≤ (w (u 0+u 1) / w (u 1))^2*1*(w (u 1)*Y / w (u 0+u 1))^2 :=
            mul_le_mul' (mul_le_mul' le_rfl hL40) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ w080042
      rw [map_mul, map_pow, hL173, Valuation.map_neg]
      calc _ ≤ w ((u 2+u 3) / u 1)^2*X^2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [hL67]
    · rw [map_mul, map_pow, map_pow, hL67]; exact w080042
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact w126696
  have h1b: w (1+(u 2+u 3) / u 1) = 1 := by
    have: 1+(u 2+u 3) / u 1 = -(u 0 / u 1) := by rw [hL15]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact w549181 D δ q u w hL hR hnA hL6 hL30 (hL110 1 3 rfl) hnn hL74 hw0 w503105 hL13 hL11 h13
    ha hc hwH h1b
theorem w974504 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w447162 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h
theorem w196162 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w447162]
  rfl
theorem w435454 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w196162]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w196162] using h
theorem w908418 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (h31: w (u 3) < w (u 1)) (hL8: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 < dEqAdd D w δ u)
    (hR: dEqAdd D w δ u = ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7) :
    False := by
  obtain ⟨σ, e0, e1, e2, w694113⟩ : ∃ σ: Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2*Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have w573381: SubMatrixRelEqCases D (u ∘ σ) := w974504 hu σ
  have hL38: dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := w447162 w u σ
  have hL75: maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := w435454 D w u σ
  have hN' : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [w196162, w196162, e0, e1, e2, w694113, max_comm]
  have hL45: smallerPairValuationRatio w (u ∘ σ) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, w694113]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0+(u ∘ σ) 1) = w (u 0+u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2+u 3 = -(u 0+u 1) by linear_combination hs, Valuation.map_neg]
  have hL22: CondSuccCondition D w (u ∘ σ) := by
    refine ⟨hN' ▸ hL75 ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, w694113] using hN.2.1
  have h13: w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, w694113] using h31
  have hL256: SubmoduleCondition D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [hL38]
    exact hL (σ*τ) E hE
  have hL14: pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w (u ∘ σ) := by rw [hN', hL75]; exact hnn
  have hL169: (maxWronskianRatio D w (u ∘ σ)*pairedWronskianRatio D w (u ∘ σ))^7 < dEqAdd D w δ (u ∘ σ) := by
    rw [hN', hL75, hL38]; exact hL8
  have hL194: dEqAdd D w δ (u ∘ σ) = ((w ((u ∘ σ) 0+(u ∘ σ) 1) / maxCoordinateValuation w (u ∘ σ))^7 *
      maxWronskianRatio D w (u ∘ σ)^2 / smallerPairValuationRatio w (u ∘ σ)^5)^7 := by
    rw [hL38, hb', hA', hL75, hL45]; exact hR
  exact w838605 hA hS K F D (u ∘ σ) w573381 w δ q h2 hδ hq hL256 hL14 hL22 h13 hL169 hL194
theorem w264915 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w100096 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.map_neg, neg_div_neg_eq]
theorem w057500 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this
theorem w345774 {F: Type} [Field F] {w: Valuation F Γ} {e g: F} (h2: (2: F) ≠ 0)
    (hg: g ≠ 0) (he: w e ≤ w 2*w g): w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he
theorem w395474 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0): w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ (-g) h - jjImpl D δ g h = -((δ (-g)+δ g) / g / 2)*subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_neg]
    field_simp
    ring
  have he: w (δ (-g)+δ g) ≤ w 2*w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, w057500 hδ, Valuation.map_neg, max_self] at this
    have e2: (0: F) - δ g - δ (-g) = -(δ (-g)+δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (w345774 h2 hg he)
theorem w525581 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y h: F}
    (hx: x ≠ 0) (hy: y ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (x*y) h - jjImpl D δ x h - jjImpl D δ y h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ (x*y) h - jjImpl D δ x h - jjImpl D δ y h =
      (δ (x*y) - x*δ y - y*δ x) / (x*y) / 2*subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (w345774 h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he
theorem w034733 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {h: F}
    (hh: h ≠ 0): w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ 1 h = -(-δ 1 / 1 / 2)*subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he: w (-δ 1) ≤ w 2*w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (w345774 h2 one_ne_zero he)
theorem w397181 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring
theorem w981002 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp
theorem w899791 {F: Type} [Field F] {w: Valuation F Γ} {a b: F} {M: Γ}
    (ha: w a ≤ M) (hb: w b ≤ M): w (a+b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)
theorem w064732 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x b: F}
    (hx: x ≠ 0) (hb: b ≠ 0): w (b*jjImpl D δ (-x) b - b*jjImpl D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b*w (jjImpl D δ (-x) b - jjImpl D δ x b) ≤ w b*w (subringIdentity D b) :=
        mul_le_mul_right (w395474 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold subringIdentity; rw [mul_div_cancel₀ _ hb]
theorem w841806 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x h: F}
    (hx: x ≠ 0) (hh: h ≠ 0) :
    w (h*jjImpl D δ (-x⁻¹) h+h*jjImpl D δ x (-(h*x))) ≤ max (w (D h)) (w (h*subringIdentity D x)) := by
  have hxi: x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx: h*x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (subringIdentity D h)) (w (subringIdentity D x)) with hM
  have e1 := (w395474 D hδ h2 hxi hh).trans (le_max_left _ (w (subringIdentity D x)))
  have e2 := (w525581 D hδ h2 hx hxi hh).trans (le_max_left _ (w (subringIdentity D x)))
  have w694113: w (jjImpl D δ (x*x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (w034733 D hδ h2 hh).trans (le_max_left _ _)
  have hL33 := (w395474 D hδ h2 hhx hx).trans (le_max_right (w (subringIdentity D h)) _)
  have hL217 := (w525581 D hδ h2 hh hx hx).trans (le_max_right (w (subringIdentity D h)) _)
  have key: jjImpl D δ (-x⁻¹) h+jjImpl D δ x (-(h*x)) =
      (jjImpl D δ (-x⁻¹) h - jjImpl D δ x⁻¹ h)+jjImpl D δ (x*x⁻¹) h
        + -(jjImpl D δ (x*x⁻¹) h - jjImpl D δ x h - jjImpl D δ x⁻¹ h)
        + -(jjImpl D δ (-(h*x)) x - jjImpl D δ (h*x) x)
        + -(jjImpl D δ (h*x) x - jjImpl D δ h x - jjImpl D δ x x) := by
    rw [w397181 D δ x (-(h*x)), w397181 D δ h x, w981002]
    ring
  have hs: w (jjImpl D δ (-x⁻¹) h+jjImpl D δ x (-(h*x))) ≤ M := by
    rw [key]
    refine w899791
      (w899791 (w899791 (w899791 e1 w694113) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact hL33
    · rw [Valuation.map_neg]; exact hL217
  rw [← mul_add, map_mul]
  have hL235: w (D h) = w h*w (subringIdentity D h) := by
    rw [← map_mul]; unfold subringIdentity; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (hL235 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)
theorem w891536 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (v: Fin 4 → F) (h3: v 3 ≠ 0) (h1: v 1 ≠ 0) (hL1: v 0+v 1 ≠ 0)
    (h1b: 1+(v 0+v 1) / v 3 ≠ 0) :
    gam_3 D δ q v*(1+(v 0+v 1) / v 3)^2 =
      ((v 0+v 1) / v 3*jjImpl D δ (-v 1 / v 3) ((v 0+v 1) / v 3))^2 +
      (q (-v 1 / v 3) / (-v 1 / v 3)^2*D ((v 0+v 1) / v 3)^2 +
        q ((v 0+v 1) / v 3)*subringIdentity D (-v 1 / v 3)^2 +
        (v 0+v 1) / v 3*subringIdentity D (-v 1 / v 3)*D ((v 0+v 1) / v 3) +
        subringIdentity D (-v 1 / v 3)*D ((v 0+v 1) / v 3) -
        (v 0+v 1) / v 3*subringIdentity D (-v 1 / v 3)^2) := by
  have hb: (v 0+v 1) / v 3 ≠ 0 := div_ne_zero hL1 h3
  unfold gam_3
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold natDegreeIdentity
  rw [show subringIdentity D ((v 0+v 1) / v 3) = D ((v 0+v 1) / v 3) / ((v 0+v 1) / v 3) from rfl]
  field_simp
  ring
theorem w901507 {A c β E N Y l n: Γ} (hβ: 0 < β) (hL158: β < c) (hL157: c ≤ A)
    (hl: c*l^7 ≤ E*A) (hn: c^2*n^7 ≤ N*A^2) (hL50: N ≤ E)
    (K1: E*N*A^4 < c^4*Y^14) (K2: β^7*E^2*A^2 < c^9*Y^14) :
    n < Y ∧ β*l < c*Y ∧ β*l^2 < c*Y^2 ∧ l*n < Y^2 := by
  have hc: 0 < c := hβ.trans hL158
  have hA: 0 < A := hc.trans_le hL157
  have hL142: c^2*l^14 ≤ E^2*A^2 := by
    calc c^2*l^14 = (c*l^7)^2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E*A)^2 := pow_le_pow_left₀ zero_le hl 2
      _ = E^2*A^2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1: c^4*n^14 < c^4*Y^14 := by
      calc c^4*n^14 = (c^2*n^7)^2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N*A^2)^2 := pow_le_pow_left₀ zero_le hn 2
        _ = N*N*A^4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E*N*A^4 := mul_le_mul_left (mul_le_mul_left hL50 N) _
        _ < c^4*Y^14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1: c^2*(β*l)^14 < c^2*(c*Y)^14 := by
      calc c^2*(β*l)^14 = β^7*(β^7*(c^2*l^14)) := by
            simp only [mul_pow]
            rw [show β^14 = β^7*β^7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β^7*(β^7*(E^2*A^2)) := mul_le_mul_right (mul_le_mul_right hL142 _) _
        _ = β^7*(β^7*E^2*A^2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β^7*(c^9*Y^14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c^7*(c^9*Y^14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hL158.le 7) _
        _ = c^2*(c*Y)^14 := by
            rw [mul_pow, show c^14 = c^5*c^9 by rw [← pow_add],
              show c^7 = c^2*c^5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1: c^2*(β*l^2)^7 < c^2*(c*Y^2)^7 := by
      calc c^2*(β*l^2)^7 = β^7*(c^2*l^14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β^7*(E^2*A^2) := mul_le_mul_right hL142 _
        _ = β^7*E^2*A^2 := by simp only [mul_comm, mul_assoc]
        _ < c^9*Y^14 := K2
        _ = c^2*(c*Y^2)^7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c^9 = c^2*c^7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK: E*N*A^3 < c^3*Y^14 := by
      have h1: A*(E*N*A^3) < A*(c^3*Y^14) := by
        calc A*(E*N*A^3) = E*N*A^4 := by
              rw [show A^4 = A*A^3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c^4*Y^14 := K1
          _ = c*(c^3*Y^14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A*(c^3*Y^14) := mul_le_mul_left hL157 _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1: c^3*(l*n)^7 < c^3*(Y^2)^7 := by
      calc c^3*(l*n)^7 = (c*l^7)*(c^2*n^7) := by
            rw [mul_pow, show c^3 = c*c^2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E*A)*(N*A^2) := mul_le_mul' hl hn
        _ = E*N*A^3 := by
            rw [show A^3 = A*A^2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c^3*Y^14 := hK
        _ = c^3*(Y^2)^7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)
theorem w008924 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (hq: BoundMaxOfFnData w δ q) (v: Fin 4 → F)
    (hsum: v 0+v 1+v 2+v 3 = 0) (hL0: ∀ i, v i ≠ 0) (hL1: v 0+v 1 ≠ 0)
    (hL105: w (v 0+v 1) < w (v 3)) (h31: w (v 3) ≤ w (v 1)) (E N Y: Γ)
    (hl: w (v 1*v 3*subringIdentity D (v 1 / v 3)^7) ≤ E*w (v 1)^2)
    (hn: w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) ≤ N*w (v 1)^2) (hL50: N ≤ E)
    (K1: E*N*w (v 1)^4 < w (v 3)^4*Y^14)
    (K2: w (v 0+v 1)^7*E^2*w (v 1)^2 < w (v 3)^9*Y^14) :
    w (D ((v 0+v 1) / v 3)) < Y ∧ w ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3)) < Y ∧
    (w ((v 0+v 1) / v 3*jjImpl D δ (-v 1 / v 3) ((v 0+v 1) / v 3)) = Y →
      w (gam_3 D δ q v) = Y^2) := by
  have h1 := hL0 1
  have h2 := hL0 2
  have h3 := hL0 3
  have hA: 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc: 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ: 0 < w (v 0+v 1) := (Valuation.pos_iff w).2 hL1
  have w503105: w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0+v 1)+v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w hL105]
  have hla: subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by rw [neg_div, w100096]
  set la := subringIdentity D (v 1 / v 3) with w618638
  set w523663 := subringIdentity D (v 2 / v 3) with w910417
  set b := (v 0+v 1) / v 3 with w860044
  have hL119: b ≠ 0 := div_ne_zero hL1 h3
  have hwb: w b = w (v 0+v 1) / w (v 3) := map_div₀ _ _ _
  have hL18: D b = -(v 2 / v 3)*w523663 := by
    rw [w860044, show (v 0+v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, w910417]
    unfold subringIdentity
    field_simp
    ring
  have hL21: w (D b) = w w523663 := by
    rw [hL18, map_mul, Valuation.map_neg, map_div₀, w503105, div_self hc.ne', one_mul]
  have hl' : w (v 3)*w la^7 ≤ E*w (v 1) := by
    have: w (v 1)*(w (v 3)*w la^7) ≤ w (v 1)*(E*w (v 1)) := by
      calc w (v 1)*(w (v 3)*w la^7) = w (v 1*v 3*la^7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E*w (v 1)^2 := hl
        _ = w (v 1)*(E*w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3)^2*w w523663^7 ≤ N*w (v 1)^2 := by
    calc w (v 3)^2*w w523663^7 = w (v 2*v 3*w523663^7) := by
          rw [map_mul, map_mul, map_pow, w503105, sq]
      _ ≤ N*w (v 1)^2 := hn
  obtain ⟨i1Impl, w399631, w514551, w532452⟩ := w901507 hβ hL105 h31 hl' hn' hL50 K1 K2
  have hY: 0 < Y := lt_of_le_of_lt zero_le i1Impl
  have hL41: w (b*la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact w399631
  refine ⟨hL21 ▸ i1Impl, hL41, fun hM => ?_⟩
  have hb1: w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact hL105
  have h1b: w (1+b) = 1 := Valuation.map_one_add_of_lt w hb1
  have hL245: 1+b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := w891536 D δ q v h3 h1 hL1 hL245
  rw [← w860044, hla] at hex
  have hU: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hL139: w ((b*jjImpl D δ (-v 1 / v 3) b)^2) = Y^2 := by rw [map_pow, hM]
  have hL179: ∀ x y: Γ, x < Y → y ≤ Y → x*y < Y^2 := fun x y hx hy =>
    calc x*y ≤ x*Y := mul_le_mul_right hy _
      _ < Y*Y := mul_lt_mul_of_pos_right hx hY
      _ = Y^2 := (sq Y).symm
  have t1: w (q (-v 1 / v 3) / (-v 1 / v 3)^2*D b^2) < Y^2 := by
    rw [map_mul, map_pow]
    have hL249: w (q (-v 1 / v 3) / (-v 1 / v 3)^2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3)^2)*w (D b)^2 ≤ w (D b)^2 :=
          mul_le_of_le_one_left zero_le hL249
      _ < Y^2 := pow_lt_pow_left₀ (hL21 ▸ i1Impl) zero_le (by norm_num)
  have t2: w (q b*la^2) < Y^2 := by
    rw [map_mul, map_pow]
    calc w (q b)*w la^2 ≤ w b^2*w la^2 := mul_le_mul_left (hq.bound b) _
      _ = w (b*la)^2 := by rw [map_mul, mul_pow]
      _ < Y^2 := pow_lt_pow_left₀ hL41 zero_le (by norm_num)
  have w823203: w (b*la*D b) < Y^2 := by
    rw [map_mul]; exact hL179 _ _ hL41 (hL21 ▸ i1Impl).le
  have w748634: w (la*D b) < Y^2 := by
    rw [map_mul, hL21]; exact w532452
  have hL247: w (-(b*la^2)) < Y^2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact w514551
  have hR: w (q (-v 1 / v 3) / (-v 1 / v 3)^2*D b^2+q b*la^2+b*la*D b +
      la*D b - b*la^2) < Y^2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) w823203) w748634) hL247
  have hL122 := Valuation.map_add_eq_of_lt_left w (hL139.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, hL139] at hL122
  exact hL122
theorem w691763 {F: Type} [Field F] (w: Valuation F Γ) {X Y r: F} (h: X = Y*r)
    (hr: w r = 1): w X = w Y := by
  rw [h, map_mul, hr, mul_one]
theorem w918027 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL0: ∀ i, u i ≠ 0) (hL1: w (u 0) = w (u 1)) (h23: w (u 2) = w (u 3)) (a c' J: F)
    (hac: (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i)*J^7)*w a^3)^2*w a^4 = w c' ^ 4*w (a*J)^14 := by
  have hr: w ((u 0 / u 1)^2*(u 2 / u 3)^2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, hL1, h23,
      div_self ((Valuation.ne_zero_iff w).2 (hL0 1)),
      div_self ((Valuation.ne_zero_iff w).2 (hL0 3))]
    simp
  have e1: (w ((∏ i, u i)*J^7)*w a^3)^2*w a^4 =
      w (((∏ i, u i)*J^7*a^3)^2*a^4) := by simp only [map_mul, map_pow]
  have e2: w c' ^ 4*w (a*J)^14 = w (c' ^ 4*(a*J)^14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine w691763 w ?_ hr
  rw [Fin.prod_univ_four]
  have := hL0 0
  have := hL0 1
  have := hL0 2
  have := hL0 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp
theorem w158566 {E N maxNonnegative S T: Γ} (hjs: maxNonnegative^2*S = T) (hS: 0 < S)
    (h: (E*N)^7 < maxNonnegative^14): E*N*S < T := by
  have h' : E*N < maxNonnegative^2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS
theorem w415416 {E maxNonnegative x s A β c T: Γ} (hA: 0 < A) (hs: 0 < s) (hβ: β = x*A)
    (hc: c = s*A) (hjs: maxNonnegative^2*A^4 = c^4*T)
    (h: (x^7*E^2 / s^5)^7 < maxNonnegative^14): β^7*E^2*A^2 < c^9*T := by
  have h' : x^7*E^2 / s^5 < maxNonnegative^2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β^7*E^2*A^2 = x^7*E^2*A^9 := by
        rw [hβ, mul_pow, show A^9 = A^7*A^2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < maxNonnegative^2*s^5*A^9 := h''
    _ = (s*A)^5*(maxNonnegative^2*A^4) := by
        rw [mul_pow, show A^9 = A^5*A^4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c^9*T := by
        rw [hjs, ← hc, show c^9 = c^5*c^4 by rw [← pow_add], mul_assoc]
theorem w244418 {F: Type} [Field F] (w: Valuation F Γ) (P H x0 a J: F) (ha: a ≠ 0)
    (hx: w x0 = w a) (hH: w H = w ((a*J)^2)) :
    w (P^2*(H / x0)^7 / x0)^7 = (w (P*J^7)*w a^3)^14 := by
  have e: w (P^2*(H / x0)^7 / x0) = w ((P*J^7*a^3)^2) := by
    calc w (P^2*(H / x0)^7 / x0) = w (P^2*((a*J)^2 / a)^7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P*J^7*a^3)^2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]
theorem w810916 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: CondSuccCondition D w u) (hL8: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 < dEqAdd D w δ u)
    (hL23: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 < dEqAdd D w δ u) (hL5: smallerPairValuationRatio w u*maxWronskianRatio D w u ≤ maxNonnegative D w δ u)
    (hR: dEqAdd D w δ u = maxNonnegative D w δ u^14) :
    False := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL7: (2: F) ≠ 0 := two_ne_zero
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL0 := hu.ne
  have hL102: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL66: u 2+u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hL15: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hL13: w (u 2+u 3) = w (u 0+u 1) := by rw [hL15, Valuation.map_neg]
  have hL1: w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0+u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23: w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2+u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (hL13 ▸ hN.2.2)
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp: ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs: maxNonnegative D w δ u = w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7)*maxCoordinateValuation w u^3 := by
    unfold maxNonnegative; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at hL8 hL23
  have hL50: pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := hN.1.le
  have hpos: ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hL0 i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change maxCoordinateValuation w u = w (u i) at hi
  have hL246: maxCoordinateValuation w u = w (u 1) ∨ maxCoordinateValuation w u = w (u 3) := by
    fin_cases i
    · left; simpa [hL1] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases hL246 with hA1 | w427030
  ·
    have h31: w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl: w (u 1*u 3*subringIdentity D (u 1 / u 3)^7) ≤ maxWronskianRatio D w u*w (u 1)^2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn: w (u 2*u 3*subringIdentity D (u 2 / u 3)^7) ≤ pairedWronskianRatio D w u*w (u 1)^2 := by
      have: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := w918027 w u hL0 hL1 h23 (u 1) (u 3) (nonnegativeMaxNonnegative D δ u) (Or.inl ⟨rfl, rfl⟩)
    have hL6: smallerPairValuationRatio w u = w (u 3) / w (u 1) := by
      unfold smallerPairValuationRatio
      rw [hL1, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [hL6, hA1, ← map_div₀, ← map_div₀] at hL23
    rw [hA1] at hL8
    have K1 := w158566 hsq (pow_pos (hpos 1) 4) hL8
    have K2 := w415416 (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (hL0 3) (hL0 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hL0 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (hL0 1)])
      hsq hL23
    obtain ⟨hL18, -, hfin⟩ := w008924 D w δ q hq u hsum hL0 hL102 hN.2.2 h31 _ _ _ hl hn hL50
      K1 K2
    have hL60: u 1*nonnegativeMaxNonnegative D δ u = (u 0+u 1) / u 3*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3) := by
      have h1 := hL0 1
      have h3 := hL0 3
      unfold nonnegativeMaxNonnegative
      field_simp
    have hmn := w064732 D hδ hL7 (div_ne_zero (hL0 1) (hL0 3))
      (div_ne_zero hL102 (hL0 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← hL60]; exact hL18))
    rw [← hL60] at hM
    have hH := hfin hM
    have hIs: GamEquivCondition D w δ q (u ∘ ⇑(1: Perm (Fin 4))) (gam_3 D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have hL2 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at hL2
    unfold isUnitIffEval at hL2
    rw [w244418 w _ _ _ _ _ (hL0 1) hL1 (by rw [hH, map_pow]), hR, hjs, hA1] at hL2
    exact lt_irrefl _ hL2
  ·
    have h13: w (u 1) ≤ w (u 3) := w427030 ▸ hle 1
    obtain ⟨σ, hL28, hσ1, hσ2, hL32⟩ : ∃ σ: Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2*Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have hL4: (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hL28]
    have hv1: (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have hL17: (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have hL3: (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hL32]
    have hl: w ((u ∘ σ) 1*(u ∘ σ) 3*subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)^7) ≤
        maxWronskianRatio D w u*w ((u ∘ σ) 1)^2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, hL3, w427030.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq w427030.symm) 2)]
    have hn: w ((u ∘ σ) 2*(u ∘ σ) 3*subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)^7) ≤
        pairedWronskianRatio D w u*w ((u ∘ σ) 1)^2 := by
      have: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, hL17, hL3, w427030.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq w427030.symm) 2)]
    have hsq := w918027 w u hL0 hL1 h23 (u 3) (u 1) (nonnegativeMaxNonnegative D δ u) (Or.inr ⟨rfl, rfl⟩)
    have hL6: smallerPairValuationRatio w u = w (u 1) / w (u 3) := by
      unfold smallerPairValuationRatio
      rw [hL1, h23, max_self, max_self, min_eq_left h13, w427030]
    rw [hL6, w427030, ← map_div₀, ← map_div₀] at hL23
    rw [w427030] at hL8
    have K1 := w158566 hsq (pow_pos (hpos 3) 4) hL8
    have K2 := w415416 (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (hL0 1) (hL0 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hL0 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (hL0 3)])
      hsq hL23
    obtain ⟨hL18, hL41, hfin⟩ := w008924 D w δ q hq (u ∘ σ)
      (by rw [hL4, hv1, hL17, hL3]; linear_combination hsum) (fun i => hL0 (σ i))
      (by rw [hL4, hv1]; exact hL66) (by rw [hL4, hv1, hL3, hL13]; exact hN.2.1)
      (by rw [hv1, hL3]; exact h13) _ _ _ hl hn hL50 (by rw [hv1, hL3]; exact K1)
      (by rw [hL4, hv1, hL3, hL13]; exact K2)
    rw [hL4, hv1, hL3, hL15] at hL18 hL41 hfin
    have h1 := hL0 1
    have h3 := hL0 3
    have hx: u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh: -(u 0+u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hL102) h1
    have hmi := w841806 D hδ hL7 hx hh
    have hL100: -(-(u 0+u 1) / u 1*(u 1 / u 3)) = (u 0+u 1) / u 3 := by field_simp
    have hL82: -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have hL250: w (-(u 0+u 1) / u 1*subringIdentity D (u 1 / u 3)) =
        w (-(u 0+u 1) / u 1*subringIdentity D (u 3 / u 1)) := by
      rw [w264915 D h1 h3, w264915 D h3 h1,
        show subringIdentity D (u 1) - subringIdentity D (u 3) = -(subringIdentity D (u 3) - subringIdentity D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [hL100, hL82, hL250] at hmi
    have hL60: u 3*nonnegativeMaxNonnegative D δ u = -(-(u 0+u 1) / u 1*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)) := by
      unfold nonnegativeMaxNonnegative
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0+u 1) / u 1 *
        jjImpl D δ (-u 3 / u 1) (-(u 0+u 1) / u 1))
      (x := -(-(u 0+u 1) / u 1*jjImpl D δ (u 1 / u 3) ((u 0+u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← hL60]; exact lt_of_le_of_lt hmi (max_lt hL18 hL41))
    rw [← hL60] at hM
    have hH := hfin hM
    have hL46: maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [w427030, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have hL101: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [hL46]
      rfl
    have hep: maxWronskianRatio D w u ≤ maxWronskianRatio D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [hL101, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ maxWronskianRatio D w (u ∘ σ) := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have hL14: pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [hL101, hL101, hL28, hσ1, hσ2, hL32, max_comm]
    have hL22: CondSuccCondition D w (u ∘ σ) := by
      refine ⟨hL14 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [hL4, hv1, hL13]; exact hL13 ▸ hN.2.2
      · rw [hL4, hv1, hL3, hL13]; exact hN.2.1
    have hL2 := hL σ _ (Or.inl ⟨hL22, rfl⟩)
    unfold isUnitIffEval at hL2
    have hL237: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [hL237, hL4, w244418 w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, w427030] at hL2
    exact lt_irrefl _ hL2
theorem w188498 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0: δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1: w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1+δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1+δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1+δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1
theorem w061622 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ h g = - jjImpl D δ g h := by
  unfold jjImpl symbol; ring
theorem w854378 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  unfold jjImpl symbol; ring
theorem w692225 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g g' h: F}
    (hg: g ≠ 0) (hg' : g' ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g) / (g*g')*subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have w503105: 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg: 0 < w (g*g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ w503105]
  have h' : w (δ (g*g') - g*δ g' - g' * δ g) / w (g*g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2*w (subringIdentity D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _
theorem w153793 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (h2: (2: F) ≠ 0) {c h: F} (hc: D c = 0) (hc1: w c = 1)
    (hL106: w (δ c) ≤ w 2) (hh: h ≠ 0): w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have hc0: c ≠ 0 := fun e => by simp [e] at hc1
  have e: jjImpl D δ c h = δ c / c*subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [hc]; field_simp; ring
  have w503105: 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ w503105]
  calc _ ≤ w 2*w (subringIdentity D h) := mul_le_mul_left hL106 _
    _ = _ := mul_comm _ _
theorem w260401 {F: Type} [Field F] (w: Valuation F Γ) {M: Γ} {x y z t: F}
    (hx: w x ≤ M) (hy: w y ≤ M) (hz: w z ≤ M) (ht: w t ≤ M): w (x+y - (z+t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))
theorem w848427 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
theorem w390592 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {g: F} (hg: g ≠ 0): w (subringIdentity D g⁻¹) = w (subringIdentity D g) := by
  have: subringIdentity D g⁻¹ = - subringIdentity D g := by
    unfold subringIdentity; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]
theorem w998151 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {a b: F}
    (ha: a ≠ 0) (hb: b ≠ 0) :
    w (jjImpl D δ (-a) (-b) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hd := w188498 hδ
  have e1 := w692225 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := w692225 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := w153793 D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := w153793 D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [w848427] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := w061622 D δ (-b) a
  have s2 := w061622 D δ a b
  have e: jjImpl D δ (-a) (-b) - jjImpl D δ a b =
      (jjImpl D δ (-a) (-b) - jjImpl D δ (-1) (-b) - jjImpl D δ a (-b))+jjImpl D δ (-1) (-b) -
        ((jjImpl D δ (-b) a - jjImpl D δ (-1) a - jjImpl D δ b a)+jjImpl D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact w260401 w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))
theorem w202582 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {a b: F}
    (ha: a ≠ 0) (hb: b ≠ 0) :
    w (jjImpl D δ b⁻¹ (a*b⁻¹) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hd := w188498 hδ
  have hL91: b⁻¹ ≠ 0 := inv_ne_zero hb
  have w694113 := w692225 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha hL91 hL91
  have hL33 := w692225 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb hL91 ha
  have c := w153793 D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [w390592 D w hb] at w694113
  rw [mul_inv_cancel₀ hb] at hL33
  have hL59 := w061622 D δ (a*b⁻¹) b⁻¹
  have hL248 := w061622 D δ b⁻¹ a
  have hL197 := w061622 D δ a b
  have z := w854378 D δ b⁻¹
  have e: jjImpl D δ b⁻¹ (a*b⁻¹) - jjImpl D δ a b = jjImpl D δ 1 a+0 -
      ((jjImpl D δ (a*b⁻¹) b⁻¹ - jjImpl D δ a b⁻¹ - jjImpl D δ b⁻¹ b⁻¹) +
        (jjImpl D δ 1 a - jjImpl D δ b a - jjImpl D δ b⁻¹ a)) := by
    linear_combination hL59 - hL248 - z - hL197
  rw [e]
  exact w260401 w (c.trans (le_max_left _ _)) (by simp)
    (w694113.trans (le_max_right _ _)) (hL33.trans (le_max_left _ _))
theorem w836861 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ q: F → F} (hq: BoundMaxOfFnData w δ q) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0)
    (hlt: max (w (subringIdentity D g)) (w (subringIdentity D h)) < w (jjImpl D δ g h)) :
    w (natDegreeIdentity D δ q g h) = w (jjImpl D δ g h)^2 := by
  have hL193: w (q g / g^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have hL189: w (q h / h^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY: w (q g / g^2*subringIdentity D h^2+q h / h^2*subringIdentity D g^2+subringIdentity D g*subringIdentity D h) <
      w (jjImpl D δ g h^2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1*w (subringIdentity D h)^2 := mul_le_mul_left hL193 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1*w (subringIdentity D g)^2 := mul_le_mul_left hL189 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have hL170: natDegreeIdentity D δ q g h = jjImpl D δ g h^2 +
      (q g / g^2*subringIdentity D h^2+q h / h^2*subringIdentity D g^2+subringIdentity D g*subringIdentity D h) := by
    unfold natDegreeIdentity; ring
  rw [hL170, Valuation.map_add_eq_of_lt_left w hY, map_pow]
theorem w617205 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w794322 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))
theorem w504894 {A P Q s e p J X Y: Γ} (hA: 0 < A) (hL5: s*e < J)
    (hL257: J*A^4 = A*A*(P*Q)*Y^7) (hs: Q ≤ s*A) (hp: p*A^2 = P*A*X^7)
    (hpe: p ≤ e): X < Y := by
  by_contra h
  have h1: J*A^4 ≤ s*e*A^4 := calc
    J*A^4 = A*A*(P*Q)*Y^7 := hL257
    _ ≤ A*A*(P*Q)*X^7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q*(P*A*X^7)*A := by ac_rfl
    _ = Q*(p*A^2)*A := by rw [hp]
    _ ≤ s*A*(p*A^2)*A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s*p*A^4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s*e*A^4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right hL5 (pow_pos hA 4)) (not_lt.2 h1)
theorem w494672 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u)
    (hV: max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u): w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u := by
  have hs: u 2+u 3 = -(u 0+u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb: w (u 2+u 3) < maxCoordinateValuation w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change maxCoordinateValuation w u = w (u i) at hi
  have hL205: i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hL205 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb
theorem w836226 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) (hV: max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u)
    (hbe: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u) (hL6: smallerPairValuationRatio w u < 1) (hL8: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 < dEqAdd D w δ u)
    (hL5: smallerPairValuationRatio w u*maxWronskianRatio D w u < maxNonnegative D w δ u) (hR: dEqAdd D w δ u = maxNonnegative D w δ u^14) :
    False := by
  have hL7: (2: F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have hL24: 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := w494672 w hu hV
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hL103: smallerPairValuationRatio w u*maxCoordinateValuation w u = max (w (u 0)) (w (u 1)) := by
    unfold smallerPairValuationRatio; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ hL24.ne']
  have hs: u 2+u 3 = -(u 0+u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with w112074
  set b := u 1 / u 3 with w749989
  have ha: a ≠ 0 := div_ne_zero (hL0 0) (hL0 3)
  have hb: b ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL216: u 3 / u 1 = b⁻¹ := by rw [w749989, inv_div]
  have hL234: u 0 / u 1 = a*b⁻¹ := by
    rw [w112074, w749989, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (hL0 3)]
  set Y := w (jjImpl D δ b⁻¹ (a*b⁻¹)) with hY
  have hjs: maxNonnegative D w δ u*maxCoordinateValuation w u^4 = maxCoordinateValuation w u*maxCoordinateValuation w u*(w (u 0)*w (u 1))*Y^7 := by
    have hnx: maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [existsFrameFlat] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc maxCoordinateValuation w u = w (existsFrameFlat u 0) := by simp [existsFrameFlat, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (existsFrameFlat u i)) (Finset.mem_univ 0)
    unfold maxNonnegative
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold matrixIdentityEqToP
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 hL24.ne')]
    have c0: existsFrameFlat u 0 = u 2 := rfl
    have c1: existsFrameFlat u 1 = u 3 := rfl
    have c2: existsFrameFlat u 2 = u 0 := rfl
    have hL80: existsFrameFlat u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, hL80, hL216, hL234, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have hL163: w (subringIdentity D a) < Y := by
    refine w504894 hL24 hL5 hjs (by rw [hL103]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hL24.ne'), map_mul, map_mul, map_pow, hu3]
  have hL240: w (subringIdentity D b) < Y := by
    have hL227: maxNonnegative D w δ u*maxCoordinateValuation w u^4 = maxCoordinateValuation w u*maxCoordinateValuation w u*(w (u 1)*w (u 0))*Y^7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine w504894 hL24 hL5 hL227 (by rw [hL103]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hL24.ne'), map_mul, map_mul, map_pow, hu3]
  have hM: max (w (subringIdentity D a)) (w (subringIdentity D b)) < Y := max_lt hL163 hL240
  have hab: w (jjImpl D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (w202582 D hδ hL7 ha hb) hM
  have hnab: w (jjImpl D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (w998151 D hδ hL7 ha hb) hM
  have hL87: w (natDegreeIdentity D δ q (-a) (-b)) = Y^2 := by
    rw [w836861 D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [w848427, w848427, hnab]
    exact hM
  let σ: Perm (Fin 4) := swap 0 1*swap 0 2
  have hs0: σ 0 = 2 := by decide
  have hs1: σ 1 = 0 := by decide
  have hL69: σ 2 = 1 := by decide
  have hL62: σ 3 = 3 := by decide
  have hL4: (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1: (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have hL17: (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, hL69]
  have hL3: (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, hL62]
  have hL42 := w617205 hu σ
  have hL46: maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := w794322 w u σ
  have hnot: ∀ v' : Fin 4 → F, SubMatrixRelEqCases D v' → w (v' 0+v' 1) = maxCoordinateValuation w v' → ¬ CondSuccCondition D w v' := by
    intro v' hv' he hN'
    have hpos: 0 < maxCoordinateValuation w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := w329956 D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have hL239: ∀ i, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro i
    have hL112: SubMatrixRelEqCases D (toFunInvFun i (u ∘ σ)) := w617205 hL42 _
    have hnt: maxCoordinateValuation w (toFunInvFun i (u ∘ σ)) = maxCoordinateValuation w u := by unfold toFunInvFun; rw [w794322, hL46]
    fin_cases i
    · refine hnot _ hL112 ?_
      rw [hnt]
      show w ((u ∘ σ) 0+(u ∘ σ) 1) = maxCoordinateValuation w u
      rw [hL4, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ hL112 ?_
      rw [hnt]
      show w ((u ∘ σ) 0+(u ∘ σ) 2) = maxCoordinateValuation w u
      rw [hL4, hL17]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0+(u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [hL4, hL3, hv1, hs, Valuation.map_neg, hbe, hL103] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs: GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨hL239, Or.inl ⟨by rw [hL46, hL4, hu2], rfl⟩⟩
  have hL2 := hL σ _ hIs
  have hL90: prodMemF D δ q (u ∘ σ) = natDegreeIdentity D δ q (-a) (-b) := by
    unfold prodMemF; rw [hv1, hL17, hL3, neg_div, neg_div]
  refine absurd hL2 (not_lt.2 ?_)
  rw [hR]
  unfold isUnitIffEval
  rw [hL90, Fin.prod_univ_four, hL4, hv1, hL17, hL3]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hL87, map_mul, map_mul, map_mul, hu2, hu3]
  have key: (maxCoordinateValuation w u*w (u 0)*w (u 1)*maxCoordinateValuation w u)^2*(Y^2 / maxCoordinateValuation w u)^7 / maxCoordinateValuation w u =
      maxNonnegative D w δ u^2 := by
    have w376869: maxCoordinateValuation w u^8 ≠ 0 := pow_ne_zero 8 hL24.ne'
    apply mul_right_cancel₀ w376869
    rw [div_pow, ← mul_div_assoc, div_div, show maxCoordinateValuation w u^7*maxCoordinateValuation w u = maxCoordinateValuation w u^8 by
      rw [← pow_succ], div_mul_cancel₀ _ w376869, show maxNonnegative D w δ u^2*maxCoordinateValuation w u^8 =
      (maxNonnegative D w δ u*maxCoordinateValuation w u^4)^2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]
theorem w508252 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (x: F): w (δ (-x)+δ x) ≤ w 2*w x := by
  have h0: δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have: δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e: δ (-x)+δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h
theorem w573084 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y: F}
    (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have key: jjImpl D δ (-x) (-y) - jjImpl D δ x y =
      (δ (-y)+δ y) / (2*y)*subringIdentity D x - (δ (-x)+δ x) / (2*x)*subringIdentity D y := by
    unfold jjImpl symbol subringIdentity
    simp only [map_neg]
    field_simp
    ring
  have hb: ∀ z: F, z ≠ 0 → w ((δ (-z)+δ z) / (2*z)) ≤ 1 := by
    intro z hz
    have hp: 0 < w (2*z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact w508252 hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)
theorem w744291 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w758867 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q) (hL: SubmoduleCondition D w δ q u)
    (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) (hV: max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u)
    (hbe: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u) (hL6: smallerPairValuationRatio w u < 1) (hL8: (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 < dEqAdd D w δ u)
    (hL5: smallerPairValuationRatio w u*maxWronskianRatio D w u < maxNonnegative D w δ u) (hR: dEqAdd D w δ u = maxNonnegative D w δ u^14) :
    False := by
  have hs: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL55: w (u 2) < maxCoordinateValuation w u := lt_of_le_of_lt (le_max_left _ _) hV
  have hL58: w (u 3) < maxCoordinateValuation w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hL162: maxCoordinateValuation w u = w (u i) := hi
  have h0: w (u 0) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1: w (u 1) < maxCoordinateValuation w u := by
      have e: u 1 = -(u 0+u 2+u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hL55) hL58
    have: w (u i) < maxCoordinateValuation w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact hL55
      · exact hL58
    exact (ne_of_lt this) hL162.symm
  have h1: w (u 1) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have hL251: w (u 0) < maxCoordinateValuation w u := by
      have e: u 0 = -(u 1+u 2+u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hL55) hL58
    exact absurd h0 (ne_of_lt hL251)
  have hL238: ∀ j, ¬ CondSuccCondition D w (toFunInvFun j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [toFunInvFun] using hj)
    · simp [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hL55)] at h2'
      exact absurd (lt_trans h2' hL55) (by rw [h0]; exact lt_irrefl _)
    · simp [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hL58)] at h2'
      exact absurd (lt_trans h2' hL58) (by rw [h0]; exact lt_irrefl _)
  have hjs: maxNonnegative D w δ u = matrixIdentityEqToP D w δ u := by
    simp only [maxNonnegative, hN, h0, ↓reduceIte]
  have hA: 0 < maxCoordinateValuation w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have hL47: maxCoordinateValuation w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have w187560: 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have hL265: 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0: 0 < m := lt_of_lt_of_le w187560 (le_max_left _ _)
  have hL45: smallerPairValuationRatio w u = m / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk: matrixIdentityEqToP D w δ u =
      w (u 2)*w (u 3)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 / maxCoordinateValuation w u^2 := by
    unfold matrixIdentityEqToP
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp: ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : smallerPairValuationRatio w u*maxWronskianRatio D w u < matrixIdentityEqToP D w δ u := hjs ▸ hL5
  have step: ∀ i j x, w (u i)*w (u j) = maxCoordinateValuation w u*x →
      m*x*w (subringIdentity D (u i / u j))^7 <
        w (u 2)*w (u 3)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (smallerPairValuationRatio w u)) (hpp i j)) hJ'
    have e1: smallerPairValuationRatio w u*pp D w u i j = m*x*w (subringIdentity D (u i / u j))^7 / maxCoordinateValuation w u^2 := by
      unfold pp
      rw [hL45, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2: 0 < maxCoordinateValuation w u^2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have hL71: w (subringIdentity D (u 1 / u 3)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m*w (u 3)*w (subringIdentity D (u 1 / u 3))^7 <
        m*w (u 3)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hL51: w (subringIdentity D (u 2 / u 1)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m*w (u 2)*w (subringIdentity D (u 2 / u 1))^7 <
        m*w (u 2)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hL150: w (subringIdentity D (u 2 / u 3)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e: u 2 / u 3 = u 2 / u 1*(u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (subringIdentity D (u 2 / u 3)) = w (subringIdentity D (u 2 / u 1)+subringIdentity D (u 1 / u 3)) := by
          rw [e, w744291 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w hL51 hL71
  have hL7: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon: ∀ x y: F, subringIdentity D (-x / y) = subringIdentity D (x / y) := by
    intro x y; unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
  have hL156: w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := w573084 D hδ hL7 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt hL71 hL150)
    rw [neg_div, neg_div]
    calc _ = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3) +
          (jjImpl D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - jjImpl D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb: ∀ x: F, x ≠ 0 → w (q x / x^2) ≤ 1 := by
    intro x hx
    have hp: 0 < w (x^2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have hL87: w (prodMemF D δ q u) = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^2 := by
    set w271445 := w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (subringIdentity D (-u 1 / u 3)) < w271445 := (hon _ _).symm ▸ hL71
    have hb' : w (subringIdentity D (-u 2 / u 3)) < w271445 := (hon _ _).symm ▸ hL150
    have hg: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have hL214: 0 < w271445 := lt_of_le_of_lt zero_le hL71
    have sq: ∀ a b: Γ, a < w271445 → b < w271445 → a*b < w271445^2 := fun a b ha hb => by
      rw [pow_two]
      calc a*b ≤ a*w271445 := mul_le_mul' le_rfl hb.le
        _ < w271445*w271445 := mul_lt_mul_of_pos_right ha hL214
    unfold prodMemF natDegreeIdentity
    rw [show ∀ a b c d: F, a+b+c+d = a+(b+c+d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, hL156]
    rw [Valuation.map_pow, hL156]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs: GamEquivCondition D w δ q u (prodMemF D δ q u / u 0) := Or.inr ⟨hL238, Or.inl ⟨h0, rfl⟩⟩
  have hL2 := hL (Equiv.refl _) _ hIs
  have hL37: isUnitIffEval w u (prodMemF D δ q u / u 0) = dEqAdd D w δ u := by
    rw [hR, hjs]
    unfold isUnitIffEval matrixIdentityEqToP
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, hL87, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (hL37 ▸ hL2)
theorem w880236 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u): u 0+u 1+u 2+u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq
theorem w046069 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w678566 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u): 0 < maxCoordinateValuation w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (w046069 w u 0)
theorem w107252 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (hA: 0 < maxCoordinateValuation w u) :
    smallerPairValuationRatio w u*maxCoordinateValuation w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold smallerPairValuationRatio; exact div_mul_cancel₀ _ hA.ne'
theorem w143946 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (hA: 0 < maxCoordinateValuation w u) :
    smallerPairValuationRatio w u ≤ 1 := by
  unfold smallerPairValuationRatio
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (w046069 w u 0) (w046069 w u 1))
theorem w329787 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u): 0 < smallerPairValuationRatio w u := by
  have hA := w678566 w hu
  unfold smallerPairValuationRatio
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))
theorem w332317 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u): w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u := by
  rw [w107252 w u (w678566 w hu)]
  have h23: u 0+u 1 = -(u 2+u 3) := by linear_combination w880236 hu
  have hb: w (u 0+u 1) = w (u 2+u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold CondSuccCondition at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0+u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0+u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0+u 1) := max_eq_left h1
    · have h3: w (u 3) ≤ w (u 2+u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2+u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2+u 3) := max_eq_left h3
theorem w855851 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (hnn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u): smallerPairValuationRatio w u < 1 := by
  have hA := w678566 w hu
  refine lt_of_le_of_ne (w143946 w u hA) fun h1 => ?_
  have hb := w332317 w hu hnn hN
  rw [h1, one_mul] at hb
  have key := w329956 D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))
theorem w434964 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (hA: 0 < maxCoordinateValuation w u)
    (h: smallerPairValuationRatio w u < 1): max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u ∨ max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u := by
  unfold smallerPairValuationRatio at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h
theorem w742103 {E N s: Γ} (hL264: 0 < E) (h: (E*N)^7 < (s*E)^14): N < s^2*E := by
  have h' : (E*N)^7 < (E*(s^2*E))^7 := by
    rw [show (E*(s^2*E))^7 = (s*E)^14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''
theorem w186539 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (hN: CondSuccCondition D w u) (h13: w (u 1) = w (u 3)) :
    ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 ≤ (maxWronskianRatio D w u*pairedWronskianRatio D w u)^7 := by
  have hA := w678566 w hu
  have hL15: u 0+u 1 = -(u 2+u 3) := by linear_combination w880236 hu
  have hb: w (u 0+u 1) = w (u 2+u 3) := by rw [hL15, Valuation.map_neg]
  have hL1: w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0+u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23: w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2+u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA: maxCoordinateValuation w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (w046069 w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact hL1.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have hL6: smallerPairValuationRatio w u = 1 := by
    have hL0: w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold smallerPairValuationRatio
    rw [hnA, hL1, h23, ← h13, max_self, min_self, div_self hL0]
  rw [hL6, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (maxWronskianRatio D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := w329956 D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (pairedWronskianRatio D w u)]
  exact key
end w526036
theorem w658012: w709921 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have hL20 := hS K F D u hu w δ q h2 hδ hq
  have hL12: dEqAdd D w δ u = maxNonnegative_2 D w δ u := hL20.2.2 hnn
  have hL24 := w526036.w678566 w hu
  have hE: 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hnn
  have hs1: smallerPairValuationRatio w u ≤ 1 := w526036.w143946 w u hL24
  have hs0: 0 < smallerPairValuationRatio w u := w526036.w329787 w hu
  unfold Arithmetic.LevelSeven.maxNonnegative_2 at hL12
  set R := dEqAdd D w δ u with w726349
  set E := maxWronskianRatio D w u with w730890
  set N := pairedWronskianRatio D w u with w902749
  set s := smallerPairValuationRatio w u with w039754
  set J := maxNonnegative D w δ u with w094489
  set b := w (u 0+u 1) with w860044
  set A := maxCoordinateValuation w u with w948971
  have hL161: (E*N)^7 ≤ R := hL12 ▸ le_max_of_le_left (le_max_left _ _)
  have hL97: ((b / A)^7*E^2 / s^5)^7 ≤ R := hL12 ▸ le_max_of_le_left (le_max_right _ _)
  have hL221: (s*E)^6*J^8 ≤ R := hL12 ▸ le_max_of_le_right (le_max_left _ _)
  have hL149: J^14 ≤ R := hL12 ▸ le_max_of_le_right (le_max_right _ _)
  have hL8: (E*N)^7 < R := by
    by_contra hc
    have hL35: R = (E*N)^7 := le_antisymm (not_lt.1 hc) hL161
    by_cases hN: CondSuccCondition D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact w526036.w097956 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hL35
      · exact w526036.w668948 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hL35
      · exact w526036.w635691 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hL35
    · have hbe := w526036.w332317 w hu hnn hN
      have hslt := w526036.w855851 w hu hnn hN
      rcases w526036.w434964 w u hL24 hslt with hV | hV
      · exact w526036.w352220 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hL35
      · exact w526036.w712896 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hL35
  have hL137: ∀ X: Γ, ((b / A)^7*E^2 / s^5)^7 ≤ X → (s*E)^6*J^8 ≤ X →
      J^14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have: R ≤ max ((E*N)^7) X := by
      rw [hL12]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le hL8 h) (lt_irrefl _)
    · exact h
  by_cases hN: CondSuccCondition D w u
  ·
    have hL23: ((b / A)^7*E^2 / s^5)^7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact w526036.w838605 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hL8
          (le_antisymm (not_lt.1 hc) hL97)
      · exact lt_of_le_of_lt (w526036.w186539 w hu hN h) hL8
      · by_contra hc
        exact w526036.w908418 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hL8
          (le_antisymm (not_lt.1 hc) hL97)
    have hL5: J < s*E := by
      by_contra hc
      push Not at hc
      refine w526036.w810916 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hL8 hL23 hc
        (le_antisymm ?_ hL149)
      have hL253: (s*E)^6*J^8 ≤ J^14 := by
        rw [show J^14 = J^6*J^8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have: R ≤ max (max ((E*N)^7) (((b / A)^7*E^2 / s^5)^7)) (J^14) := by
        rw [hL12]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right hL253) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt hL8 hL23) h) (lt_irrefl _)
      · exact h
    have hL200: J^14 ≤ (s*E)^6*J^8 := by
      rw [show J^14 = J^6*J^8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hL5.le 6) le_rfl
    have hL126: R = (s*E)^6*J^8 := by
      refine le_antisymm ?_ hL221
      have: R ≤ max (max ((E*N)^7) (((b / A)^7*E^2 / s^5)^7)) ((s*E)^6*J^8) := by
        rw [hL12]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right hL200))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt hL8 hL23) h) (lt_irrefl _)
      · exact h
    have hL107: (s*E)^6*J^8 ≤ (s*E)^14 := by
      rw [show (s*E)^14 = (s*E)^6*(s*E)^8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL5.le 8)
    refine ⟨w526036.w742103 hE (lt_of_lt_of_le hL8 (hL126 ▸ hL107)), fun h => absurd hN h,
      fun _ => ⟨hL126, hL5, hL8, hL23⟩⟩
  ·
    have hbe: b = s*A := w526036.w332317 w hu hnn hN
    have hslt := w526036.w855851 w hu hnn hN
    have hL94: ((b / A)^7*E^2 / s^5)^7 = (s*E)^14 := by
      rw [hbe, mul_div_cancel_right₀ _ hL24.ne']
      have h7: s^7*E^2 / s^5 = (s*E)^2 := by
        rw [show s^7*E^2 = s^5*(s*E)^2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have hL5: J ≤ s*E := by
      by_contra hc
      push Not at hc
      have hlt: (s*E)^14 < J^14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR: R = J^14 := by
        refine le_antisymm (hL137 _ (hL94 ▸ hlt.le) ?_ le_rfl) hL149
        rw [show J^14 = J^6*J^8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases w526036.w434964 w u hL24 hslt with hV | hV
      · exact w526036.w836226 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hL8 hc hR
      · exact w526036.w758867 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hL8 hc hR
    have hL35: R = (s*E)^14 := by
      refine le_antisymm (hL137 _ hL94.le ?_ (pow_le_pow_left₀ zero_le hL5 14)) (hL94 ▸ hL97)
      rw [show (s*E)^14 = (s*E)^6*(s*E)^8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL5 8)
    exact ⟨w526036.w742103 hE (hL35 ▸ hL8), fun _ => ⟨hslt, hL35⟩, fun h => absurd h hN⟩
end Arithmetic.LevelSeven
end
end
end
