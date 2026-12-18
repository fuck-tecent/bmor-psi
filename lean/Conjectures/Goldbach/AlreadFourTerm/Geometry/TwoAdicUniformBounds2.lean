import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Geometry.TwoAdicUniformBounds1

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M71748 · FourTermFunctionFields.GetCondition -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace TwoAdicBounds
namespace w217165
theorem w414840 {X s Θ two: Γ} (hX: X ≤ max (two^7*Θ^4 / s^3) (Θ^7))
    (h1: Θ ≤ s) (h2: Θ ≤ two) (h0: Θ ≠ 0) (h21: two < 1): X^2 ≤ two^7 := by
  have hL18: Θ ≤ 1 := h2.trans h21.le
  have hs: 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA: two^7*Θ^4 / s^3 ≤ two^7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ^4 = Θ^3*Θ := pow_succ _ _
      _ ≤ s^3*1 := mul_le_mul' (pow_le_pow_left' h1 3) hL18
      _ = s^3 := mul_one _
  have hX' : X ≤ two^7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have hL225: two^7 ≤ 1 := pow_le_one' h21.le 7
  calc X^2 = X*X := sq X
    _ ≤ two^7*1 := mul_le_mul' hX' (hX'.trans hL225)
    _ = two^7 := mul_one _
theorem w410818 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (δ: F → F) (v: Fin 4 → F)
    (h: S.w d ((v 0 / v 1)^2*w721339 D δ v^14) ≤ max (S.w d 2^7) (S.w d (v 0 / v 1)^2)) :
    S.finsuppStrictBound ((v 0 / v 1)^2*w721339 D δ v^14) ≤ max (S.finsuppStrictBound 2^7) (S.finsuppStrictBound (v 0 / v 1)^2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact w008768 S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact w008768 S d h)
theorem w550611 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (δ: F → F) (v: Fin 4 → F)
    (hv1: v 1 ≠ 0) (he: S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1)) (h21: S.finsuppStrictBound 2 < 1)
    (h: S.w d ((v 0 / v 1)^2*w721339 D δ v^14) ≤ max (S.w d 2^7) (S.w d (v 0 / v 1)^2)) :
    S.finsuppStrictBound (w721339 D δ v) ≤ 1 := by
  have h' := w410818 S d δ v h
  have e1: S.finsuppStrictBound (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))
theorem w896804 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w: Valuation F Γ} (v: Fin 4 → F) {Θ: Γ} (hv1: v 1 ≠ 0)
    (he: w (v 0) = w (v 1)) (h21: w 2 < 1) (h1: Θ ≤ w (v 1 / v 3)) (h2: Θ ≤ w 2)
    (h0: Θ ≠ 0) (hG: w (v 0 / v 1*w563421 D v^7) ≤
      max (w 2^7*Θ^4 / w (v 1 / v 3)^3) (Θ^7)): w (w563421 D v) < 1 := by
  have h := w414840 hG h1 h2 h0 h21
  have e1: w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7: (1: Γ) ≤ w 2^7 := by
    calc (1: Γ) = 1^(7*2) := (one_pow _).symm
      _ ≤ w (w563421 D v)^(7*2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))
theorem w080766 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    {Θ: Γ} (w503105: S.finsuppStrictBound 2 ≠ 0) (h21: S.finsuppStrictBound 2 < 1) (h1: Θ ≤ S.finsuppStrictBound (v 1 / v 3))
    (h2: Θ ≤ S.finsuppStrictBound 2) (h0: Θ ≠ 0)
    (hG: S.finsuppStrictBound (v 0 / v 1*w563421 D v^7) ≤
      max (S.finsuppStrictBound 2^7*Θ^4 / S.finsuppStrictBound (v 1 / v 3)^3) (Θ^7))
    (hd: S.w d ((v 0 / v 1)^2*w721339 D (S.δ d) v^14) ≤
      max (S.w d 2^7) (S.w d (v 0 / v 1)^2)) :
    S.finsuppStrictBound ((v 0 / v 1)^2*w721339 D S.δ0 v^14) ≤ max (S.finsuppStrictBound 2^7) (S.finsuppStrictBound (v 0 / v 1)^2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := w410818 S d (S.δ d) v hd
  have hT := w414840 hG h1 h2 h0 h21
  have hj := w609094 D φ w503105 hc v w573381
  have hj' : S.finsuppStrictBound (w721339 D S.δ0 v) ≤ max (S.finsuppStrictBound (w721339 D (S.δ d) v)) (max 1 (S.finsuppStrictBound (w563421 D v))) := by
    have e: w721339 D S.δ0 v = w721339 D (S.δ d) v - (w721339 D (S.δ d) v - w721339 D S.δ0 v) := by ring
    rw [e]
    exact (S.finsuppStrictBound.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7*2 = 14 from rfl] at hT
  exact w028472 hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)
theorem w527600 {K F: Type} [Field F] {w: Valuation F Γ} [Field K]
    [Algebra K F] {D: Derivation K F F} {δ: F → F} (v: Fin 4 → F) (h: w (w721339 D δ v) ≤ 1) :
    w ((v 0 / v 1)^2*w721339 D δ v^14) ≤ max (w 2^7) (w (v 0 / v 1)^2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))
theorem w694820 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (f: Fin 4 → Fin 4) (hf: Function.Surjective f): maxCoordinateValuation w (v ∘ f) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)
theorem w605359 {F: Type} (v: Fin 4 → F) :
    existsFrameFlat v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl
theorem w612820 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
  rw [w605359]
  exact w694820 w v _ (by decide)
theorem w645652 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (i: Fin 4): w (v i) ≤ maxCoordinateValuation w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
theorem w308986 {F: Type} [Field F] (w: Valuation F Γ) {a b: F}
    (h: w (a+b) < w a): w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)
theorem w256922 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F}
    (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  by_contra hc
  exact absurd (w008768 S d (not_lt.1 hc)) (not_le.2 hgh)
theorem w607185 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL2: ¬ w (u 1) < w (u 0)) (h23: ¬ w (u 3) < w (u 2)): w859662 w u = u := by
  unfold w859662; rw [if_neg hL2, if_neg h23]; rfl
theorem w725742 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL2: w (u 1) < w (u 0)) (h23: ¬ w (u 3) < w (u 2)): w859662 w u = u ∘ swap 0 1 := by
  unfold w859662; rw [if_pos hL2, if_neg h23]; rfl
theorem w594029 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL2: ¬ w (u 1) < w (u 0)) (h23: w (u 3) < w (u 2)): w859662 w u = u ∘ swap 2 3 := by
  unfold w859662; rw [if_neg hL2, if_pos h23]; rfl
theorem w282414 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (h23: ¬ w (u 3) < w (u 2)): w859662 w u 3 = u 3 := by
  unfold w859662; rw [if_neg h23]; split_ifs <;> rfl
theorem w463527 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (h23: w (u 3) < w (u 2)): w859662 w u 3 = u 2 := by
  unfold w859662; rw [if_pos h23]; split_ifs <;> rfl
theorem w306072 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    w859662 w (existsFrameFlat u) = existsFrameFlat (w859662 w u) := by
  have e0: existsFrameFlat u 0 = u 2 := rfl
  have e1: existsFrameFlat u 1 = u 3 := rfl
  have e2: existsFrameFlat u 2 = u 0 := rfl
  have w694113: existsFrameFlat u 3 = u 1 := rfl
  unfold w859662
  rw [e0, e1, e2, w694113]
  funext i
  split_ifs <;> fin_cases i <;> rfl
theorem w877436 {F: Type} (v: Fin 4 → F): existsFrameFlat (existsFrameFlat v) = v := by
  funext i; fin_cases i <;> rfl
theorem w362180 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (hs: u 0+u 1+u 2+u 3 = 0) (w503105: S.finsuppStrictBound 2 ≠ 0) {Θ: Γ} (hΘ: Θ ≠ 0)
    (hL21: Θ ≤ S.finsuppStrictBound 2) (hc0: S.finsuppStrictBound (u 2+u 3) < maxCoordinateValuation S.finsuppStrictBound u)
    (hL78: S.w d (u 0+u 1) < maxCoordinateValuation (S.w d) u) (hL133: S.w d (u 2+u 3) < maxCoordinateValuation (S.w d) u)
    (hL118: SubDegLowFlagData D (S.w d) (S.δ d) (w859662 (S.w d) u) Θ)
    (hL187: SubDegLowFlagData D (S.w d) (S.δ d) (existsFrameFlat (w859662 (S.w d) u)) Θ)
    (hG: ∀ b ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      S.finsuppStrictBound (b 0 / b 1*w563421 D b^7) ≤ max (S.finsuppStrictBound 2^7*Θ^4 / S.finsuppStrictBound (b 1 / b 3)^3) (Θ^7))
    (hF: ∀ b ∈ [w859662 S.finsuppStrictBound u, existsFrameFlat (w859662 S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      Θ ≤ S.finsuppStrictBound (b 1 / b 3))
    (hL62: S.finsuppStrictBound (w859662 S.finsuppStrictBound u 3) = maxCoordinateValuation S.finsuppStrictBound (w859662 S.finsuppStrictBound u)) :
    S.finsuppStrictBound ((w859662 S.finsuppStrictBound u 0 / w859662 S.finsuppStrictBound u 1)^2*w721339 D S.δ0 (w859662 S.finsuppStrictBound u)^14) ≤
      max (S.finsuppStrictBound 2^7) (S.finsuppStrictBound (w859662 S.finsuppStrictBound u 0 / w859662 S.finsuppStrictBound u 1)^2) := by
  have h21: S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc: ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap: IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hL96 := hG _ (by simp) hL62
  have hFc := hF _ (by simp) hL62
  have hL282 := hG (existsFrameFlat (w859662 S.finsuppStrictBound u)) (by simp)
  have hFa := hF (existsFrameFlat (w859662 S.finsuppStrictBound u)) (by simp)
  have hL218: ∀ a b: Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have hL165: ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by
    intro hP
    rw [w463527 _ _ hP, w859662, w694820 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at hL62
    rw [S.finsuppStrictBound.map_add_eq_of_lt_left hP, hL62] at hc0
    exact lt_irrefl _ hc0
  have hL207: S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    have := hL62
    rw [w282414 _ _ hL165, w859662, w694820 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have hL194: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    apply w308986 S.finsuppStrictBound (a := u 3)
    rw [add_comm, hL207]; exact hc0
  by_cases hfd: S.w d (u 3) = maxCoordinateValuation (S.w d) u
  ·
    have hL240: S.w d (u 2) = S.w d (u 3) := by
      apply w308986 (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact hL133
    have hL114: ¬ S.w d (u 3) < S.w d (u 2) := by rw [hL240]; exact lt_irrefl _
    by_cases hL120: S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0)
    · have hL80 := w256922 S d hL120
      rw [w725742 _ _ hL120 hL165] at hL96 hFc ⊢
      rw [w725742 _ _ hL80 hL114] at hL118
      have hd := (hL118 (by
        rw [w694820 _ _ _ (hL218 0 1)]; exact hfd)).2.2.2.1
      exact w080766 S d _ (fun i => hu _) w503105 h21 hFc hL21 hΘ hL96 hd
    · rw [w607185 _ _ hL120 hL165] at hL96 hFc ⊢
      by_cases hL80: S.w d (u 1) < S.w d (u 0)
      ·
        have he: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
          rcases lt_trichotomy (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) with hl | he | hg
          · exact absurd (w256922 S d hl) (not_lt.2 hL80.le)
          · exact he
          · exact absurd hg hL120
        rw [w725742 _ _ hL80 hL114] at hL118
        have hd := (hL118 (by
          rw [w694820 _ _ _ (hL218 0 1)]; exact hfd)).2.2.2.1
        have hj := w550611 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 0) from he.symm) h21 hd
        have ht := w896804 u (hu 1) he h21 hFc hL21 hΘ hL96
        exact w527600 u (w513362 D hap φ w503105 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [w607185 _ _ hL80 hL114] at hL118
        have hd := (hL118 hfd).2.2.2.1
        exact w080766 S d _ hu w503105 h21 hFc hL21 hΘ hL96 hd
  ·
    have hL110: S.w d (u 0) = maxCoordinateValuation (S.w d) u ∧ S.w d (u 1) = maxCoordinateValuation (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : maxCoordinateValuation (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := w308986 (S.w d) (a := u 0) (b := u 1)
          (by rw [← show maxCoordinateValuation (S.w d) u = S.w d (u 0) from hi']; exact hL78)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := w308986 (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show maxCoordinateValuation (S.w d) u = S.w d (u 1) from hi']; exact hL78)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := w308986 (S.w d) (a := u 2) (b := u 3)
          (by rw [← show maxCoordinateValuation (S.w d) u = S.w d (u 2) from hi']; exact hL133)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have hL109: ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u 3) := by
      have hL486: ∀ j, S.finsuppStrictBound (u j) ≤ S.finsuppStrictBound (u 3) := fun j => hL207 ▸ w645652 _ _ j
      have hL72: ∀ j, S.w d (u j) = maxCoordinateValuation (S.w d) u → S.finsuppStrictBound (u j) = S.finsuppStrictBound (u 3) := fun j hj =>
        le_antisymm (hL486 j) (w008768 S d
          (hj ▸ w645652 (S.w d) u 3))
      intro i; fin_cases i
      · exact hL72 0 hL110.1
      · exact hL72 1 hL110.2
      · exact hL194
      · rfl
    have hL120: ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by
      rw [hL109 0, hL109 1]; exact lt_irrefl _
    have hL80: ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [hL110.1, hL110.2]; exact lt_irrefl _
    rw [w607185 _ _ hL120 hL165] at hL96 hFc hL282 hFa ⊢
    have hL324: S.finsuppStrictBound (existsFrameFlat u 3) = maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat u) := by
      rw [w612820, ← hL207]; exact hL109 1
    have hL363 := hL282 hL324
    have hL388 := hFa hL324
    have hL485: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := (hL109 0).trans (hL109 1).symm
    have hL315 := w896804 (existsFrameFlat u) (hu 3) hL194 h21 hL388 hL21 hΘ hL363
    have htu := w896804 u (hu 1) hL485 h21 hFc hL21 hΘ hL96
    suffices hL368: S.finsuppStrictBound (w721339 D S.δ0 (existsFrameFlat u)) ≤ 1 by
      refine w527600 u ?_
      exact ((w699042 D hap w503105 u hu hs hL109 htu.le).1).trans (max_le le_rfl hL368)
    by_cases hL114: S.w d (u 3) < S.w d (u 2)
    · rw [w594029 _ _ hL80 hL114] at hL187
      have hd := (hL187 (by
        rw [w612820, w694820 _ _ _ (hL218 2 3)]
        exact hL110.2)).2.2.2.1
      have hj := w550611 S d (S.δ d) (existsFrameFlat (u ∘ swap 2 3)) (hu _)
        (show S.finsuppStrictBound (u 3) = S.finsuppStrictBound (u 2) from hL194.symm) h21 hd
      exact w513362 D hap φ w503105 hc (existsFrameFlat u) (existsFrameFlat (u ∘ swap 2 3))
        (fun i => by
        rw [w605359]; exact hu _) (fun i => by
        rw [w605359]; exact hu _) rfl rfl rfl hL315 hj
    · rw [w607185 _ _ hL80 hL114] at hL187
      have hd := (hL187 (by rw [w612820]; exact hL110.2)).2.2.2.1
      have hj := w550611 S d (S.δ d) (existsFrameFlat u) (hu _)
        (show S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) from hL194) h21 hd
      exact w861240 D φ w503105 hc (existsFrameFlat u) (fun i => by
        rw [w605359]; exact hu _) hL315.le hj
theorem w074243: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        (C.S y).finsuppStrictBound ((b 0 / b 1)^2*w721339 D (C.S y).δ0 b^14) ≤ max ((C.S y).finsuppStrictBound 2^7) ((C.S y).finsuppStrictBound (b 0 / b 1)^2) := by
  intro hL248 hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1 b hb h3
  have hE := w819268 hL248 hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hL466 := w859056 hL248 hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hL317 := w139170 hL248 hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  obtain ⟨-, hL78, hL25, hL29⟩ := h1
  have hu := hL1.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by have := hL1.eq; rwa [Fin.sum_univ_four] at this
  have hL132: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have w503105: (C.S y).finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hL132
  have hL13: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
  have hc0: (C.S y).finsuppStrictBound (u 2+u 3) < maxCoordinateValuation (C.S y).finsuppStrictBound u := by
    rw [hL13, Valuation.map_neg]; exact hE.1
  have hL133: (C.S y).w d (u 2+u 3) < maxCoordinateValuation ((C.S y).w d) u := by
    rw [hL13, Valuation.map_neg]; exact hL78
  have hF' := fun b hb h => (hL466.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact w362180 (C.S y) d u hu hsum w503105 hΘ h2 hc0 hL78 hL133 hL25 hL29 hL317 hF' h3
  · have hua: ∀ i, existsFrameFlat u i ≠ 0 := fun i => by rw [w605359]; exact hu _
    have hsa: existsFrameFlat u 0+existsFrameFlat u 1+existsFrameFlat u 2+existsFrameFlat u 3 = 0 := by
      show u 2+u 3+u 0+u 1 = 0
      linear_combination hsum
    have hL417: (C.S y).finsuppStrictBound (existsFrameFlat u 2+existsFrameFlat u 3) < maxCoordinateValuation (C.S y).finsuppStrictBound (existsFrameFlat u) := by
      rw [w612820]; exact hE.1
    have hL436: (C.S y).w d (existsFrameFlat u 0+existsFrameFlat u 1) < maxCoordinateValuation ((C.S y).w d) (existsFrameFlat u) := by
      rw [w612820]; exact hL133
    have hL397: (C.S y).w d (existsFrameFlat u 2+existsFrameFlat u 3) < maxCoordinateValuation ((C.S y).w d) (existsFrameFlat u) := by
      rw [w612820]; exact hL78
    have hmem: ∀ b, b ∈ [w859662 (C.S y).finsuppStrictBound (existsFrameFlat u), existsFrameFlat (w859662 (C.S y).finsuppStrictBound (existsFrameFlat u))] →
        b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)] := by
      intro b hb
      rw [w306072, w877436] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := w362180 (C.S y) d (existsFrameFlat u) hua hsa w503105 hΘ h2 hL417 hL436 hL397
      (by rw [w306072]; exact hL29)
      (by rw [w306072, w877436]; exact hL25)
      (fun b hb => hL317 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [w306072]; exact h3)
    rwa [w306072] at this
theorem w012033 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) (h: primrecSucc (S.w d g) = 0) :
    S.w d g = S.finsuppStrictBound g := by
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.finsuppStrictBound).2 hg
  exact le_antisymm (w901823 h1 h0 h (S.hPrimrecSuccEqZero g) (S.size d g).le)
    (w901823 h0 h1 (S.hPrimrecSuccEqZero g) h (S.size d g).ge)
theorem w555615 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 = S.finsuppStrictBound 2 := by
  apply w012033
  have h := S.const d 2
  rwa [map_ofNat] at h
theorem w502651 {x y: Γ} (hy: y ≠ 0) (h: logLeNatAbs x < logLeNatAbs y): x < y := by
  by_contra hc
  exact absurd (w591046 hy (not_lt.1 hc)) (not_le.2 h)
theorem w484377 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F}
    (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h): S.w d g < S.w d h := by
  have hh: h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg: g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply w502651 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (w901823 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.hPrimrecSuccEqZero h) (S.hPrimrecSuccEqZero g) (not_lt.1 hc)) (not_le.2 hgh)
theorem w699676 {a b: Γ} (n: Γ) (h: a ≤ b): a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _
theorem w552140 {a b n: Γ} (hn: n ≠ 0) (h: a / n ≤ b / n): a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'
theorem w409629 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (hu: u 0 ≠ 0)
    (h: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) u < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn: maxCoordinateValuation (S.w d) u^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key: ∀ i j, Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 →
      Arithmetic.LevelSeven.pp D (S.w d) u i j < Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold Arithmetic.LevelSeven.pp at hij ⊢
    have h1: S.finsuppStrictBound (u i*u j*subringIdentity D (u i / u j)^7) <
        S.finsuppStrictBound (u c.1*u c.2*subringIdentity D (u c.1 / u c.2)^7) := by
      by_contra hh
      exact absurd (w699676 (maxCoordinateValuation S.finsuppStrictBound u^2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := w484377 S d h1
    by_contra hle
    exact absurd (w552140 hn (not_lt.1 hle)) (not_le.2 h2)
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))
theorem w842586 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (b: Fin 4 → F) :
    w (lam D (existsFrameFlat b)) = w (lam D b) := by
  have key: ∀ g: F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg: g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e: existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [existsFrameFlat]
  simp only [lam, subringIdentity]
  rw [e, key, Valuation.map_neg]
theorem w947833 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
theorem w233577 {F: Type} [Field F] (w: Valuation F Γ)
    (u: Fin 4 → F): ∃ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b := by
  obtain ⟨i0, -, hL116⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have w694113: w (w859662 w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold w859662
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1: w (w859662 w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold w859662
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full: ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (u i0) ≤ w (b 3) → w (b 3) = maxCoordinateValuation w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := w947833 w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← hL116]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨existsFrameFlat (w859662 w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (w859662 w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨existsFrameFlat (w859662 w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (w859662 w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨w859662 w u, by simp, full (w859662 w u) (by simp) (by
      show w (u 2) ≤ w (w859662 w u 3)
      rw [w694113]; exact le_max_left _ _)⟩
  · exact ⟨w859662 w u, by simp, full (w859662 w u) (by simp) (by
      show w (u 3) ≤ w (w859662 w u 3)
      rw [w694113]; exact le_max_right _ _)⟩
theorem w271404: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        if (C.S y).finsuppStrictBound (b 0+b 1) < (C.S y).finsuppStrictBound (b 1) then
          (C.S y).finsuppStrictBound (b 1*nonnegativeMaxNonnegative D (C.S y).δ0 b / lam D b)^2 = Θ*(C.S y).finsuppStrictBound (b 1 / b 3)
        else (C.S y).finsuppStrictBound (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1 b hb h3
  have hE := w819268 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hF := w859056 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hL232 := w139170 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  obtain ⟨⟨q0, hL17⟩, hB0⟩ := w415805 hG hQ K F D u hL1 hL3 B hB C y
  have hC := (w819069 hG hQ K F D u hL1 hL3 B hB C y d).1
  have hA := w076096 hG hQ K F D u hL1 hL3 B hB C y d
  have w503105 := w555615 (C.S y) d
  obtain ⟨hL138, w649788, hHs, hL42⟩ := h1
  have hL113: Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Θ^28*L^98 := by
    have hL514 := w409629 (C.S y) d u (hL1.ne 0) hE.2
    have hL520 := w970867 hG K F D u hL1 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (w503105 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC hL514 w649788 (hL138 ▸ hL) hΘ (w503105 ▸ h2)
      (by
        intro b' hb' hL39
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs hL39).1, (hHs hL39).2.1, (hHs hL39).2.2.1⟩
        · exact ⟨(hL42 hL39).1, (hL42 hL39).2.1, (hL42 hL39).2.2.1⟩)
    obtain ⟨b', hb', hL39⟩ := w233577 ((C.S y).w d) u
    have hH: SubDegLowFlagData D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, hL138⟩
      · exact ⟨hL42, (w842586 D _ _).trans hL138⟩
    have hr := hL520 b' hb' hL39
    have h5 := (hH.1 hL39).2.2.2.2
    have hX: (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 hL39).1)
    by_cases hc: (C.S y).w d (b' 0+b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z: Γ, z^56 = (z^2)^28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have hL523 := w970867 hG K F D u hL1 (C.S y).finsuppStrictBound (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).subgroupEquivIdentity hL17 (hB0 q0 hL17).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hL232 b hb h3⟩)
  have hL8: (C.S y).finsuppStrictBound (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (w842586 D _ _).trans hF.1
  have hr := hL523 b hb h3
  rw [← hA.1, hL113, hL8] at hr
  have hL137: L^98 ≠ 0 := pow_ne_zero 98 hL
  have hL101: (28: ℕ) ≠ 0 := by norm_num
  by_cases hc: (C.S y).finsuppStrictBound (b 0+b 1) < (C.S y).finsuppStrictBound (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hL101).1 ?_
    apply mul_right_cancel₀ hL137
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hL101).1 ?_
    apply mul_right_cancel₀ hL137
    rw [← hr]
end w217165
theorem w217165: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).finsuppStrictBound (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hE := w217165.w819268 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hF := w217165.w859056 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hL232 := w217165.w139170 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hH := w217165.w074243 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hI := w217165.w271404 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d h2 h1
  have hL57: ∀ b ∈ [w859662 (C.S y).finsuppStrictBound u, existsFrameFlat (w859662 (C.S y).finsuppStrictBound u)], SubDegLowFlagData D (C.S y).finsuppStrictBound (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hL232 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, hL57 _ (by simp), hL57 _ (by simp)⟩
theorem w827019 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b)
    (ho: primrecSucc a = primrecSucc b): a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho
def w247807 {F: Type} [Field F] (w w' : Valuation F Γ) (T: Set F) (len: ℝ): Prop :=
  ∀ g ∈ T, primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len*primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)
theorem w683216 {F: Type} [Field F] {w w' : Valuation F Γ} {T: Set F} {len: ℝ}
    (h: w247807 w w' T len) {g: F} (hg: g ∈ T) (ho: primrecSucc (w g) = 0) :
    w' g = w g := by
  by_cases w586492: g = 0
  · simp [w586492]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact w827019 (by simpa using w586492) (by simpa using w586492) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)
theorem w643483 {F: Type} [Field F] {w w' : Valuation F Γ} {T: Set F} {len: ℝ}
    (h: w247807 w w' T len) {a b: F} (hb: b ≠ 0) (hab: a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this
theorem w705904 {F: Type} [Field F] {w w' : Valuation F Γ} {T: Set F} {len: ℝ}
    (hT: w247807 w w' T len) {A hL32 hL28: F} (h1: hL32 ≠ 0) (h2: hL28 ≠ 0)
    (hm: A ≠ 0 → A / hL32 ∈ T ∧ A / hL28 ∈ T) (h: w A ≤ max (w hL32) (w hL28)) :
    w' A ≤ max (w' hL32) (w' hL28) := by
  by_cases hA: A = 0
  · simp [hA]
  obtain ⟨m1, w066881⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((w643483 hT h1 m1).mp h)
  · exact le_max_of_le_right ((w643483 hT h2 w066881).mp h)
theorem w549379 {F: Type} [Field F] (L: List F) {x: F} (hx: x ∈ L) :
    x = 0 ∨ x ∈ univImage 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1: ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
theorem w267233 {F: Type} [Field F] {L: List F} {N M: ℕ} (h: N ≤ M) {a: F}
    (ha: a = 0 ∨ a ∈ univImage N L): a = 0 ∨ a ∈ univImage M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩
theorem w176019 {F: Type} [Field F] {L: List F} {N M: ℕ} {a b: F}
    (ha: a = 0 ∨ a ∈ univImage N L) (hb: b = 0 ∨ b ∈ univImage M L) :
    a*b = 0 ∨ a*b ∈ univImage (N+M) L := by
  by_cases a0: a = 0
  · simp [a0]
  by_cases hL159: b = 0
  · simp [hL159]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left hL159
  refine ⟨e+f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz: L.get i = 0
  · have e0: e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have hL200: f i = 0 := by
      by_contra hc
      exact hL159 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, hL200]
  · rw [Pi.add_apply, zpow_add₀ hz]
theorem w106612 {F: Type} [Field F] {L: List F} {N: ℕ} {a: F}
    (ha: a = 0 ∨ a ∈ univImage N L): a⁻¹ = 0 ∨ a⁻¹ ∈ univImage N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩
theorem w823056 {F: Type} [Field F] {L: List F} {N M: ℕ} {a b: F}
    (ha: a = 0 ∨ a ∈ univImage N L) (hb: b = 0 ∨ b ∈ univImage M L) :
    a / b = 0 ∨ a / b ∈ univImage (N+M) L := by
  rw [div_eq_mul_inv]; exact w176019 ha (w106612 hb)
theorem w628067 {F: Type} [Field F] {L: List F} {N: ℕ} {a: F}
    (ha: a = 0 ∨ a ∈ univImage N L) (n: ℕ): a^n = 0 ∨ a^n ∈ univImage (n*N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact w176019 ih ha
theorem w434295 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {δ q: F → F} {u: Fin 4 → F} {N: ℕ} {x: F}
    (hx: x = 0 ∨ x ∈ univImage N (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)))
    (hN: N ≤ 400) (x0: x ≠ 0): x ∈ univImageUniv D δ q u :=
  ((w267233 hN hx).resolve_left x0)
theorem w692094 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {δ q: F → F} {u: Fin 4 → F} {x: F} (hx: x ∈ Arithmetic.LevelSeven.rangeEqTop D δ u) :
    x = 0 ∨ x ∈ univImage 1 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) :=
  w549379 _ (List.mem_append_left _ hx)
theorem w505528 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (i j k: Fin 4) :
    (2: F) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ u i+u j ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧
    subringIdentity D (u i / u j) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ jjImpl D δ (u i / u k) (u j / u k) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧
    nonnegativeMaxNonnegative D δ u ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  have hA: ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i+u j) ++
      List.ofFn (fun j => subringIdentity D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => jjImpl D δ (u i / u k) (u j / u k)) → x ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [toFunInvFun]
def w565273 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F): List F :=
  Arithmetic.LevelSeven.rangeEqTop D δ u ++
    (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)
theorem w288642 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {g k: F} (w586492: g ≠ 0) (hL10: k ≠ 0) :
    jjImpl D δ (g*k) k - jjImpl D δ g k = (δ (g*k) - g*δ k - k*δ g)*D k / (g*k*k) / 2 := by
  simp only [jjImpl, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w314661 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0)
    (b: Fin 4 → F) (hb: ∀ i, b i ≠ 0) :
    w (w721339 D δ b - jjImpl D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have w586492: g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hL10: k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk: b 0 / b 3 = g*k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl: lam D b = D k / k := rfl
  rw [w721339, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, w288642 D δ w586492 hL10, hl]
  by_cases hD: D k = 0
  · simp [hD]
  have e: (δ (g*k) - g*δ k - k*δ g)*D k / (g*k*k) / 2 / (D k / k) =
      (δ (g*k) - g*δ k - k*δ g) / (2*(g*k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have w187560: w 2 ≠ 0 := by simpa using h2
  have w814908: w g ≠ 0 := by simpa using w586492
  have hL490: w k ≠ 0 := by simpa using hL10
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero w187560 (mul_ne_zero w814908 hL490)))]
  exact hL16.mul g k
theorem w965475 {F: Type} [Field F] {w: Valuation F Γ} {x y r: F} {c: Γ}
    (hxy: w (x - y) ≤ 1) (h: w (r^2*x^14) ≤ max c (w r^2)) :
    w (r^2*y^14) ≤ max c (w r^2) := by
  by_cases hy: w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e: w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h
theorem w535365 {F: Type} [Field F] (v: Valuation F Γ) (b: Fin 4 → F) (k: Fin 4) :
    v (b k) = maxCoordinateValuation v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)
theorem w947043 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F}
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hu: ∀ i, u i ≠ 0) :
    w859662 w' u = w859662 w u := by
  have key: ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, w643483 hT (hu i) (w434295
      (w823056 (w692094 (w505528 D δ u j 0 0).2.1)
        (w692094 (w505528 D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [w859662, key]
theorem w358262 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F} {Θ: Γ} (π: Perm (Fin 4))
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hL27: (2: F) ≠ 0)
    (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (hL81: IsHomogeneousSubalgebraCondition 2 w' δ) (hL4: primrecSucc Θ = 0)
    (hX: w (u (π 3)) = maxCoordinateValuation w (u ∘ π) → SubDegLowFlagData D w δ (u ∘ π) Θ → ∃ X: F,
      (X = 0 ∨ X ∈ univImage 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0)+u (π 1)) < w' (u (π 1)) then
        w' (u (π 1)*nonnegativeMaxNonnegative D δ (u ∘ π) / lam D (u ∘ π))^2 = Θ*w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h: SubDegLowFlagData D w δ (u ∘ π) Θ): SubDegLowFlagData D w' δ (u ∘ π) Θ := by
  have hb: ∀ i, u (π i) ≠ 0 := fun i => hL1.ne _
  have hL19: ∀ i, u (π i) = 0 ∨ u (π i) ∈ univImage 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u (π i) 0 0).2.1
  have hL246: (2: F) = 0 ∨ (2: F) ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 0 0).1
  have hL60: u (π 0)+u (π 1) = 0 ∨ u (π 0)+u (π 1) ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) 0).2.2.1
  have hL238: ∀ i j, subringIdentity D (u (π i) / u (π j)) = 0 ∨
      subringIdentity D (u (π i) / u (π j)) ∈ univImage 1 (w565273 D δ q u) := fun i j =>
    w692094 (w505528 D δ u (π i) (π j) 0).2.2.2.1
  have hL399: jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [SubDegLowFlagData, Function.comp_apply] at h ⊢
  intro hP'
  have hP: w (u (π 3)) = maxCoordinateValuation w (u ∘ π) := by
    have e := (w535365 w' (u ∘ π) 3).mp hP'
    refine (w535365 w (u ∘ π) 3).mpr fun i => ?_
    exact (w643483 hT (hb 3) (w434295 (w823056 (hL19 i) (hL19 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, w214124, hL88, w888333⟩ := hX hP (by simpa only [SubDegLowFlagData, Function.comp_apply] using h)
  obtain ⟨c1, c2, hL14, w905775, -⟩ := h hP
  have hL414: X ∈ univImageUniv D δ q u := w434295 hXm (by norm_num) w214124
  have hL178: w' X = Θ := (w683216 hT hL414 (hL88 ▸ hL4)).trans hL88
  have hL97: u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hL292 := w823056 (hL19 1) (hL19 3)
  refine ⟨?_, ?_, ?_, ?_, w888333 hL178⟩
  · rw [← hL178]
    refine (w643483 hT hL97 (w434295 (w823056 hXm hL292) (by norm_num)
      (div_ne_zero w214124 hL97))).mp ?_
    rw [hL88]; exact c1
  · have hL32: (2: F)^7*X^4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hL27) (pow_ne_zero _ w214124)
    have hL28: X^7 ≠ 0 := pow_ne_zero _ w214124
    have hL74 := w628067 (w823056 hL60 (hL19 3)) 7
    have := w705904 hT (A := ((u (π 0)+u (π 1)) / u (π 3))^7) hL32 hL28
      (fun hA => ⟨w434295 (w823056 hL74 (w176019
        (w628067 hL246 7) (w628067 hXm 4))) (by norm_num) (div_ne_zero hA hL32),
        w434295 (w823056 hL74 (w628067 hXm 7)) (by norm_num)
          (div_ne_zero hA hL28)⟩)
      (by simpa only [map_pow, map_mul, hL88] using c2)
    simpa only [map_pow, map_mul, hL178] using this
  · have hL32: (2: F)^7*X^4 / (u (π 1) / u (π 3))^3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hL27) (pow_ne_zero _ w214124)) (pow_ne_zero _ hL97)
    have hL28: X^7 ≠ 0 := pow_ne_zero _ w214124
    have hL519: w563421 D (u ∘ π) = 0 ∨ w563421 D (u ∘ π) ∈ univImage 2 (w565273 D δ q u) :=
      w823056 (hL238 0 1) (hL238 1 3)
    have hL74 := w176019 (w823056 (hL19 0) (hL19 1)) (w628067 hL519 7)
    have := w705904 hT (A := u (π 0) / u (π 1)*w563421 D (u ∘ π)^7) hL32 hL28
      (fun hA => ⟨w434295 (w823056 hL74 (w823056 (w176019
        (w628067 hL246 7) (w628067 hXm 4)) (w628067 hL292 3)))
          (by norm_num) (div_ne_zero hA hL32),
        w434295 (w823056 hL74 (w628067 hXm 7)) (by norm_num)
          (div_ne_zero hA hL28)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, hL88] using hL14)
    simpa only [map_pow, map_mul, map_div₀, hL178] using this
  · have e1 := w314661 D hL16 hL27 (u ∘ π) hb
    have hL330 := w314661 D hL81 hL27 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 hL330
    set M := jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have hL517: M = 0 ∨ M ∈ univImage 2 (w565273 D δ q u) := w823056 hL399 (hL238 1 3)
    have hL347 := w965475 e1 w905775
    have hL32: (2: F)^7 ≠ 0 := pow_ne_zero _ hL27
    have hL28: (u (π 0) / u (π 1))^2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have hL293 := w628067 (w823056 (hL19 0) (hL19 1)) 2
    have hL74 := w176019 hL293 (w628067 hL517 14)
    have := w705904 hT (A := (u (π 0) / u (π 1))^2*M^14) hL32 hL28
      (fun hA => ⟨w434295 (w823056 hL74 (w628067 hL246 7)) (by norm_num)
          (div_ne_zero hA hL32),
        w434295 (w823056 hL74 hL293) (by norm_num) (div_ne_zero hA hL28)⟩)
      (by simpa only [map_pow] using hL347)
    refine w965475 (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact hL330
theorem w651071 {F: Type} [Field F] (w: Valuation F Γ) {a b: F}
    (h: w (a+b) < w b): w a = w b := by
  by_contra hL0
  rw [w.map_add_of_distinct_val hL0] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))
theorem w250358 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (hc: w (w859662 w u 0+w859662 w u 1) < w (w859662 w u 1)) (hP: ∀ i, w (w859662 w u i) ≤ w (w859662 w u 3)) :
    w859662 w u = u := by
  have hL13: u 2+u 3 = -(u 0+u 1) := by
    have := hL1.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases hL2: w (u 1) < w (u 0)
  · have hc' : w (u 1+u 0) < w (u 0) := by
      by_cases h23: w (u 3) < w (u 2) <;> simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (w651071 w hc') (ne_of_lt hL2)
  by_cases h23: w (u 3) < w (u 2)
  · have hc' : w (u 0+u 1) < w (u 1) := by simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hP 1
    have e: w (u 2+u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [hL13, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [w859662, hL2, h23]
theorem w691580 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (hc: w (w859662 w u 2+w859662 w u 3) < w (w859662 w u 3)) (hP: ∀ i, w (w859662 w u i) ≤ w (w859662 w u 1)) :
    w859662 w u = u := by
  have hL13: u 2+u 3 = -(u 0+u 1) := by
    have := hL1.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23: w (u 3) < w (u 2)
  · have hc' : w (u 3+u 2) < w (u 2) := by
      by_cases hL2: w (u 1) < w (u 0) <;> simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (w651071 w hc') (ne_of_lt h23)
  by_cases hL2: w (u 1) < w (u 0)
  · have hc' : w (u 2+u 3) < w (u 3) := by simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [w859662, hL2, h23, swap_apply_of_ne_of_ne] using hP 3
    have e: w (u 0+u 1) = w (u 0) := w.map_add_eq_of_lt_left hL2
    rw [← neg_neg (u 0+u 1), ← hL13, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [w859662, hL2, h23]
theorem w050764 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F} {Θ: Γ} (π: Perm (Fin 4))
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hn: ¬ w (u (π 0)+u (π 1)) < w (u (π 1))) (h5: w (u (π 1) / u (π 3)) = Θ) :
    ∃ X: F, (X = 0 ∨ X ∈ univImage 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0)+u (π 1)) < w' (u (π 1)) then
        w' (u (π 1)*nonnegativeMaxNonnegative D δ (u ∘ π) / lam D (u ∘ π))^2 = Θ*w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb: ∀ i, u (π i) ≠ 0 := fun i => hL1.ne _
  have hL19: ∀ i, u (π i) = 0 ∨ u (π i) ∈ univImage 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u (π i) 0 0).2.1
  have hL60: u (π 0)+u (π 1) = 0 ∨ u (π 0)+u (π 1) ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), w267233 (by norm_num) (w823056 (hL19 1) (hL19 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0: u (π 0)+u (π 1) ≠ 0 := hL1.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0)+u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (w643483 hT s0 (w434295 (w823056 (hL19 1) hL60) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'
theorem w844097 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F} {Θ: Γ}
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hΘ: Θ ≠ 0)
    (hc: w (u 0+u 1) < w (u 1)) (h5: w (u 1*nonnegativeMaxNonnegative D δ u / lam D u)^2 = Θ*w (u 1 / u 3)) :
    ∃ X: F, (X = 0 ∨ X ∈ univImage 8 (w565273 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0+u 1) < w' (u 1) then
        w' (u 1*nonnegativeMaxNonnegative D δ u / lam D u)^2 = Θ*w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb: ∀ i, u i ≠ 0 := hL1.ne
  have hL19: ∀ i, u i = 0 ∨ u i ∈ univImage 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u i 0 0).2.1
  have hL60: u 0+u 1 = 0 ∨ u 0+u 1 ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 1 0).2.2.1
  have hL213: nonnegativeMaxNonnegative D δ u = 0 ∨ nonnegativeMaxNonnegative D δ u ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 0 0 0).2.2.2.2.2
  have hL216: lam D u = 0 ∨ lam D u ∈ univImage 1 (w565273 D δ q u) :=
    w692094 (w505528 D δ u 1 3 0).2.2.2.1
  have hL97: w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hL510: w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hL129: w ((u 1*nonnegativeMaxNonnegative D δ u / lam D u)^2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self hL97, mul_one]
  refine ⟨(u 1*nonnegativeMaxNonnegative D δ u / lam D u)^2 / (u 1 / u 3), w823056 (w628067
    (w823056 (w176019 (hL19 1) hL213) hL216) 2) (w823056 (hL19 1) (hL19 3)),
    fun h0 => hΘ (by rw [← hL129, h0, map_zero]), hL129, fun h' => ?_⟩
  have s0: u 0+u 1 ≠ 0 := hL1.off 0 1 (by decide)
  have hc' : w' (u 0+u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← w643483 hT s0 (w434295 (w823056 (hL19 1) hL60) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ hL510]
theorem w501152 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F} {L Θ: Γ}
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hL27: (2: F) ≠ 0)
    (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (hL81: IsHomogeneousSubalgebraCondition 2 w' δ) (hL: L ≠ 0) (hL9: primrecSucc L = 0) (hΘ: Θ ≠ 0)
    (hL4: primrecSucc Θ = 0)
    (hopen: w859662 w u = u → w (u 1) = maxCoordinateValuation w u → w (u 2+u 3) < w (u 3) →
      SubDegLowFlagData D w' δ (existsFrameFlat u) Θ)
    (h: One D w δ u L Θ): One D w' δ u L Θ := by
  have hu := hL1.ne
  unfold Arithmetic.LevelSeven.One at h ⊢
  obtain ⟨hL119, hs, hL25, hL29⟩ := h
  have hL199 := w947043 hT hu
  rw [hL199]
  set π: Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with w340954
  have hπ: w859662 w u = u ∘ π := by simp only [w859662, w340954, Perm.coe_mul]
  have hL19: ∀ i, u i = 0 ∨ u i ∈ univImage 1 (w565273 D δ q u) := fun i =>
    w692094 (w505528 D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at hL119 ⊢
    have hL241: lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← hL119, h0, map_zero])
    have hL472: lam D (u ∘ π) ∈ univImageUniv D δ q u := w434295 (x := lam D (u ∘ π))
      (w692094 (w505528 D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) hL241
    exact (w683216 hT hL472 (by rw [hL119]; exact hL9)).trans hL119
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0+u 1) < w (u k) := by unfold maxCoordinateValuation at hs; rwa [hk] at hs
    have s0: u 0+u 1 ≠ 0 := hL1.off 0 1 (by decide)
    have hL60: u 0+u 1 = 0 ∨ u 0+u 1 ∈ univImage 1 (w565273 D δ q u) :=
      w692094 (w505528 D δ u 0 1 0).2.2.1
    have h' : w' (u 0+u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← w643483 hT s0 (w434295 (w823056 (hL19 k) hL60)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at hL25 ⊢
    refine w358262 π hT hL1 hL27 hL16 hL81 hL4 (fun hP hh => ?_) hL25
    obtain ⟨-, -, -, -, hL22⟩ := hh hP
    simp only [Function.comp_apply] at hL22
    by_cases hL46: w (u (π 0)+u (π 1)) < w (u (π 1))
    · rw [if_pos hL46] at hL22
      have e: w859662 w u = u := w250358 hL1 w (by rw [hπ]; exact hL46)
        (by rw [hπ]; exact (w535365 w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have hL357: ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [hL357, hu'] at hL46 hL22 ⊢
      exact w844097 hT hL1 hΘ hL46 hL22
    · rw [if_neg hL46] at hL22
      exact w050764 π hT hL1 hL46 hL22
  · set c: Perm (Fin 4) := swap 0 2*swap 1 3 with w839225
    have hc0: (π*c) 0 = π 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1: (π*c) 1 = π 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hL124: (π*c) 2 = π 0 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3: (π*c) 3 = π 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc: existsFrameFlat (u ∘ π) = u ∘ ⇑(π*c) := by
      funext i; fin_cases i <;> simp [existsFrameFlat, w839225, swap_apply_of_ne_of_ne]
    by_cases hO: w (w859662 w u 2+w859662 w u 3) < w (w859662 w u 3) ∧
        ∀ i, w (w859662 w u i) ≤ w (w859662 w u 1)
    · have e := w691580 hL1 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((w535365 w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at hL29 ⊢
      refine w358262 (π*c) hT hL1 hL27 hL16 hL81 hL4 (fun hP hh => ?_) hL29
      obtain ⟨-, -, -, -, hL22⟩ := hh hP
      simp only [Function.comp_apply] at hL22
      have hP' := (w535365 w (u ∘ ⇑(π*c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' hL22 ⊢
      have hL46: ¬ w (u (π 2)+u (π 3)) < w (u (π 3)) := by
        intro hL46
        apply hO
        rw [hπ]
        refine ⟨hL46, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg hL46] at hL22
      have := w050764 (Θ := Θ) (w' := w') (π*c) hT hL1
        (by simpa only [hc0, hc1] using hL46) (by simpa only [hc1, hc3] using hL22)
      simpa only [hc0, hc1, hc3] using this
namespace LocalOrders
theorem w077220 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F) (Θ: Γ) (h2: w 2 < 1)
    (hL21: Θ ≤ w 2) (hl: w (lam D u) ≠ 0) (hP: w (u 1) = maxCoordinateValuation w u)
    (hc: w (u 2+u 3) < w (u 3)) (h: SubDegLowFlagData D w δ (existsFrameFlat u) Θ) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have hu: ∀ i, u i ≠ 0 := hL1.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hL1.eq
    simpa [Fin.sum_univ_four] using this
  have hle: ∀ i, w (u i) ≤ w (u 1) := (w535365 w u 1).mp hP
  have h23: w (u 2) = w (u 3) := w651071 w hc
  have hs: u 0+u 1 = -(u 2+u 3) := by linear_combination hsum
  have hL2: w (u 0) = w (u 1) := by
    apply w651071 w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa: w (existsFrameFlat u 3) = maxCoordinateValuation w (existsFrameFlat u) := by
    refine (w535365 w (existsFrameFlat u) 3).mpr fun i => ?_
    fin_cases i <;> simp [existsFrameFlat, hle]
  obtain ⟨c1, -, hL14, -, -⟩ := h hPa
  have hL161: Θ ≤ w (u 3 / u 1) := c1
  have hL98: w (u 2 / u 3*(subringIdentity D (u 2 / u 3) / subringIdentity D (u 3 / u 1))^7) ≤
      max (w 2^7*Θ^4 / w (u 3 / u 1)^3) (Θ^7) := hL14
  set hL41 := subringIdentity D (u 2 / u 3) / subringIdentity D (u 3 / u 1) with htc
  have hL8: lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have hL531: D (u 1 / u 3) ≠ 0 := by
    intro h0; apply hL8; simp [lam, subringIdentity, h0]
  have hL312: subringIdentity D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1: (u 1 / u 3)*(u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, subringIdentity]
    field_simp
    field_simp at e2
    linear_combination e2
  have hL127: subringIdentity D (u 2 / u 3) = -(hL41*lam D u) := by
    rw [htc, hL312]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have hL365: D (u 3 / u 1) = -(u 3 / u 1*lam D u) := by
    have e: D (u 3 / u 1) = u 3 / u 1*subringIdentity D (u 3 / u 1) := by simp only [subringIdentity]; field_simp
    rw [hL312] at e
    linear_combination e
  have hL475: D (u 2 / u 3) = -(u 2 / u 3*(hL41*lam D u)) := by
    have e: D (u 2 / u 3) = u 2 / u 3*subringIdentity D (u 2 / u 3) := by simp only [subringIdentity]; field_simp
    rw [hL127] at e
    linear_combination e
  set Z := (u 2+u 3) / u 3+u 2 / u 3*hL41 with w512847
  have e0: u 0 / u 1 = -1 - u 2 / u 3*(u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have hL394: D (u 0 / u 1) = u 3 / u 1*lam D u*Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, hL365, hL475, w512847]
    field_simp; ring
  have hL201: subringIdentity D (u 0 / u 1) = u 3 / u 0*lam D u*Z := by
    simp only [subringIdentity]; rw [hL394]; field_simp
  have hL420: 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have hL236: w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have hL321: w hL41^7 < 1 := by
    have e: w (u 2 / u 3*hL41^7) = w hL41^7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at hL98
    refine lt_of_le_of_lt hL98 (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq: Θ^4 / w (u 3 / u 1)^3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos hL420 3)]
        calc Θ^4 ≤ w (u 3 / u 1)^4 := pow_le_pow_left₀ zero_le hL161 4
          _ = w (u 3 / u 1)^3*w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1)^3*1 := mul_le_mul_of_nonneg_left hL236 zero_le
          _ = _ := mul_one _
      calc w 2^7*(Θ^4 / w (u 3 / u 1)^3) ≤ w 2^7*1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2^7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hL21 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hL376: w hL41 < 1 := by
    by_contra hh
    exact absurd hL321 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have hL264: 0 < w (u 1*u 3*subringIdentity D (u 1 / u 3)^7) / maxCoordinateValuation w u^2 := by
    have hn: maxCoordinateValuation w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp: u 1*u 3*subringIdentity D (u 1 / u 3)^7 ≠ 0 := by
      have: subringIdentity D (u 1 / u 3) ≠ 0 := hL8
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have hL13: u 2*u 3*subringIdentity D (u 2 / u 3)^7 =
      (u 1*u 3*subringIdentity D (u 1 / u 3)^7)*(-(u 2 / u 1)*hL41^7) := by
    rw [hL127]; simp only [lam]; field_simp
  have hL255: w (-(u 2 / u 1)*hL41^7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1)*w hL41^7 ≤ 1*w hL41^7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact hL236) zero_le
      _ = w hL41^7 := one_mul _
      _ < 1 := hL321
  have hL195: pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [hL13, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hL264 hL255
  have hL23: u 0*u 1*subringIdentity D (u 0 / u 1)^7 =
      (u 1*u 3*subringIdentity D (u 1 / u 3)^7)*((u 3 / u 0)^6*Z^7) := by
    rw [hL201]; simp only [lam]; field_simp
  have hL443: w Z < 1 := by
    calc w Z ≤ max (w ((u 2+u 3) / u 3)) (w (u 2 / u 3*hL41)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact hL376
  have hL71: w ((u 3 / u 0)^6*Z^7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have: w (u 3 / u 0) ≤ 1 := by rw [map_div₀, hL2, ← map_div₀]; exact hL236
    calc w (u 3 / u 0)^6*w Z^7 ≤ 1*w Z^7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z^7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le hL443 (by norm_num)
  have hL158: pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [hL23, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hL264 hL71
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio
  exact lt_of_lt_of_le (max_lt hL158 hL195)
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
theorem w532641 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 < 1 := by
  have hL27: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have hs: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
  have e: S.w d 2 = S.finsuppStrictBound 2 := by
    apply w827019 ((Valuation.ne_zero_iff _).mpr hL27)
      ((Valuation.ne_zero_iff _).mpr hL27) (S.size d 2)
    rw [S.hPrimrecSuccEqZero]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs
theorem w591035 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩
theorem w683558 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (E E' : F) :
    Arithmetic.LevelSeven.isUnitIffEval w v E ≤ max (Arithmetic.LevelSeven.isUnitIffEval w v E') (Arithmetic.LevelSeven.isUnitIffEval w v (E - E')) := by
  have key: ∀ X, Arithmetic.LevelSeven.isUnitIffEval w v X = (w ((∏ i, v i)^2 / v 0)*w X^7)^7 := by
    intro X
    unfold Arithmetic.LevelSeven.isUnitIffEval
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm: Monotone fun x: Γ => (w ((∏ i, v i)^2 / v 0)*x^7)^7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE: w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le
theorem w425584: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d: (C.S y).Dir) (σ: Perm (Fin 4)),
      SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C y d σ τ E hE
  have h2 := w532641 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ: (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ*τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u hL1 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex: ∃ c: Perm (Fin 4) × F, c.1 0 = (σ*τ) 0 ∧
      Arithmetic.LevelSeven.GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ*τ, E), rfl, hE⟩
  have hL82 := (hQ K F D u hL1 hL3 B hB C).2 y d ((σ*τ) 0)
  unfold Arithmetic.LevelSeven.normedFieldEqNorm at hL82
  rw [dif_pos hex] at hL82
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ*τ)) (w591035 hL1 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ: ((σ*τ)⁻¹*hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ*τ) 0
  have hcomp :
      (u ∘ ⇑(σ*τ)) ∘ ⇑((σ*τ)⁻¹*hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ*τ)⁻¹*hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ*τ)] at h1
  have heq: Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ*τ)) hex.choose.2 =
      Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [Arithmetic.LevelSeven.isUnitIffEval, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos: 0 < Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ*τ)) hex.choose.2)
        (Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ*τ)) (E - hex.choose.2)) :=
        w683558 _ _ _ _
    _ ≤ (C.S y).w d 2^49*Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ hL82) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))
theorem w723587 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := by
  obtain ⟨heq, hL0, hoff, i, j, hij⟩ := hL1
  refine ⟨?_, fun k => hL0 (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq
theorem w213647 (f: Fin 4 → Γ) (σ: Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w196021 (g: Fin 4 → Fin 4 → Γ) (σ: Perm (Fin 4)) :
    (Finset.univ.sup fun c: Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c: Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c: Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this
theorem w853869 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u :=
  w213647 (fun i => w (u i)) σ
theorem w497283 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w853869]
  rfl
theorem w958297 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w497283]
  exact w196021 (fun i j => Arithmetic.LevelSeven.pp D w u i j) σ
theorem w444663: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → SubmoduleCondition D w δ q (existsFrameFlat u) →
    Arithmetic.LevelSeven.CondSuccCondition D w u → w (nonnegativeMaxNonnegative D δ (existsFrameFlat u)) = w (nonnegativeMaxNonnegative D δ u) := by
  intro hG K F _ _ _ _ _ D u hL1 w δ q h2 hA hF hL9 w712086 hN
  have hL77 := hG.1.2.2.2.2.2
  have hL229 := hG.1.2.1
  set c: Perm (Fin 4) := swap 0 2*swap 1 3 with w839225
  have hac: existsFrameFlat u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [existsFrameFlat, w839225, swap_apply_of_ne_of_ne]
  have hc0: c 0 = 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1: c 1 = 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hL124: c 2 = 0 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3: c 3 = 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at w712086 ⊢
  have hL521: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ c) := w723587 hL1 c
  have hL13: u 2+u 3 = -(u 0+u 1) := by
    have := hL1.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA: maxCoordinateValuation w (u ∘ c) = maxCoordinateValuation w u := w853869 w u c
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ c) = Arithmetic.LevelSeven.maxWronskianRatio D w u := w958297 D w u c
  have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ c) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w497283, w497283, hc0, hc1, hL124, hc3]
    exact max_comm _ _
  have hL11: smallerPairValuationRatio w (u ∘ c) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, hL124, hc3]
    rw [min_comm]
  have hL316: Arithmetic.LevelSeven.CondSuccCondition D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [hL13, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [hL13, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (hL77 K F D u hL1 w δ q h2 hA hF hL9 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (hL77 K F D (u ∘ c) hL521 w δ q h2 hA hF w712086
    (by rw [hnn, hep]; exact hN.1)).2.2 hL316
  obtain ⟨hL44, w296263, -⟩ := hL229 K F D u hL1 w δ q h2 hA hF
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u = Arithmetic.LevelSeven.maxNonnegative D w δ (u ∘ c) := by
    have e: (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^6*Arithmetic.LevelSeven.maxNonnegative D w δ u^8 =
        (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^6*Arithmetic.LevelSeven.maxNonnegative D w δ (u ∘ c)^8 := by
      rw [← hR, ← w296263 c, hRA, hL11, hep]
    have h0: (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^6 ≠ 0 := by
      intro h0; apply hL44; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold Arithmetic.LevelSeven.maxNonnegative at hjs
  rw [if_pos hN, if_pos hL316, hnA] at hjs
  have hP: (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have hL427: maxCoordinateValuation w u^3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL1.ne 0))
  have hpr: w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hL1.ne i)
  have hL452 := mul_left_cancel₀ hpr (mul_right_cancel₀ hL427 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp hL452).symm
theorem w395137 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F) (a b: Fin 4 × Fin 4)
    (ha: u a.1*u a.2*subringIdentity D (u a.1 / u a.2)^7 ≠ 0)
    (hb: u b.1*u b.2*subringIdentity D (u b.1 / u b.2)^7 ≠ 0) :
    u b.1*u b.2*subringIdentity D (u b.1 / u b.2)^7 / (u a.1*u a.2*subringIdentity D (u a.1 / u a.2)^7) ∈
      univImageUniv D δ q u := by
  have hL19 := fun i => w692094 (q := q) (w505528 D δ u i 0 0).2.1
  have hL385 := fun i j => w692094 (q := q) (w505528 D δ u i j 0).2.2.2.1
  have hL294 := fun i j => w176019 (w176019 (hL19 i) (hL19 j))
    (w628067 (hL385 i j) 7)
  exact w434295 (w823056 (hL294 b.1 b.2) (hL294 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)
theorem w093812 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F}
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hu: ∀ i, u i ≠ 0)
    (a b: Fin 4 × Fin 4) (h: Arithmetic.LevelSeven.pp D w u a.1 a.2 < Arithmetic.LevelSeven.pp D w u b.1 b.2) :
    Arithmetic.LevelSeven.pp D w' u a.1 a.2 < Arithmetic.LevelSeven.pp D w' u b.1 b.2 := by
  have key: ∀ v: Valuation F Γ, Arithmetic.LevelSeven.pp D v u a.1 a.2 < Arithmetic.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1*u a.2*subringIdentity D (u a.1 / u a.2)^7) <
        v (u b.1*u b.2*subringIdentity D (u b.1 / u b.2)^7) := by
    intro v
    unfold Arithmetic.LevelSeven.pp
    have h0: 0 < maxCoordinateValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb: u b.1*u b.2*subringIdentity D (u b.1 / u b.2)^7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha: u a.1*u a.2*subringIdentity D (u a.1 / u a.2)^7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← w643483 hT ha (w395137 D δ q u a b ha hb)]
theorem w624423 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {w w' : Valuation F Γ} {δ q: F → F} {len: ℝ} {u: Fin 4 → F}
    (hT: w247807 w w' (univImageUniv D δ q u) len) (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (h: Arithmetic.LevelSeven.CondSuccCondition D w u): Arithmetic.LevelSeven.CondSuccCondition D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := hL1.ne
  have hL279: u 0+u 1 ≠ 0 := hL1.off 0 1 (by decide)
  have hL60 := w692094 (q := q) (w505528 D δ u 0 1 0).2.2.1
  have tr: ∀ i, w (u 0+u 1) < w (u i) → w' (u 0+u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← w643483 hT hL279 (w434295 (w823056
      (w692094 (q := q) (w505528 D δ u i 0 0).2.1) hL60) (by norm_num)
      (div_ne_zero (hu i) hL279))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (w093812 hT hu (0, 1) c hc.1)
    (w093812 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w' u c.1 c.2)
      (Finset.mem_univ c))
theorem w526754 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 = S.finsuppStrictBound 2 ∧ S.finsuppStrictBound 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0: (2: F) = 0
    · simp [h0]
    have hc: primrecSucc (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact w827019 (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.hPrimrecSuccEqZero])
  · have := S.small
    simpa [Nat.cast_ofNat] using this
theorem w640826 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x: F} (hx: x ≠ 0): subringIdentity D x⁻¹ = -subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w996988 (a b J L Θ: Γ) (ha: a ≠ 0) (hb: b ≠ 0) :
    (b*J / L)^2 = Θ*(b / a) ↔ (a*J / L)^2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h
theorem w625092 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) (Θ: Γ)
    (hj: w (nonnegativeMaxNonnegative D δ (existsFrameFlat u)) = w (nonnegativeMaxNonnegative D δ u)) :
    w (u 3*nonnegativeMaxNonnegative D δ (existsFrameFlat u) / lam D (existsFrameFlat u))^2 = Θ*w (u 3 / u 1) ↔
      w ((u 1*nonnegativeMaxNonnegative D δ u / lam D u)^2 / (u 1 / u 3)) = Θ := by
  have h13: u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl: lam D (existsFrameFlat u) = -lam D u := by
    show subringIdentity D (u 3 / u 1) = -subringIdentity D (u 1 / u 3)
    rw [← inv_div]
    exact w640826 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact w996988 _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))
end LocalOrders
theorem w784624: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).finsuppStrictBound 2 → Θ ≤ (C.S y').finsuppStrictBound 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → w859662 ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = maxCoordinateValuation ((C.S y).w d) u → (C.S y).w d (u 2+u 3) < (C.S y).w d (u 3) →
      SubDegLowFlagData D ((C.S y').w d') ((C.S y').δ d') (existsFrameFlat u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, w706548⟩ := C.edge _ _ hE
  have hT: w247807 ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := w706548
  have hL95: (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have hL27: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨hL290, w801723⟩ := LocalOrders.w526754 (C.S y) d
  obtain ⟨hL470, w886774⟩ := LocalOrders.w526754 (C.S y') d'
  have w503105: (C.S y).w d 2 < 1 := hL290 ▸ w801723
  have hL393: (C.S y').w d' 2 < 1 := hL470 ▸ w886774
  have hL448: Θ ≤ (C.S y).w d 2 := hL290 ▸ h2
  have hL250 := h1
  unfold Arithmetic.LevelSeven.One at hL250
  rw [e] at hL250
  obtain ⟨hL119, -, -, hL42⟩ := hL250
  have hl: (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← hL119, h0])
  have hnn := LocalOrders.w077220 hL1 ((C.S y).w d) ((C.S y).δ d) Θ w503105 hL448 hl hP hc hL42
  have hL23: u 0+u 1 = -(u 2+u 3) := by
    have := hL1.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31: (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (w535365 _ u 1).mp hP 3
  have hN: Arithmetic.LevelSeven.CondSuccCondition D ((C.S y).w d) u :=
    ⟨hnn, by rw [hL23, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [hL23, Valuation.map_neg]; exact hc⟩
  have hN' : Arithmetic.LevelSeven.CondSuccCondition D ((C.S y').w d') u := LocalOrders.w624423 hT hL1 hN
  set c: Perm (Fin 4) := swap 0 2*swap 1 3 with w839225
  have hac: existsFrameFlat u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [existsFrameFlat, w839225, swap_apply_of_ne_of_ne]
  have hc0: c 0 = 2 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1: c 1 = 3 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3: c 3 = 1 := by simp [w839225, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hL328 := LocalOrders.w425584 hG hQ K F D u hL1 hL3 B hB C y d 1
  have hL280 := LocalOrders.w425584 hG hQ K F D u hL1 hL3 B hB C y d c
  have hL288 := LocalOrders.w425584 hG hQ K F D u hL1 hL3 B hB C y' d' 1
  have hL333 := LocalOrders.w425584 hG hQ K F D u hL1 hL3 B hB C y' d' c
  rw [← hac] at hL280 hL333
  simp only [Perm.coe_one, Function.comp_id] at hL328 hL288
  have hL24 := LocalOrders.w444663 hG K F D u hL1 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    w503105 ((C.S y).ap d) (C.frob y d) hL328 hL280 hN
  have hJ' := LocalOrders.w444663 hG K F D u hL1 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') hL393 ((C.S y').ap d') (C.frob y' d') hL288 hL333 hN'
  rw [← hL95] at hJ'
  have hL81: IsHomogeneousSubalgebraCondition 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hL95]; exact (C.S y').ap d'
  rw [← hL95, hac]
  refine w358262 c hT hL1 hL27 ((C.S y).ap d) hL81 hL4 (fun hPc hh => ?_)
    (by rw [← hac]; exact hL42)
  obtain ⟨-, -, -, -, hL22⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at hL22 ⊢
  rw [if_pos hc] at hL22
  have hb: ∀ i, u i ≠ 0 := hL1.ne
  have hL19: ∀ i, u i = 0 ∨ u i ∈ univImage 1 (w565273 D ((C.S y).δ d) (C.q y d) u) := fun i =>
    w692094 (w505528 D _ u i 0 0).2.1
  have hL213: nonnegativeMaxNonnegative D ((C.S y).δ d) u = 0 ∨
      nonnegativeMaxNonnegative D ((C.S y).δ d) u ∈ univImage 1 (w565273 D ((C.S y).δ d) (C.q y d) u) :=
    w692094 (w505528 D _ u 0 0 0).2.2.2.2.2
  have hL216: lam D u = 0 ∨ lam D u ∈ univImage 1 (w565273 D ((C.S y).δ d) (C.q y d) u) :=
    w692094 (w505528 D _ u 1 3 0).2.2.2.1
  have hL129 := (LocalOrders.w625092 D _ _ hb Θ hL24).mp hL22
  refine ⟨(u 1*nonnegativeMaxNonnegative D ((C.S y).δ d) u / lam D u)^2 / (u 1 / u 3), w823056
    (w628067 (w823056 (w176019 (hL19 1) hL213) hL216) 2)
    (w823056 (hL19 1) (hL19 3)), fun h0 => hΘ (by rw [← hL129, h0, map_zero]), hL129,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2+u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [hL23, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (LocalOrders.w625092 D _ _ hb Θ hJ').mpr hX'
theorem LocalOrders: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).finsuppStrictBound 2 → Θ ≤ (C.S y').finsuppStrictBound 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, w706548⟩ := C.edge _ _ hE
  have hT: w247807 ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := w706548
  have hL95: (C.S y).δ d = (C.S y').δ d' := hδ
  have hL27: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at this
  have hL81: IsHomogeneousSubalgebraCondition 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hL95]; exact (C.S y').ap d'
  rw [← hL95]
  refine w501152 hT hL1 hL27 ((C.S y).ap d) hL81 hL hL9 hΘ hL4 (fun e hP hc => ?_) h1
  rw [hL95]
  exact w784624 hG hQ K F D u hL1 hL3 B hB C hx L Θ hL hL9 hΘ hL4 y d y' d' hE
    h2 h2' h1 e hP hc
theorem w135896 {F: Type} [Field F] (N: ℕ) (hN: 1 ≤ N) (a: F) (l: List F) :
    a ∈ univImage N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have: b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
theorem w063510 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (u: Fin 4 → F): (2: F) ∈ univImageUniv D δ q u := by
  unfold univImageUniv Arithmetic.LevelSeven.rangeEqTop
  rw [List.cons_append]
  exact w135896 400 (by norm_num) 2 _
theorem w461213 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b)
    (ho: primrecSucc a = primrecSucc b): a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1: (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [logLeNatAbs] using hl
  have h2: (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [primrecSucc] using ho
  have h3: a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]
theorem w081507 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} (u: Fin 4 → F) {B: Set F} (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (x y: C.V) :
    (C.S x).finsuppStrictBound 2 = (C.S y).finsuppStrictBound 2 := by
  have h2K: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2: (2: F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hL86: ∀ (z: C.V) d, primrecSucc ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound 2) = logLeNatAbs ((C.S C.root).finsuppStrictBound 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (w063510 D _ _ u)).2.1
      simp only [hL86, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply w461213 _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).hPrimrecSuccEqZero 2, (C.S y).hPrimrecSuccEqZero 2]
theorem w347833 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w226414 {c α β x y t z: Γ} (hc: c < 1) (hα: α ≤ c) (hβ: β ≤ c)
    (ht: t ≤ max x y) (hz: z ≤ max (α*x) (β*y)) :
    max (α*β*t^7) (z^7) ≤ c*max (α*x^7) (β*y^7) := by
  have hL334: c^6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α*β*t^7 ≤ α*c*x^7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c*(α*x^7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c*max (α*x^7) (β*y^7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α*β*t^7 ≤ c*β*y^7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c*(β*y^7) := by rw [mul_assoc]
        _ ≤ c*max (α*x^7) (β*y^7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β*y) (α*x) with h | h
    · rw [max_eq_left h] at hz
      calc z^7 ≤ (α*x)^7 := pow_le_pow_left' hz 7
        _ = α^6*(α*x^7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c^6*(α*x^7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c*(α*x^7) := mul_le_mul_left hL334 _
        _ ≤ c*max (α*x^7) (β*y^7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z^7 ≤ (β*y)^7 := pow_le_pow_left' hz 7
        _ = β^6*(β*y^7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c^6*(β*y^7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c*(β*y^7) := mul_le_mul_left hL334 _
        _ ≤ c*max (α*x^7) (β*y^7) := mul_le_mul_right (le_max_right _ _) c
theorem w767637 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (h2: w 2 < 1)
    (hs: max (w (u 0)) (w (u 1)) ≤ w 2*maxCoordinateValuation w u): Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have ha0 := hu.ne 0
  have hL59 := hu.ne 1
  have hL269 := hu.ne 2
  have hL53 := hu.ne 3
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos: 0 < maxCoordinateValuation w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0: w (u 0) ≤ w 2*maxCoordinateValuation w u := le_trans (le_max_left _ _) hs
  have h1: w (u 1) ≤ w 2*maxCoordinateValuation w u := le_trans (le_max_right _ _) hs
  have hL231: w 2*maxCoordinateValuation w u < maxCoordinateValuation w u := mul_lt_of_lt_one_left hpos h2
  have hL2: w (u 0+u 1) < maxCoordinateValuation w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) hL231
  have h23: w (u 2+u 3) < maxCoordinateValuation w u := by
    have: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact hL2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : maxCoordinateValuation w u = w (u i) := hi
  have hL401: w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) hL231) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) hL231) (lt_irrefl _)
    · have a: w (u 2) = maxCoordinateValuation w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a: w (u 3) = maxCoordinateValuation w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨w503105, hL35⟩ := hL401
  have hα: w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, hL35, div_le_iff₀ hpos]
    exact h0
  have hβ: w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, hL35, div_le_iff₀ hpos]
    exact h1
  have hL117: w (u 2 / u 3) = 1 := by rw [map_div₀, w503105, hL35, div_self hpos.ne']
  have hL391: w (u 3 / u 2) = 1 := by rw [map_div₀, w503105, hL35, div_self hpos.ne']
  have hL201: subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3) := by
    rw [w347833 D ha0 hL59, w347833 D ha0 hL53,
      w347833 D hL59 hL53]
    ring
  have hL127: subringIdentity D (u 2 / u 3) =
      -((u 0 / u 3)*subringIdentity D (u 0 / u 3)+(u 1 / u 3)*subringIdentity D (u 1 / u 3))*(u 3 / u 2) := by
    rw [w347833 D hL269 hL53, w347833 D ha0 hL53,
      w347833 D hL59 hL53]
    unfold subringIdentity
    have key: (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3)*(D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3)*(D (u 1) / u 1 - D (u 3) / u 3))*(u 3 / u 2)) =
        (D (u 0)+D (u 1)+D (u 2)+D (u 3)) / u 2 -
          D (u 3)*(u 0+u 1+u 2+u 3) / (u 2*u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht: w (subringIdentity D (u 0 / u 1)) ≤ max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3))) := by
    rw [hL201]
    exact w.map_sub _ _
  have hz: w (subringIdentity D (u 2 / u 3)) ≤ max (w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3)))
      (w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))) := by
    rw [hL127, map_mul, hL391, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3*subringIdentity D (u 0 / u 3)) (u 1 / u 3*subringIdentity D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := w226414 h2 hα hβ ht hz
  have hL23: pp D w u 0 1 = w (u 0 / u 3*(u 1 / u 3)*subringIdentity D (u 0 / u 1)^7) := by
    unfold pp
    rw [← hL35, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have hL13: pp D w u 2 3 = w (u 2 / u 3*subringIdentity D (u 2 / u 3)^7) := by
    unfold pp
    rw [← hL35, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hL344: pp D w u 0 3 = w (u 0 / u 3*subringIdentity D (u 0 / u 3)^7) := by
    unfold pp
    rw [← hL35, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hL304: pp D w u 1 3 = w (u 1 / u 3*subringIdentity D (u 1 / u 3)^7) := by
    unfold pp
    rw [← hL35, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at hL23
  rw [map_mul, map_pow, hL117, one_mul] at hL13
  rw [map_mul, map_pow] at hL344 hL304
  have hM: 0 < max (w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3))^7)
      (w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))^7) := by
    rcases hu.atTopAlgebraMap with ⟨j, k, hjk⟩
    by_contra hL233
    push Not at hL233
    have hg0: subringIdentity D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans hL233) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left hL53)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1: subringIdentity D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans hL233) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left hL53)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left hL59
    have hg2: subringIdentity D (u 2 / u 3) = 0 := by rw [hL127, hg0, hg1]; ring
    have he: ∀ m, subringIdentity D (u m) = subringIdentity D (u 3) := by
      intro m
      fin_cases m
      · rw [w347833 D ha0 hL53, sub_eq_zero] at hg0; exact hg0
      · rw [w347833 D hL59 hL53, sub_eq_zero] at hg1; exact hg1
      · rw [w347833 D hL269 hL53, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq: u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have: D (u j / u k) = subringIdentity D (u j / u k)*(u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [w347833 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep: max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [hL344, hL304] at hep
  rw [hL23, hL13]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)
def w276563 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (L Θ: Γ): Prop :=
  w 2 < 1 ∧ IsHomogeneousSubalgebraCondition 2 w δ ∧ BoundMaxOfFnData w δ q ∧ SubmoduleCondition D w δ q u ∧
  (∀ (σ: Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ u) ∧
  Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u ∧ w (lam D (w859662 w u)) = L ∧ L ≠ 0 ∧ primrecSucc L = 0 ∧
  Arithmetic.LevelSeven.dEqAdd D w δ u = Θ^28*L^98 ∧ Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ < 1
theorem w996536 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (d: Fin 4)
    (h: ∀ b, b ≠ d → w (u b) < maxCoordinateValuation w u): False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN: maxCoordinateValuation w u = w (u m) := hm
  have hL64: maxCoordinateValuation w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd: w (u d) < maxCoordinateValuation w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he: u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w hL64 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases hL296: m = d
  · subst hL296
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m hL296
    rw [hN] at hm'
    exact lt_irrefl _ hm'
theorem w436095 {F: Type} [Field F] (w: Valuation F Γ) {v: Fin 4 → F}
    (w573381: v 0 ≠ 0) (h: smallerPairValuationRatio w v < 1) :
    (w (v 0) < maxCoordinateValuation w v ∧ w (v 1) < maxCoordinateValuation w v) ∨ (w (v 2) < maxCoordinateValuation w v ∧ w (v 3) < maxCoordinateValuation w v) := by
  have hN: 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 w573381)
    (w217165.w726496 w v 0)
  unfold smallerPairValuationRatio at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h
theorem w875063 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {v: Fin 4 → F} (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w: Valuation F Γ)
    (hT: ¬ CondSuccCondition D w v → smallerPairValuationRatio w v < 1) :
    smallerPairValuationRatio w v < 1 ∨ ∀ a, w (v a) = maxCoordinateValuation w v := by
  by_cases hn: CondSuccCondition D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have hL23: w (v 0) = w (v 1) := by
      by_contra hL0
      rw [Valuation.map_add_of_distinct_val w hL0] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs: v 2+v 3 = -(v 0+v 1) := by
      have := w573381.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have hL39: w (v 2+v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have hL13: w (v 2) = w (v 3) := by
      by_contra hL0
      rw [Valuation.map_add_of_distinct_val w hL0] at hL39
      exact absurd hL39 (not_lt.2 (le_max_right _ _))
    have hN: 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (w573381.ne 0))
      (w217165.w726496 w v 0)
    by_cases hb: w (v 1) = maxCoordinateValuation w v ∧ w (v 3) = maxCoordinateValuation w v
    · right
      intro a
      fin_cases a
      · exact hL23.trans hb.1
      · exact hb.1
      · exact hL13.trans hb.2
      · exact hb.2
    · left
      unfold smallerPairValuationRatio
      rw [div_lt_one₀ hN, hL23, hL13, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (w217165.w726496 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (w217165.w726496 w v 3) h)
  · exact Or.inl (hT hn)
theorem w903399 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (hN: ∀ a, w (u a) = maxCoordinateValuation w u) (a b c: Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [w217165.w477799 D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (subringIdentity D (u a / u b))) (w (subringIdentity D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have: w (subringIdentity D (u a / u b)+subringIdentity D (u b / u c)) ≤ w (subringIdentity D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have: w (subringIdentity D (u a / u b)+subringIdentity D (u b / u c)) ≤ w (subringIdentity D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le
theorem w627398 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (hN: ∀ a, w (u a) = maxCoordinateValuation w u)
    (h1: pp D w u 0 1 < Arithmetic.LevelSeven.maxWronskianRatio D w u) (h2: pp D w u 0 2 < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (h3: pp D w u 0 3 < Arithmetic.LevelSeven.maxWronskianRatio D w u): False := by
  have h0: ∀ a, pp D w u 0 a < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    have hL489: pp D w u 0 0 < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
      rw [w217165.w243970 D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [hL489, h1, h2, h3]
  have hlt: ∀ a b, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u := fun a b =>
    lt_of_le_of_lt (w903399 D w hu hN a 0 b)
      (max_lt (by rw [w217165.w560660 D w hu]; exact h0 a) (h0 b))
  have hpos: ⊥ < Arithmetic.LevelSeven.maxWronskianRatio D w u := lt_of_le_of_lt bot_le h1
  have hs: Arithmetic.LevelSeven.maxWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c: Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs
theorem w280631 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (hN: ∀ a, w (u a) = maxCoordinateValuation w u) {i j: Fin 3} (hij: i ≠ j)
    (hi: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hj: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u): False := by
  have hT: ∀ a b c, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u → pp D w u b c < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      pp D w u a c < Arithmetic.LevelSeven.maxWronskianRatio D w u := fun a b c h h' =>
    lt_of_le_of_lt (w903399 D w hu hN a b c) (max_lt h h')
  have hS: ∀ a b, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u → pp D w u b a < Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    fun a b h => by rw [w217165.w560660 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [Arithmetic.LevelSeven.pairedWronskianRatio, toFunInvFun, w217165.w428926, swap_apply_def] at hi hj hij
  · exact w627398 D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact w627398 D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact w627398 D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact w627398 D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact w627398 D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact w627398 D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1
theorem w575455 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) {i j: Fin 3}
    (hij: i ≠ j) (hi: smallerPairValuationRatio w (toFunInvFun i u) < 1) (hj: smallerPairValuationRatio w (toFunInvFun j u) < 1): False := by
  have hi' := w436095 w ((w217165.w568921 hu (swap 1 i.succ)).ne 0) hi
  have hj' := w436095 w ((w217165.w568921 hu (swap 1 j.succ)).ne 0) hj
  have key := w996536 hu w
  rw [w217165.w910204] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
theorem w383211: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → ∀ i j: Fin 3,
    Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR: ∀ σ: Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key: ∀ k: Fin 3, Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      smallerPairValuationRatio w (toFunInvFun k u) < 1 ∨ ∀ a, w (u a) = maxCoordinateValuation w u := by
    intro k hk
    have hs: Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun k u) := w217165.w568921 hu (swap 1 k.succ)
    have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun k u) = Arithmetic.LevelSeven.maxWronskianRatio D w u :=
      w217165.w993674 D w u _
    have ht := hG.1.2.2.2.2.2 K F D (toFunInvFun k u) hs w δ q h2 hA hF
      (w217165.w603939 hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases w875063 hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show maxCoordinateValuation w (toFunInvFun k u) = maxCoordinateValuation w u from w217165.w910204 w u _] at e
      simpa only [toFunInvFun, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | w451192
  · rcases key j hj with hsj | w347197
    · exact w575455 hu w hij hsi hsj
    · exact w280631 D w hu.ne w347197 hij hi hj
  · exact w280631 D w hu.ne w451192 hij hi hj
theorem w722106 {F: Type} (u: Fin 4 → F): toFunInvFun 0 u = u := by
  funext i
  simp [toFunInvFun]
theorem w604001 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (a b: Fin 4 × Fin 4)
    (h: Arithmetic.LevelSeven.pp D S.finsuppStrictBound u a.1 a.2 < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u b.1 b.2) :
    Arithmetic.LevelSeven.pp D (S.w d) u a.1 a.2 < Arithmetic.LevelSeven.pp D (S.w d) u b.1 b.2 := by
  have key: ∀ v: Valuation F Γ, Arithmetic.LevelSeven.pp D v u a.1 a.2 < Arithmetic.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1*u a.2*subringIdentity D (u a.1 / u a.2)^7) <
        v (u b.1*u b.2*subringIdentity D (u b.1 / u b.2)^7) := by
    intro v
    unfold Arithmetic.LevelSeven.pp
    have h0: 0 < maxCoordinateValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact w217165.w015464 S d h
theorem w445379 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (σ: Perm (Fin 4)) (h: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  rw [LocalOrders.w497283, LocalOrders.w497283] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (w604001 S d hu (σ 0, σ 1) c hc.1)
    (w604001 S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))
theorem w085025 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (h2: w 2 < 1) (hs: smallerPairValuationRatio w u ≤ w 2) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have h0: 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold smallerPairValuationRatio at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact w767637 hu w h2 h
  · have hA: Arithmetic.LevelSeven.SubMatrixRelEqCases D (existsFrameFlat u) := by
      rw [w217165.w960589]
      exact w217165.w498166 hu _
    have hm: max (w (existsFrameFlat u 0)) (w (existsFrameFlat u 1)) ≤ w 2*maxCoordinateValuation w (existsFrameFlat u) := by
      rw [w217165.w772227]
      exact h
    have := w767637 hA w h2 hm
    rwa [w217165.w034172, w217165.w960589,
      w217165.w993674] at this
theorem w154119 (hG: placeMax) (hQ: w200138) {K F: Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B: Set F} (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (y: C.V) (d0: (C.S y).Dir)
    (h0: Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d0) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d0) u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  obtain ⟨q0, hL17⟩ := (w217165.w415805 hG hQ K F D u hu hL3 B hB C y).1
  have hL30 := ((w217165.w415805 hG hQ K F D u hu hL3 B hB C y).2 q0 hL17).1
  obtain ⟨t, ht, -⟩ := C.levelSeven y
  have hL83: Flat u (C.S y) := ((hQ K F D u hu hL3 B hB C).1.2 y).1
  have hz: NonnegativeMaxNonnegativeCondition D (C.S y).finsuppStrictBound u := by
    by_contra hn
    have hL57: ∀ d, ¬ NonnegativeMaxNonnegativeCondition D ((C.S y).w d) u := by
      by_cases hO: ArithmeticLevelSevenCondition (C.S y).finsuppStrictBound u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hL17 (C.frob y) hL30 hn
          hO).2 hL83
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hL17 (C.frob y) hL30 hn
          hO).2 hL83).1
    exact hL57 d0 ⟨0, by rw [w722106]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have hL359 := w445379 (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have hL15 := w217165.w487600 (C.S y) d0
  have hL422 := (w217165.w819069 hG hQ K F D u hu hL3 B hB C y d0).1
  have hj0: j = 0 := w383211 hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) hL15
    ((C.S y).ap d0) (C.frob y d0) hL422 j 0 hL359 (by rw [w722106]; exact h0)
  subst hj0
  rw [w722106] at hj
  refine ⟨hj, fun d => ?_⟩
  have := w445379 (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this
theorem w317772 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0) {B: Set F} (C: ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    {y y' : C.V} {d: (C.S y).Dir} {d' : (C.S y').Dir} (hE: C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h: Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y').w d') u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, w706548⟩ := C.edge _ _ hE
  have hT: w247807 ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := w706548
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (LocalOrders.w093812 hT hu (0, 1) c hc.1)
    (LocalOrders.w093812 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))
theorem w613445: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have w424931: ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact w154119 hG hQ hL1 hL3 hB C b e' (w317772 hL1.ne C hE (ha.2 e))
  have hL142: ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact w424931 _ _ hbc ih
  have hL205: ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := w154119 hG hQ hL1 hL3 hB C x d
    (w085025 hL1 _ (w217165.w487600 (C.S x) d) hxd)
  have hL251 := hL142 x C.root (hL205 x (C.conn x)) hPx
  exact hL142 C.root y (C.conn y) hL251
theorem w177998 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring
end TwoAdicBounds
end Arithmetic.FourTermFunctionFields
end
end
