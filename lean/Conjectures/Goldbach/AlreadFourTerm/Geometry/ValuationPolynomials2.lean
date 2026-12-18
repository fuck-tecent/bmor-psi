import Conjectures.Goldbach.AlreadFourTerm.Geometry.ValuationPolynomials1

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
namespace w881148
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
theorem w640327 (u: Fin 4 → F) (hu: ∀ i, u i ∈ L) (u0: ∀ i, u i ≠ 0) {M: F} (hM: M ∈ L)
    (M0: M ≠ 0)
    (k: ℕ) (hk: k ≤ 8) :
    u 0^(2: ℤ)*u 1^(2: ℤ)*u 2^(2: ℤ)*u 3^(2: ℤ)*M^(7: ℤ)*u 0^(-(k: ℤ))
      ∈ univImage 400 L := by
  have s := fun i (n: ℤ) => w947218 (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n: ℤ) => zpow_ne_zero n (u0 i)
  have h := w168715 (w168715 (w168715 (w168715 (w168715 (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (w947218 hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k: ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact v319936 (by simp; omega) h
theorem w178402 (m: Fin 4 → ℤ) (h1: 7 ∣ m 1 - m 0) (h2: 7 ∣ m 2 - m 0) (h3: 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h: ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this
theorem w530720 (m: Fin 4 → ℤ) (h: ∃ j, ∀ i, m i = m j ∨ m j+7 ≤ m i) :
    ∃ scaledMinorValuationRatio, (m 0 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio+7 ≤ m 0) ∧ (m 1 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio+7 ≤ m 1) ∧ (m 2 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio+7 ≤ m 2) ∧
      (m 3 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio+7 ≤ m 3) ∧ (m 0 = scaledMinorValuationRatio ∨ m 1 = scaledMinorValuationRatio ∨ m 2 = scaledMinorValuationRatio ∨ m 3 = scaledMinorValuationRatio) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
  {D: Derivation K F F} {δ q: F → F}
theorem w960425 (w573381: ∀ g, logLeNatAbs (v g) = 0) (ht: primrecSucc (v t) = 1) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    primrecSucc (v (-x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [neg_div, Valuation.map_neg, w752792 w573381 ht hx hy]
theorem w201681 (e: w579524 D δ q v t) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    v (subringIdentity D (x / y)) ≤ v t^(-(if primrecSucc (v x) = primrecSucc (v y) then 0 else 1: ℤ)) := by
  apply w879403 e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [w752792 e.w473521 e.ht hx hy]; omega
  · left; rfl
theorem w681276 (e: w579524 D δ q v t) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    v (subringIdentity D (-x / y)) ≤ v t^(-(if primrecSucc (v x) = primrecSucc (v y) then 0 else 1: ℤ)) := by
  have: subringIdentity D (-x / y) = subringIdentity D (x / y) := by
    unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact w201681 e hx hy
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
  {D: Derivation K F F} {δ q: F → F}
theorem w704845 (e: w579524 D δ q v t) (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (hL: ∀ i, u i ∈ L) (hM: prodMemF D δ q u ∈ L)
    (hmax: w (u 0) = maxCoordinateValuation w u)
    (hL3: ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j))+7 ≤ primrecSucc (v (u i)))
    (hX: (∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  have hL5: prodMemF D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1: (∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0 = u 0^(2: ℤ)*u 1^(2: ℤ) *
      u 2^(2: ℤ)*u 3^(2: ℤ)*prodMemF D δ q u^(7: ℤ)*u 0^(-((8: ℕ): ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2: (∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0 =
      u 0^2*u 1^2*u 2^2*u 3^2*prodMemF D δ q u^7*(u 0)⁻¹^8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm: (∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact w640327 u hL hL0 hM hL5 8 (by norm_num)
  have hL2: ∀ j, primrecSucc (v (u 0)) ≤ primrecSucc (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 0) (hL0 j) (hL0 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => primrecSucc (v (u i))) hL3
  have m1 := hL2 1; have w066881 := hL2 2; have hL35 := hL2 3
  set n: ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 2)) = primrecSucc (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 2)) = primrecSucc (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf: v (prodMemF D δ q u) ≤ v t^(-n + -n) := by
    unfold prodMemF
    refine w438391 e (div_ne_zero (neg_ne_zero.mpr (hL0 1)) (hL0 3))
      (div_ne_zero (neg_ne_zero.mpr (hL0 2)) (hL0 3))
      (w202979 ht w573381 (w681276 e (hL0 1) (hL0 3)) ?_) (w202979 ht w573381 (w681276 e (hL0 2) (hL0 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (hL0 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (hL0 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (hL0 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (hL0 3)) 2)) (v057790 ht w573381 hf 7)) (v057790 ht w573381 (w038499 ht w573381 (hL0 0)) 8)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
  {D: Derivation K F F} {δ q: F → F}
theorem w313308 (e: w579524 D δ q v t) (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (hL: ∀ i, u i ∈ L)
    (hM: u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2 ∈ L)
    (hL22: w (u 2) = maxCoordinateValuation w u) (hL20: w (u 3) = maxCoordinateValuation w u)
    (hL3: ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j))+7 ≤ primrecSucc (v (u i)))
    (hX: (∏ i, u i)^2 *
      (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D
          (u 1 / u 3)*gam D u / u 2)^7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i)^2 *
      (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D
          (u 1 / u 3)*gam D u / u 2)^7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i)^2 *
      (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D
          (u 1 / u 3)*gam D u / u 2)^7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  set M := u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D
      (u 1 / u 3)*gam D u / u 2 with w357003
  have hL5: M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1: (∏ i, u i)^2*M^7 / u 0 = u 0^(2: ℤ)*u 1^(2: ℤ) *
      u 2^(2: ℤ)*u 3^(2: ℤ)*M^(7: ℤ)*u 0^(-((1: ℕ): ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2: (∏ i, u i)^2*M^7 / u 0 =
      u 0^2*u 1^2*u 2^2*u 3^2*M^7*(u 0)⁻¹^1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm: (∏ i, u i)^2*M^7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact w640327 u hL hL0 hM hL5 1 (by norm_num)
  have hL2: ∀ j, primrecSucc (v (u 2)) ≤ primrecSucc (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 2) (hL0 j) (hL0 2)
      (hL22 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have hL33: ∀ j, primrecSucc (v (u 3)) ≤ primrecSucc (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 3) (hL0 j) (hL0 3)
      (hL20 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => primrecSucc (v (u i))) hL3
  have m0 := hL2 0; have m1 := hL2 1; have hL35 := hL2 3; have w066881 := hL33 2
  have hL23: prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [prodMemF, Equiv.swap_apply_of_ne_of_ne]
  set n1: ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 3)) then 0 else 1 with hn1
  have hL38: (n1 = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set w570428: ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) then 0 else 1 with hn2
  have hL40: (w570428 = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3))) ∨ w570428 = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set hL6: ℤ := if primrecSucc (v (u 0)) = primrecSucc (v (u 1)) then 0 else 1 with hn3
  have hL42: (hL6 = 0 ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 1))) ∨ hL6 = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf: v (prodMemF D δ q (u ∘ Equiv.swap 0 2)) ≤ v t^(-n1 + -n1) := by
    rw [hL23]
    refine w438391 e (div_ne_zero (neg_ne_zero.mpr (hL0 1)) (hL0 3))
      (div_ne_zero (neg_ne_zero.mpr (hL0 0)) (hL0 3))
      (w202979 ht w573381 (w681276 e (hL0 1) (hL0 3)) ?_) (w202979 ht w573381 (w681276 e (hL0 0) (hL0 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hL34: v (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2) ≤
      v t^(primrecSucc (v (u 0))+(-n1 + -n1)+2 * -primrecSucc (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact w221899 ht w573381 (w221899 ht w573381 (w837168 ht w573381 (hL0 0)) hf) (v057790 ht w573381 (w038499 ht w573381 (hL0 2)) 2)
  have hL21: v (gam D u) ≤ v t^(-hL6) := by
    unfold gam
    refine w925231 ht w573381 (w201681 e (hL0 0) (hL0 1)) (w201681 e (hL0 2) (hL0 3)) le_rfl ?_
    split_ifs <;> omega
  have hL36: v (subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤ v t^(-w570428 + -hL6 + -primrecSucc (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact w221899 ht w573381 (w221899 ht w573381 (w201681 e (hL0 1) (hL0 3)) hL21) (w038499 ht w573381 (hL0 2))
  have hE := w925231 ht w573381 hL34 hL36 (min_le_left _ _) (min_le_right _ _)
  rw [← w357003] at hE
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (hL0 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (hL0 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (hL0 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (hL0 3)) 2)) (v057790 ht w573381 hE 7)) (v057790 ht w573381 (w038499 ht w573381 (hL0 0)) 1)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega
end
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {v w: Valuation F Γ} {t: F} {L: List F}
  {D: Derivation K F F} {δ q: F → F}
theorem w634920 (e: w579524 D δ q v t) (hT: ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (hsum: ∑ i, u i = 0) (hL4: u 0+u 1 ≠ 0)
        (hL: ∀ i, u i ∈ L)
    (hL17: u 0+u 1 ∈ L) (hM: gam_3 D δ q u ∈ L) (hN: CondSuccCondition D w u)
    (hL3: ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j))+7 ≤ primrecSucc (v (u i)))
    (hX: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have hL5: gam_3 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 = u 0^(2: ℤ)*u 1^(2: ℤ) *
      u 2^(2: ℤ)*u 3^(2: ℤ)*gam_3 D δ q u^(7: ℤ)*u 0^(-((8: ℕ): ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 =
      u 0^2*u 1^2*u 2^2*u 3^2*gam_3 D δ q u^7*(u 0)⁻¹^8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm: (∏ i, u i)^2*(gam_3 D δ q u / u 0)^7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact w640327 u hL hL0 hM hL5 8 (by norm_num)
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => primrecSucc (v (u i))) hL3
  rw [Fin.sum_univ_four] at hsum
  have hw01: w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have hL32: w (u 2) = w (u 3) := by
    have h23: u 2+u 3 = -(u 0+u 1) := by linear_combination hsum
    have: w (u 2+u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have hL43 := w911380 hT (hL 0) (hL 1) hw01
  have hL27 := w911380 hT (hL 2) (hL 3) hL32
  have s1 := w345936 w573381 ht hT hL17 (hL 1) hL4 (hL0 1) hn1.le
  have hL41 := w345936 w573381 ht hT hL17 (hL 3) hL4 (hL0 3) hn3.le
  set s := primrecSucc (v (u 0+u 1))
  set hL8: ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) then 0 else 1 with w446949
  have hL39: (hL8 = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3))) ∨ hL8 = 1 := by
    rw [w446949]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb: ℤ := if s = primrecSucc (v (u 3)) then 0 else 1 with hnb
  set hL1: ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ s = primrecSucc (v (u 3)) then 0 else 1 with w484146
  have hL37: (hL1 = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ s = primrecSucc (v (u 3))) ∨ hL1 = 1 := by
    rw [w484146]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hL15: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero hL4 (hL0 3)
  have hL26: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL0 1)) (hL0 3)
  have hvb: v ((u 0+u 1) / u 3) ≤ v t^(s - primrecSucc (v (u 3))) := by
    have := w837168 ht w573381 hL15; rwa [w752792 w573381 ht hL4 (hL0 3)] at this
  have hL11: v (subringIdentity D (-u 1 / u 3)) ≤ v t^(-hL8) := w681276 e (hL0 1) (hL0 3)
  have hL19: v (subringIdentity D ((u 0+u 1) / u 3)) ≤ v t^(-nb) := w201681 e hL4 (hL0 3)
  have hf: v (natDegreeIdentity D δ q (-u 1 / u 3) ((u 0+u 1) / u 3)) ≤ v t^(-hL1 + -hL1) := by
    refine w438391 e hL26 hL15 (w202979 ht w573381 hL11 ?_) (w202979 ht w573381 hL19 ?_)
    · simp only [w484146, w446949]; split_ifs <;> omega
    · simp only [w484146, hnb]; split_ifs <;> omega
  have hnum := w925231 ht w573381 (w221899 ht w573381 (v057790 ht w573381 hvb 2) hf)
    (w221899 ht w573381 (w221899 ht w573381 hvb hL11) (v381367 ht w573381 hL19 hL11 (c := -hL1)
             (by simp only [w484146, hnb]; split_ifs <;> omega)
      (by simp only [w484146, w446949]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b: 1+(u 0+u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (hL0 3), add_mul, div_mul_cancel₀ _ (hL0 3)]; linear_combination hsum
  have hL28: v (1+(u 0+u 1) / u 3) = 1 := by
    rw [h1b, v994837 w573381 ht (div_ne_zero (neg_ne_zero.mpr (hL0 2)) (hL0 3)),
      w960425 w573381 ht (hL0 2) (hL0 3), hL27, sub_self, zpow_zero]
  have hA: v (gam_3 D δ q u) ≤ v t^(min (2*(s - primrecSucc (v (u 3)))+(-hL1 + -hL1))
      (s - primrecSucc (v (u 3)) + -hL8 + -hL1)) := by
    unfold gam_3
    simp only
    rw [map_div₀, map_pow, hL28, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (hL0 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (hL0 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (hL0 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (hL0 3)) 2)) (v057790 ht w573381 hA 7)) (v057790 ht w573381 (w038499 ht w573381 (hL0 0)) 8)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega
end
end w881148
theorem w881148: w913223 := by
  intro K F _ _ _ _ _ D u w871936 S q0 q hB hF0 hF hL3 d k w340607 w867565
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, hL18, w351038⟩ := w340607
  have h2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have e: w881148.w579524 D (S.δ d) (q d) v t :=
    { w473521 := hPl.1, ht := ht, hD := hD, hδ := fun g => (hL18 g).1, hq := fun g => (hL18 g).2,
      two := by
        rw [w881148.v994837 hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := rangeEqTop D (S.δ d) u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => gamEquiv D (S.δ d) (q d) (u ∘ σ) with w842274
  have hT: ∀ g ∈ univImage 400 L, primrecSucc (S.w d g) = primrecSucc (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := w351038
  have hL10: ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2: ∀ i j, u i+u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have hL14: ∀ σ: Equiv.Perm (Fin 4), ∀ x ∈ gamEquiv D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have hL29 := hL3 v hPl ⟨t, ht⟩
  obtain ⟨hL13, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have hL25: ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u hL13)) ∨ primrecSucc (v (u hL13))+7 ≤ primrecSucc (v (u i)) := by
    intro i; have := hL29 i; simp only [valuationIdentity, maxCoordinateValuation, hj1] at this; omega
  obtain ⟨hL16, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold normedFieldEqNorm at w867565 ⊢
  split_ifs at w867565 ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => w871936.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => hL10 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans w871936.eq
    have hL31: (u ∘ σ) 0+(u ∘ σ) 1 ≠ 0 := w871936.off _ _ (σ.injective.ne (by decide))
    have hL12: ∃ j, ∀ i, primrecSucc (v ((u ∘ σ) i)) = primrecSucc (v ((u ∘ σ) j)) ∨
        primrecSucc (v ((u ∘ σ) j))+7 ≤ primrecSucc (v ((u ∘ σ) i)) :=
      ⟨σ.symm hL13, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact hL25 (σ i)⟩
    have hX: (∏ i, (u ∘ σ) i)^2*E^7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply w867565; simp only [isUnitIffEval]; rw [h]; simp
    have key: 0 ≤ primrecSucc (S.w d ((∏ i, (u ∘ σ) i)^2*E^7 / (u ∘ σ) 0)) ∧
        (primrecSucc (S.w d ((∏ i, (u ∘ σ) i)^2*E^7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ primrecSucc (v ((u ∘ σ) i)) - primrecSucc (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, w304552, w078760, hE⟩⟩
      · rw [hE] at hX ⊢
        exact w881148.w634920 e hT _ hne' hsum' hL31 hL' (hL2 _ _) (hL14 σ _
            (by simp [gamEquiv])) hN hL12 hX
      · rw [hE] at hX ⊢
        exact w881148.w704845 e hT _ hne' hL' (hL14 σ _ (by simp [gamEquiv])) hmax hL12 hX
      · rw [hE] at hX ⊢
        exact w881148.w313308 e hT _ hne' hL' (hL14 σ _ (by simp [gamEquiv])) w304552 w078760 hL12 hX
    have hL24: primrecSucc (isUnitIffEval (S.w d) (u ∘ σ) E) =
        7*primrecSucc (S.w d ((∏ i, (u ∘ σ) i)^2*E^7 / (u ∘ σ) 0)) := by
      unfold isUnitIffEval; rw [w881148.w650837]; push_cast; ring
    rw [hL24]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm hL16)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold valuationIdentity maxCoordinateValuation
    rw [hj0, (hT _ (w881148.w471959 (hL10 i))).1, (hT _ (w881148.w471959 (hL10 hL16))).1]
    exact this
  · exact absurd rfl w867565
end Arithmetic.LevelSeven
end
end

/- P.M51787 · DirectionalValuations.MemOfFnMemAppendLeft -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w869680
variable {F: Type} [Field F]
def w463224 (L: List F) (B: ℕ): Set F :=
  {g | ∃ e: Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i^e i}
lemma w886766 {L: List F} {B: ℕ} {g: F} (hg: g ∈ w463224 L B): g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h: L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h
lemma w202658 {L: List F} {B B' : ℕ} (h: B ≤ B'): w463224 L B ⊆ w463224 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩
lemma w915819 {L: List F} {B: ℕ} (h: B ≤ 400): w463224 L B ⊆ univImage 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩
lemma w350893 (L: List F): (1: F) ∈ w463224 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
lemma w150479 {L: List F} {x: F} (hx: x ∈ L) (h0: x ≠ 0): x ∈ w463224 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have: j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
lemma w046256 {L: List F} {hL0 w643057: ℕ} {g h: F} (hg: g ∈ w463224 L hL0) (hh: h ∈ w463224 L w643057) :
    g*h ∈ w463224 L (hL0+w643057) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e+f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0: L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]
lemma w976245 {L: List F} {B: ℕ} {g: F} (hg: g ∈ w463224 L B): g⁻¹ ∈ w463224 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]
variable (L: List F) (w w' : Valuation F Γ)
def R (B: ℕ) (x x' : Γ): Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ w463224 L B, x = w g ∧ x' = w' g
def w580312: Prop := ∀ g ∈ univImage 400 L, (w g ≤ 1 ↔ w' g ≤ 1)
variable {L w w'}
lemma w673854 {B B' : ℕ} (h: B ≤ B') {x x' : Γ} (hx: R L w w' B x x'): R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, w202658 h hg, rfl, rfl⟩
lemma w218859: R L w w' 0 1 1 := Or.inr ⟨1, w350893 L, by simp, by simp⟩
lemma w916841 {x: F} (hx: x ∈ L): R L w w' 1 (w x) (w' x) := by
  by_cases h0: x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, w150479 hx h0, rfl, rfl⟩
lemma v808235 {hL0 w643057: ℕ} {x x' y y' : Γ} (hx: R L w w' hL0 x x') (hy: R L w w' w643057 y y') :
    R L w w' (hL0+w643057) (x*y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g*h, w046256 hg hh, by simp, by simp⟩
lemma w646333 {B: ℕ} {x x' : Γ} (hx: R L w w' B x x'): R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, w976245 hg, by simp, by simp⟩
lemma w353745 {hL0 w643057: ℕ} {x x' y y' : Γ} (hx: R L w w' hL0 x x') (hy: R L w w' w643057 y y') :
    R L w w' (hL0+w643057) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact v808235 hx (w646333 hy)
lemma w791815 {B: ℕ} {x x' : Γ} (n: ℕ) (hx: R L w w' B x x') :
    R L w w' (n*B) (x^n) (x' ^ n) := by
  induction n with
  | zero => simpa using (w218859: R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact v808235 ih hx
lemma w779143 {B: ℕ} {x x' : Γ} (hx: R L w w' B x x'): x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [w886766 hg]
lemma w998467 (hA: w580312 L w w') {hL0 w643057: ℕ} (hB: hL0+w643057 ≤ 400) {x x' y y' : Γ}
    (hx: R L w w' hL0 x x') (hy: R L w w' w643057 y y'): x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [w886766 hg]
  have h0 := w886766 hh
  have key := hA (g*h⁻¹) (w915819 hB (w046256 hg (w976245 hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key
lemma w896455 (hA: w580312 L w w') {hL0 w643057: ℕ} (hB: hL0+w643057 ≤ 400) {x x' y y' : Γ}
    (hx: R L w w' hL0 x x') (hy: R L w w' w643057 y y'): x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, w998467 hA (by omega) hy hx]
lemma w282092 (hA: w580312 L w w') {hL0 w643057: ℕ} (hB: hL0+w643057 ≤ 400) {x x' y y' : Γ}
    (hx: R L w w' hL0 x x') (hy: R L w w' w643057 y y'): x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, w998467 hA hB hx hy, w998467 hA (by omega) hy hx]
lemma w474786 {B: ℕ} {x x' y y' : Γ} (hxy: x ≤ y ↔ x' ≤ y')
    (hx: R L w w' B x x') (hy: R L w w' B y y'): R L w w' B (max x y) (max x' y') := by
  by_cases h: x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx
lemma w527353 (hA: w580312 L w w') {B: ℕ} (hB: B+B ≤ 400) {x x' y y' : Γ}
    (hx: R L w w' B x x') (hy: R L w w' B y y'): R L w w' B (max x y) (max x' y') :=
  w474786 (w998467 hA hB hx hy) hx hy
lemma w364282 (hA: w580312 L w w') {B: ℕ} (hB: B+B ≤ 400) {x x' y y' : Γ}
    (hx: R L w w' B x x') (hy: R L w w' B y y'): R L w w' B (min x y) (min x' y') := by
  by_cases h: x ≤ y
  · rw [min_eq_left h, min_eq_left ((w998467 hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((w998467 hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy
lemma w881402 (hA: w580312 L w w') {B: ℕ} (hB: B+B ≤ 400) {ι: Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf: ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle: ∀ d, f' d ≤ f' c := fun d =>
    (w998467 hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c
lemma w490845 {B: ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp: p ↔ p') {a a' b b' : Γ}
    (ha: R L w w' B a a') (hb: R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h: p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb
lemma w918935 {B: ℕ} (f f' : Fin 4 → Γ) (hf: ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B+B+B+B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact v808235 (v808235 (v808235 (hf 0) (hf 1)) (hf 2)) (hf 3)
lemma v671275 {α: Type} {P Q: α → Prop} (hPQ: ∀ a, P a ↔ Q a) (h: ∃ a, P a)
    (h' : ∃ a, Q a): h.choose = h'.choose := by
  have: P = Q := funext fun a => propext (hPQ a)
  subst this; rfl
section w488053
variable {K: Type} [Field K] [Algebra K F]
def w161820 (D: Derivation K F F) (δ: F → F) (L: List F) (v: Fin 4 → F): Prop :=
  ∀ i j k, v i ∈ L ∧ v i+v j ∈ L ∧ subringIdentity D (v i / v j) ∈ L ∧ jjImpl D δ (v i / v k) (v j / v k) ∈ L
variable {D: Derivation K F F} {δ q: F → F} {L: List F} {w w' : Valuation F Γ}
lemma w161820.comp {v: Fin 4 → F} (w573381: w161820 D δ L v) (f: Fin 4 → Fin 4): w161820 D δ L (v ∘ f) :=
  fun i j k => w573381 (f i) (f j) (f k)
lemma w161820.toFunInvFun {v: Fin 4 → F} (w573381: w161820 D δ L v) (i: Fin 3): w161820 D δ L (toFunInvFun i v) :=
  w573381.comp (Equiv.swap 1 i.succ)
omit [Field F] in
lemma w623313 (v: Fin 4 → F): existsFrameFlat v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl
lemma w161820.existsFrameFlat {v: Fin 4 → F} (w573381: w161820 D δ L v): w161820 D δ L (existsFrameFlat v) := by
  rw [w623313]; exact w573381.comp _
variable (hA: w580312 L w w') {v: Fin 4 → F} (w573381: w161820 D δ L v)
include hA w573381
lemma w278785: R L w w' 1 (maxCoordinateValuation w v) (maxCoordinateValuation w' v) := by
  unfold maxCoordinateValuation; exact w881402 hA (by norm_num) _ _ fun i => w916841 (w573381 i i i).1
lemma w922769 (i j: Fin 4): R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact w673854 (by norm_num) (w353745 (v808235 (v808235 (w916841 (w573381 i j i).1) (w916841 (w573381 j i i).1))
    (w791815 7 (w916841 (w573381 i j i).2.2.1))) (w791815 2 (w278785 hA w573381)))
lemma w542080: R L w w' 11 (maxWronskianRatio D w v) (maxWronskianRatio D w' v) := by
  unfold maxWronskianRatio; exact w881402 hA (by norm_num) _ _ fun c => w922769 hA w573381 c.1 c.2
lemma w208695: R L w w' 11 (pairedWronskianRatio D w v) (pairedWronskianRatio D w' v) := by
  unfold pairedWronskianRatio; exact w527353 hA (by norm_num) (w922769 hA w573381 0 1) (w922769 hA w573381 2 3)
lemma w285600: R L w w' 15 (matrixIdentityEqToP D w δ v) (matrixIdentityEqToP D w' δ v) := by
  unfold matrixIdentityEqToP; simp only [map_mul, map_pow, map_prod]
  exact w673854 (by norm_num) (w353745 (v808235 (w918935 _ _ fun i => w916841 (w573381 i i i).1)
    (w791815 7 (w916841 (w573381 1 2 3).2.2.2))) (w791815 4 (w278785 hA w573381)))
lemma w983304: R L w w' 2 (smallerPairValuationRatio w v) (smallerPairValuationRatio w' v) := by
  unfold smallerPairValuationRatio
  exact w673854 (by norm_num) (w353745 (w364282 hA (by norm_num)
    (w527353 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w916841 (w573381 1 1 1).1))
    (w527353 hA (by norm_num) (w916841 (w573381 2 2 2).1) (w916841 (w573381 3 3 3).1))) (w278785 hA w573381))
lemma w752718: CondSuccCondition D w v ↔ CondSuccCondition D w' v := by
  unfold CondSuccCondition
  rw [w896455 hA (by norm_num) (w208695 hA w573381) (w542080 hA w573381),
    w896455 hA (by norm_num) (w916841 (w573381 0 1 0).2.1) (w916841 (w573381 1 1 1).1),
    w896455 hA (by norm_num) (w916841 (w573381 0 1 0).2.1) (w916841 (w573381 3 3 3).1)]
lemma w742843 (hj: nonnegativeMaxNonnegative D δ v ∈ L): R L w w' 15 (maxNonnegative D w δ v) (maxNonnegative D w' δ v) := by
  unfold maxNonnegative
  refine w490845 (w752718 hA w573381) ?_ (w490845 (w282092 hA (by norm_num) (w916841 (w573381 0 0 0).1)
    (w278785 hA w573381)) (w285600 hA w573381) (w285600 hA w573381.existsFrameFlat))
  simp only [map_mul, map_pow, map_prod]
  exact w673854 (by norm_num) (v808235 (v808235 (w918935 _ _ fun i => w916841 (w573381 i i i).1)
    (w791815 7 (w916841 hj))) (w791815 3 (w278785 hA w573381)))
end w488053
lemma w059870 {L: List F} {w w' : Valuation F Γ} {B: ℕ} {a1 a2 a3 w560602 w747348 w583709 w462446 w810668: Γ}
    (r1: R L w w' B a1 w747348) (r2: R L w w' B a2 w583709) (hL4: R L w w' B a3 w462446)
    (hL7: R L w w' B w560602 w810668) (h12: a1 ≤ a2 ↔ w747348 ≤ w583709) (hL3: a3 ≤ w560602 ↔ w462446 ≤ w810668)
    (h13: a1 ≤ a3 ↔ w747348 ≤ w462446) (hL9: a1 ≤ w560602 ↔ w747348 ≤ w810668) (h23: a2 ≤ a3 ↔ w583709 ≤ w462446)
    (hL10: a2 ≤ w560602 ↔ w583709 ≤ w810668) :
    R L w w' B (max (max a1 a2) (max a3 w560602)) (max (max w747348 w583709) (max w462446 w810668)) := by
  refine w474786 ?_ (w474786 h12 r1 r2) (w474786 hL3 hL4 hL7)
  have hL8: (max a1 a2 = a2 ∧ max w747348 w583709 = w583709) ∨ (max a1 a2 = a1 ∧ max w747348 w583709 = w747348) := by
    by_cases c: a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have hL5: (max a3 w560602 = w560602 ∧ max w462446 w810668 = w810668) ∨ (max a3 w560602 = a3 ∧ max w462446 w810668 = w462446) := by
    by_cases c: a3 ≤ w560602
    · exact Or.inl ⟨max_eq_right c, max_eq_right (hL3.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (hL3.mpr h))⟩
  rcases hL8 with ⟨h1, w860464⟩ | ⟨h1, w860464⟩ <;> rcases hL5 with ⟨h3, w977972⟩ | ⟨h3, w977972⟩ <;>
    rw [h1, w860464, h3, w977972] <;> assumption
lemma w552405 (T E S J: Γ) :
    (T^7*E^2 / S^5)^7 ≤ (S*E)^6*J^8 ↔ T^49*E^8 / S^41 ≤ J^8 := by
  by_cases hE: E = 0
  · subst hE; simp
  by_cases hS: S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1: (T^7*E^2)^7 = T^49*E^8*E^6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2: (S*E)^6*J^8*(S^5)^7 = J^8*S^41*E^6 := by
    rw [mul_pow, ← pow_mul, show S^41 = S^6*S^(5*7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]
lemma w722001 (P J: Γ): P^6*J^8 ≤ J^14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases hL1: J = 0
  · subst hL1; simp
  rw [show J^14 = J^6*J^8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 hL1)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [hL1]
lemma w161546 (B J: Γ): B^7 ≤ J^14 ↔ B ≤ J^2 := by
  rw [show J^14 = (J^2)^7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
lemma w069267 (A B: Γ): A^7 ≤ B^7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)
section w675371
variable {K: Type} [Field K] [Algebra K F]
variable {D: Derivation K F F} {δ q: F → F} {L: List F} {w w' : Valuation F Γ}
variable (hA: w580312 L w w')
include hA
lemma w155860 {v: Fin 4 → F} (w573381: w161820 D δ L v) (hj: nonnegativeMaxNonnegative D δ v ∈ L) :
    R L w w' 322 (maxNonnegative_2 D w δ v) (maxNonnegative_2 D w' δ v) := by
  have hE := w542080 hA w573381
  have hN := w208695 hA w573381
  have hS := w983304 hA w573381
  have hL1 := w742843 hA w573381 hj
  have hT := w353745 (w916841 (w := w) (w' := w') (w573381 0 1 0).2.1) (w278785 hA w573381)
  have hB := w353745 (v808235 (w791815 7 hT) (w791815 2 hE)) (w791815 5 hS)
  have hSE := v808235 hS hE
  have hQ := w353745 (v808235 (w791815 49 hT) (w791815 8 hE)) (w791815 41 hS)
  unfold maxNonnegative_2
  refine w059870 (w673854 (by norm_num) (w791815 7 (v808235 hE hN))) (w673854 (by norm_num) (w791815 7 hB))
    (w673854 (by norm_num) (v808235 (w791815 6 hSE) (w791815 8 hL1))) (w673854 (by norm_num) (w791815 14 hL1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [w069267, w069267]; exact w998467 hA (by norm_num) (v808235 hE hN) hB
  · rw [w722001, w722001]; exact or_congr (w779143 hL1) (w998467 hA (by norm_num) hSE hL1)
  · exact w998467 hA (by norm_num) (w791815 7 (v808235 hE hN)) (v808235 (w791815 6 hSE) (w791815 8 hL1))
  · exact w998467 hA (by norm_num) (w791815 7 (v808235 hE hN)) (w791815 14 hL1)
  · rw [w552405, w552405]; exact w998467 hA (by norm_num) hQ (w791815 8 hL1)
  · rw [w161546, w161546]; exact w998467 hA (by norm_num) hB (w791815 2 hL1)
lemma w965331 {u: Fin 4 → F} (w573381: w161820 D δ L u): NonnegativeMaxNonnegativeCondition D w u ↔ NonnegativeMaxNonnegativeCondition D w' u := by
  unfold NonnegativeMaxNonnegativeCondition
  exact exists_congr fun i => w896455 hA (by norm_num) (w208695 hA (w573381.toFunInvFun i)) (w542080 hA w573381)
lemma w421464 {u: Fin 4 → F} (w573381: w161820 D δ L u) (hj: ∀ i, nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ L) :
    R L w w' 322 (dEqAdd D w δ u) (dEqAdd D w' δ u) := by
  unfold dEqAdd
  by_cases h: NonnegativeMaxNonnegativeCondition D w u
  · have h' := (w965331 hA w573381).mp h
    rw [dif_pos h, dif_pos h',
      v671275 (fun i => w896455 hA (by norm_num) (w208695 hA (w573381.toFunInvFun i)) (w542080 hA w573381)) h h']
    exact w155860 hA (w573381.toFunInvFun _) (hj _)
  · have h' : ¬ NonnegativeMaxNonnegativeCondition D w' u := fun h' => h ((w965331 hA w573381).mpr h')
    rw [dif_neg h, dif_neg h']
    exact w673854 (by norm_num) (w791815 14 (w527353 hA (by norm_num)
      (w673854 (by norm_num: 11 ≤ 15) (w542080 hA w573381))
      (w881402 hA (by norm_num) _ _ fun k => w285600 hA (w573381.comp (Equiv.swap 0 k)))))
lemma w530804 {v: Fin 4 → F} (w573381: w161820 D δ L v) (E: F) :
    GamEquivCondition D w δ q v E ↔ GamEquivCondition D w' δ q v E := by
  have h2: ∀ i, (CondSuccCondition D w (toFunInvFun i v) ↔ CondSuccCondition D w' (toFunInvFun i v)) :=
    fun i => w752718 hA (w573381.toFunInvFun i)
  unfold GamEquivCondition
  rw [w752718 hA w573381, w282092 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w278785 hA w573381),
    w896455 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w278785 hA w573381),
    w282092 hA (by norm_num) (w916841 (w573381 2 2 2).1) (w278785 hA w573381),
    w282092 hA (by norm_num) (w916841 (w573381 3 3 3).1) (w278785 hA w573381)]
  simp only [h2]
omit hA in
lemma w697391 {v: Fin 4 → F} (w573381: w161820 D δ L v) {E: F} (hE: GamEquivCondition D w δ q v E)
    (hm: ∀ x ∈ gamEquiv D δ q v, x ∈ L): R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact w673854 (by norm_num) (w353745 (w916841 (hm _ (by simp [gamEquiv]))) (w916841 (w573381 0 0 0).1))
  · simp only [map_div₀]
    exact w673854 (by norm_num) (w353745 (w916841 (hm _ (by simp [gamEquiv]))) (w916841 (w573381 0 0 0).1))
  · exact w673854 (by norm_num) (w916841 (hm _ (by simp [gamEquiv])))
omit hA in
lemma w068117 {v: Fin 4 → F} (w573381: w161820 D δ L v) {E: F} (hE: R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (isUnitIffEval w v E) (isUnitIffEval w' v E) := by
  unfold isUnitIffEval; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact w673854 (by norm_num) (w791815 7 (w353745 (v808235 (w791815 2 (w918935 _ _ fun i =>
    w916841 (w573381 i i i).1)) (w791815 7 hE)) (w916841 (w573381 0 0 0).1)))
end w675371
section Final
variable {K: Type} [Field K] [Algebra K F] {D: Derivation K F F} {δ q: F → F}
lemma w092623 (w: Valuation F Γ) {v: Fin 4 → F} (hL2: ∀ i, v i ≠ 0): maxCoordinateValuation w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ maxCoordinateValuation w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (hL2 0) (le_zero_iff.mp this)
lemma w532916 (w: Valuation F Γ) {v: Fin 4 → F} (hL2: ∀ i, v i ≠ 0)
    (hm: ∃ i j, D (v i / v j) ≠ 0): maxWronskianRatio D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp: pp D w v i j ≠ 0 := by
    unfold pp
    have hom: subringIdentity D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (hL2 i) (hL2 j))
    refine div_ne_zero ?_ (pow_ne_zero _ (w092623 w hL2))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hL2 i) (hL2 j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
lemma w183691 (w: Valuation F Γ) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u): dEqAdd D w δ u ≠ 0 := by
  unfold dEqAdd
  split_ifs with h
  · set s := Equiv.swap (1: Fin 4) h.choose.succ
    have hL2: ∀ i, toFunInvFun h.choose u i ≠ 0 := fun i => hu.ne _
    have hm: ∃ i j, D (toFunInvFun h.choose u i / toFunInvFun h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
      exact ⟨s i, s j, by simpa [toFunInvFun, s] using hij⟩
    have hL6: toFunInvFun h.choose u 0+toFunInvFun h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p: ∀ i, 0 < w (toFunInvFun h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (hL2 i))
    have hS: smallerPairValuationRatio w (toFunInvFun h.choose u) ≠ 0 := by
      unfold smallerPairValuationRatio
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (w092623 w hL2)
    have hX: ((w (toFunInvFun h.choose u 0+toFunInvFun h.choose u 1) / maxCoordinateValuation w (toFunInvFun h.choose u))^7 *
        maxWronskianRatio D w (toFunInvFun h.choose u)^2 / smallerPairValuationRatio w (toFunInvFun h.choose u)^5)^7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr hL6) (w092623 w hL2))) (pow_ne_zero _ (w532916 w hL2 hm)))
        (pow_ne_zero _ hS))
    unfold maxNonnegative_2
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (w532916 w hu.ne hu.atTopAlgebraMap))
      (le_max_left _ _)).ne'
omit [Field F] in
lemma mem_ofFn' {n: ℕ} (f: Fin n → F) (i: Fin n): f i ∈ List.ofFn f := by
  simp
lemma w428706 (u: Fin 4 → F): w161820 D δ (rangeEqTop D δ u) u := by
  intro i j k
  unfold rangeEqTop
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)
lemma w826639 (u: Fin 4 → F) (i: Fin 3): nonnegativeMaxNonnegative D δ (toFunInvFun i u) ∈ rangeEqTop D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => nonnegativeMaxNonnegative D δ (toFunInvFun i u)) i)
lemma w183552 (L M: List F): univImage 400 L ⊆ univImage 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h: j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f: ℕ → F := fun j => if h: j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1: ∏ i, L.get i^e i = ∏ i: Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2: ∏ j: Fin (L ++ M).length, (L ++ M).get j ^
        (if h: j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j: Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj: j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]
end Final
section w738162
variable {K: Type} [Field K] [Algebra K F] {D: Derivation K F F} {δ q: F → F}
abbrev w805600 (D: Derivation K F F) (δ q: F → F) (u: Fin 4 → F): List F :=
  rangeEqTop D δ u ++ (Finset.univ: Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => gamEquiv D δ q (u ∘ σ)
lemma w873725 {u: Fin 4 → F} {w w' : Valuation F Γ} (hA: w580312 (w805600 D δ q u) w w') (k: Fin 4) :
    (normedFieldEqNorm D w δ q u k = 0 ∧ normedFieldEqNorm D w' δ q u k = 0) ∨
      ∃ g ∈ univImageUniv D δ q u, normedFieldEqNorm D w δ q u k = w g ∧ normedFieldEqNorm D w' δ q u k = w' g := by
  have w573381: w161820 D δ (w805600 D δ q u) u := fun i j k =>
    let h := w428706 (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm: ∀ (σ: Equiv.Perm (Fin 4)), ∀ x ∈ gamEquiv D δ q (u ∘ σ), x ∈ w805600 D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP: ∀ c: Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ GamEquivCondition D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (w530804 hA (w573381.comp c.1) c.2)
  have hR: R (w805600 D δ q u) w w' 161 (normedFieldEqNorm D w δ q u k) (normedFieldEqNorm D w' δ q u k) := by
    unfold normedFieldEqNorm
    by_cases h: ∃ c: Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← v671275 hP h h']
      exact w068117 (w573381.comp _) (w697391 (w573381.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, w915819 (by norm_num) hg, h1, h2⟩
end w738162
end w869680
open w869680 in
theorem w869680: SubmonoidEndCondition_2 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, w183552 _ _, fun hA k => w873725 hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (w421464 (L := rangeEqTop D δ u) hA (w428706 u) (w826639 u)).resolve_left
    fun h => w183691 w hu h.1
  exact ⟨g, w915819 (by norm_num) hg, h1, h2⟩
end Arithmetic.LevelSeven
end
end

/- P.M40088 · DirectionalValuations.OrderReductionHypotheses -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w316286
def v724991 (k: Type) [Field k] (u: Fin 4 → k[X]) (m: k[X]) (d r: ℕ): Prop :=
  ∑ i, u i = 0 ∧ (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → u i+u j ≠ 0) ∧
  (∀ π: k[X], Irreducible π → ∃ i, ¬ π ∣ u i) ∧ 0 < d ∧ (∃ i, (u i).natDegree = d) ∧
  (∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree+7 ≤ d+r)) ∧ m ≠ 0 ∧
  (∀ i (π: k[X]), Irreducible π → π ∣ u i → π^7 ∣ u i*m)
theorem w044493 (k: Type) [Field k] :
    w262820 k ↔ ∀ u m d r, v724991 k u m d r → 14 ≤ m.natDegree+r := by
  constructor
  · rintro h u m d r ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩
    exact h u m d r h1 h2 h3 h4 h5 w911673 h7 w376869 w004267
  · intro h u m d r h1 h2 h3 h4 h5 w911673 h7 w376869 w004267
    exact h u m d r ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩
theorem w595718 {A B: Type} [Field A] [Field B] (φ: A →+* B) (u: Fin 4 → A[X])
    (hu: ∃ i, u i ≠ 0) (h: ∀ π: A[X], Irreducible π → ∃ i, ¬ π ∣ u i) :
    ∀ π: B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ := by
  have hI: Ideal.span (Set.range u) = ⊤ := by
    by_contra hL4
    obtain ⟨g, hg⟩ : ∃ g, Ideal.span (Set.range u) = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator _,
        (Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range u))).symm⟩
    have hgu: ¬ IsUnit g := fun hu' => hL4 (by rw [hg, Ideal.span_singleton_eq_top]; exact hu')
    have hdvd: ∀ i, g ∣ u i := fun i => by
      have hmem: u i ∈ Ideal.span (Set.range u) := Ideal.subset_span ⟨i, rfl⟩
      rw [hg] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨i0, w802658⟩ := hu
    have hg0: g ≠ 0 := by
      rintro rfl
      exact w802658 (zero_dvd_iff.mp (hdvd i0))
    obtain ⟨π, hπ, hL9⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    obtain ⟨i, hi⟩ := h π hπ
    exact hi (hL9.trans (hdvd i))
  have hL7: (1: A[X]) ∈ Ideal.span (Set.range u) := by
    rw [hI]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hL7
  intro π hπ
  by_contra hL2
  push Not at hL2
  have h1: π ∣ (1: B[X]) := by
    have hL0 := congrArg (Polynomial.map φ) hc
    rw [Polynomial.map_one, Polynomial.map_sum] at hL0
    rw [← hL0]
    exact Finset.dvd_sum fun i _ => by
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right (hL2 i) _
  exact hπ.not_isUnit (isUnit_of_dvd_one h1)
theorem w592006 {A B: Type} [Field A] [Field B] (φ: A →+* B) (u: Fin 4 → A[X])
    (h: ∀ π: B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ) :
    ∀ π: A[X], Irreducible π → ∃ i, ¬ π ∣ u i := by
  intro π hπ
  by_contra hL2
  push Not at hL2
  have hL1: 0 < (π.map φ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact hπ.natDegree_pos
  have hL6: ¬ IsUnit (π.map φ) := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hL1
    exact lt_irrefl 0 hL1
  have hL4: π.map φ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hL1
    exact lt_irrefl 0 hL1
  obtain ⟨ρ, hρ, hL8⟩ := WfDvdMonoid.exists_irreducible_factor hL6 hL4
  obtain ⟨i, hi⟩ := h ρ hρ
  exact hi (hL8.trans (Polynomial.map_dvd φ (hL2 i)))
theorem w239651 {A B: Type} [Field A] [Field B] [IsAlgClosed B] (φ: A →+* B)
    (u: Fin 4 → A[X]) (m: A[X]) (hu: ∀ i, u i ≠ 0)
    (h: ∀ i (π: A[X]), Irreducible π → π ∣ u i → π^7 ∣ u i*m) :
    ∀ i (π: B[X]), Irreducible π → π ∣ (u i).map φ → π^7 ∣ (u i).map φ*m.map φ := by
  intro i π hπ w544724
  let: Algebra A B := φ.toAlgebra
  obtain ⟨b, hb⟩ :=
    Polynomial.exists_root_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible B hπ)
  have w108786: Polynomial.aeval b (u i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero w544724 hb
  have hint: IsIntegral A b := (show IsAlgebraic A b from ⟨u i, hu i, w108786⟩).isIntegral
  have hμ := h i (minpoly A b) (minpoly.irreducible hint) (minpoly.dvd A b w108786)
  have h1: π ∣ (minpoly A b).map φ := by
    have hX: Polynomial.X - Polynomial.C b ∣ (minpoly A b).map φ := by
      rw [Polynomial.dvd_iff_isRoot]
      have hL5 := minpoly.aeval A b
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hL5
      exact hL5
    have hL10: Polynomial.X - Polynomial.C b ∣ π := Polynomial.dvd_iff_isRoot.mpr hb
    exact ((Polynomial.irreducible_X_sub_C b).dvd_symm hπ hL10).trans hX
  have hL0 := Polynomial.map_dvd φ hμ
  rw [Polynomial.map_pow, Polynomial.map_mul] at hL0
  exact (pow_dvd_pow_of_dvd h1 7).trans hL0
theorem w917279 {A B: Type} [Field A] [Field B] [IsAlgClosed A] (φ: A →+* B)
    (u: Fin 4 → A[X]) (m: A[X])
    (h: ∀ i (π: B[X]), Irreducible π → π ∣ (u i).map φ → π^7 ∣ (u i).map φ*m.map φ) :
    ∀ i (π: A[X]), Irreducible π → π ∣ u i → π^7 ∣ u i*m := by
  intro i π hπ w544724
  have hL1: (π.map φ).degree = 1 := by
    rw [Polynomial.degree_map]
    exact IsAlgClosed.degree_eq_one_of_irreducible A hπ
  have hL0 := h i _ (Polynomial.irreducible_of_degree_eq_one hL1) (Polynomial.map_dvd φ w544724)
  rw [← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.map_dvd_map'] at hL0
  exact hL0
theorem w094108 {A B: Type} [Field A] [Field B] (φ: A →+* B) {u: Fin 4 → A[X]} {m: A[X]}
    {d r: ℕ}
    (hL3: (∀ i, u i ≠ 0) → (∀ i (π: A[X]), Irreducible π → π ∣ u i → π^7 ∣ u i*m) →
      ∀ i (π: B[X]), Irreducible π → π ∣ (u i).map φ → π^7 ∣ (u i).map φ*m.map φ)
    (h: v724991 A u m d r): v724991 B (fun i => (u i).map φ) (m.map φ) d r := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i => (Polynomial.map_ne_zero_iff hinj).mpr (h2 i), fun i j hij => ?_,
    w595718 φ u ⟨0, h2 0⟩ h4, h5, ?_, ?_, (Polynomial.map_ne_zero_iff hinj).mpr w376869, hL3 h2 w004267⟩
  · rw [← Polynomial.map_sum, h1, Polynomial.map_zero]
  · rw [← Polynomial.map_add]
    exact (Polynomial.map_ne_zero_iff hinj).mpr (h3 i j hij)
  · obtain ⟨i, hi⟩ := w911673
    exact ⟨i, by rw [Polynomial.natDegree_map]; exact hi⟩
  · intro i
    rw [Polynomial.natDegree_map]
    exact h7 i
theorem w813454 {A B: Type} [Field A] [Field B] (φ: A →+* B) {u: Fin 4 → A[X]}
    {m: A[X]} {d r: ℕ}
    (hL3: (∀ i (π: B[X]), Irreducible π → π ∣ (u i).map φ → π^7 ∣ (u i).map φ*m.map φ) →
      ∀ i (π: A[X]), Irreducible π → π ∣ u i → π^7 ∣ u i*m)
    (h: v724991 B (fun i => (u i).map φ) (m.map φ) d r): v724991 A u m d r := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i h0 => h2 i ?_, fun i j hij h0 => h3 i j hij ?_, w592006 φ u h4, h5, ?_,
    ?_, fun h0 => w376869 ?_, hL3 w004267⟩
  · apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_sum, Polynomial.map_zero]
    exact h1
  · simp only [h0, Polynomial.map_zero]
  · simp only
    rw [← Polynomial.map_add, h0, Polynomial.map_zero]
  · obtain ⟨i, hi⟩ := w911673
    exact ⟨i, by rw [← Polynomial.natDegree_map φ]; exact hi⟩
  · intro i
    rw [← Polynomial.natDegree_map φ]
    exact h7 i
  · rw [h0, Polynomial.map_zero]
theorem v710062 (F: Type) [Field F] [CharZero F] (hF: Cardinal.mk F ≤ Cardinal.aleph0) :
    Nonempty (F →+* PadicAlgCl 2) := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ F
  obtain ⟨ι', y, hy⟩ := exists_isTranscendenceBasis' ℚ (PadicAlgCl 2)
  have hι: Cardinal.mk ι ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hx.1.injective).trans hF
  have hK: Cardinal.continuum ≤ Cardinal.mk (PadicAlgCl 2) :=
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  have hι' : Cardinal.aleph0 < Cardinal.mk ι' := by
    by_contra hle
    push Not at hle
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis y hy
    simp only [Cardinal.lift_id] at h1
    have h2: Cardinal.mk (PadicAlgCl 2) ≤ Cardinal.aleph0 :=
      h1.trans (max_le (max_le Cardinal.mk_le_aleph0 hle) le_rfl)
    exact absurd (hK.trans h2) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def ι ι').mp (hι.trans hι'.le)
  have hy' : AlgebraicIndependent ℚ (y ∘ e) := hy.1.comp e e.injective
  let ψ: Algebra.adjoin ℚ (Set.range x) →+* PadicAlgCl 2 :=
    (MvPolynomial.aeval (y ∘ e)).toRingHom.comp
      (hx.1.aevalEquiv.symm: Algebra.adjoin ℚ (Set.range x) →+* MvPolynomial ι ℚ)
  have hψ: Function.Injective ψ :=
    (algebraicIndependent_iff_injective_aeval.mp hy').comp hx.1.aevalEquiv.symm.injective
  let: Algebra (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) := ψ.toAlgebra
  have: Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have: Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Subtype.val_injective
  have: Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) F := hx.isAlgebraic
  exact ⟨(IsAlgClosed.lift: F →ₐ[Algebra.adjoin ℚ (Set.range x)] PadicAlgCl 2).toRingHom⟩
end w316286
theorem w316286: w101302 := by
  intro hK k _ _
  rw [w316286.w044493] at hK ⊢
  intro u m d r h
  let Ω := AlgebraicClosure k
  have: CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hL12: w316286.v724991 Ω (fun i => (u i).map (algebraMap k Ω))
      (m.map (algebraMap k Ω)) d r :=
    w316286.w094108 (algebraMap k Ω) (fun h2 w004267 => w316286.w239651 _ u m h2 w004267) h
  let S: Set Ω := Set.range fun p: Option (Fin 4) × ℕ =>
    algebraMap k Ω ((p.1.elim m u).coeff p.2)
  let E := IntermediateField.adjoin ℚ S
  let F := algebraicClosure E Ω
  have: IsAlgClosed F := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have: CharZero F := ⟨fun a b hab => by
    have h' := congrArg (algebraMap F Ω) hab
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  have hS: ∀ x ∈ S, x ∈ Set.range (algebraMap F Ω) := by
    intro x hx
    have hxE: x ∈ E := IntermediateField.subset_adjoin ℚ S hx
    have hxF: x ∈ F := F.algebraMap_mem ⟨x, hxE⟩
    exact ⟨⟨x, hxF⟩, rfl⟩
  have hlift: ∀ p: k[X], (∀ n, algebraMap k Ω (p.coeff n) ∈ S) →
      ∃ q: F[X], q.map (algebraMap F Ω) = p.map (algebraMap k Ω) := by
    intro p hp
    refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ?_)
    rw [Polynomial.coeff_map]
    exact hS _ (hp n)
  have hw: ∀ i, ∃ q: F[X], q.map (algebraMap F Ω) = (u i).map (algebraMap k Ω) :=
    fun i => hlift _ fun n => ⟨(some i, n), rfl⟩
  choose w hw using hw
  obtain ⟨m0, hm0⟩ := hlift m fun n => ⟨(none, n), rfl⟩
  have hF: w316286.v724991 F w m0 d r := by
    refine w316286.w813454 (algebraMap F Ω)
      (w316286.w917279 (algebraMap F Ω) w m0) ?_
    have hL13: (fun i => (w i).map (algebraMap F Ω)) = fun i => (u i).map (algebraMap k Ω) :=
      funext hw
    rw [hL13, hm0]
    exact hL12
  have hcard: Cardinal.mk F ≤ Cardinal.aleph0 := by
    have hSc: Cardinal.mk S ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _).to_subtype
    have hE: Cardinal.mk E ≤ Cardinal.aleph0 :=
      (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
        (max_le (max_le Cardinal.mk_le_aleph0 hSc) le_rfl)
    have: Algebra.IsAlgebraic E F := algebraicClosure.isAlgebraic E Ω
    have: Module.IsTorsionFree E F :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E F).injective
    exact (Algebra.IsAlgebraic.cardinalMk_le_max E F).trans (max_le hE le_rfl)
  obtain ⟨ψ⟩ := w316286.v710062 F hcard
  have hL11 := w316286.w094108 ψ (fun h2 w004267 => w316286.w239651 ψ w m0 h2 w004267) hF
  have hfin := hK _ _ _ _ hL11
  have e1: m.natDegree = m0.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap k Ω) (p := m), ← hm0, Polynomial.natDegree_map]
  rw [Polynomial.natDegree_map] at hfin
  rw [e1]
  exact hfin
end Arithmetic.LevelSeven
end
end

/- P.M08197 · DirectionalValuations.RatFuncPadicAlgCl -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w240650
def mk (r: ℝ) (k: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)): Multiplicative (ℝ ×ₗ ℤ)): WithZero _)
lemma w270189 (r: ℝ) (k: ℤ): mk r k ≠ 0 := WithZero.coe_ne_zero
lemma w857264 (r: ℝ) (k: ℤ): logLeNatAbs (mk r k) = r := by
  simp [logLeNatAbs, mk]
lemma w318744 (r: ℝ) (k: ℤ): primrecSucc (mk r k) = -k := by
  simp [primrecSucc, mk]
lemma w968866 {γ: Γ} (h: γ ≠ 0): γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1
lemma v935861 (r r' : ℝ) (k k' : ℤ): mk r k*mk r' k' = mk (r+r') (k+k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl
lemma v044283: mk 0 0 = 1 := rfl
lemma normRightCongrRight: primrecSucc (1: Γ) = 0 := by rw [← v044283, w318744]; rfl
lemma valueEqZero_15: logLeNatAbs (1: Γ) = 0 := by rw [← v044283, w857264]
lemma v568652 (r r' : ℝ) (k k' : ℤ): mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex
lemma w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  rw [w968866 ha, w968866 hb, v935861, w318744, w318744, w318744]; ring
lemma w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  rw [w968866 ha, w968866 hb, v935861, w857264, w857264, w857264]
lemma w650837 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
lemma w814998 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
lemma w234412 {a: Γ} (ha: a ≠ 0): primrecSucc a⁻¹ = -primrecSucc a := by
  have h := w295601 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [normRightCongrRight] at h
  omega
lemma v884831 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a = 0): a ≤ 1 ↔ 0 ≤ primrecSucc a := by
  have e := w968866 ha
  rw [hl] at e
  rw [e, ← v044283, v568652, w318744]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩
lemma v120212 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a = 0): a < 1 ↔ 0 < primrecSucc a := by
  have e := w968866 ha
  rw [hl] at e
  rw [← not_le, e, ← v044283, v568652, w318744]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega
lemma w457133 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a < 0): a < 1 := by
  have e := w968866 ha
  rw [← not_le, e, ← v044283, v568652]
  rintro (h | ⟨h, -⟩) <;> linarith
lemma w805300 {a: Γ} (ha: a ≠ 0) (h: a < 1) (ho: primrecSucc a = 0): logLeNatAbs a < 0 := by
  have e := w968866 ha
  rw [ho] at e
  rw [e, ← v044283, ← not_le, v568652] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')
lemma w129093 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a = 0) (ho: primrecSucc a = 0): a = 1 := by
  rw [w968866 ha, hl, ho]; rfl
end w240650
namespace w240650
variable {K: Type} [Field K]
lemma w153852 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) {c: K} (hc: c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  w129093 (v.ne_zero_iff.2 ((map_ne_zero _).2 hc)) (w573381.1 _) (w573381.2 c)
lemma w956983 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) {c: K} (hc: c ≠ 0) (n: ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c*X^n)) = v RatFunc.X^n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, w153852 w573381 hc, one_mul]
lemma w551342 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) (hX: v RatFunc.X ≤ 1) (p: K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc: c = 0
    · simp [hc]
    · rw [w956983 w573381 hc]; exact pow_le_one' hX n
lemma w250023 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) (hX: v RatFunc.X ≤ 1) {b: K}
    (hb: v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p: K[X]) (hp: p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e: p = C (p.eval b)+(X - C b)*s := by rw [← hs]; ring
  have h1: v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact w153852 w573381 hp
  have h2: v (algebraMap K[X] (RatFunc K) ((X - C b)*s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (w551342 w573381 hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]
lemma v263823 [IsAlgClosed K] {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v)
    {p: K[X]} (hp: p ≠ 0) (h: v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra hL0
  push Not at hL0
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    w153852 w573381 (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact hL0 b ((mem_roots hp).1 hb)
lemma w955552 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) (hX: 1 ≤ v RatFunc.X) (p: K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X^p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc: p.coeff i = 0
  · simp [hc]
  · rw [w956983 w573381 hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
lemma w189563 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) (hX: 1 < v RatFunc.X) {p: K[X]}
    (hp: p ≠ 0): v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X^p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := w956983 w573381 (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (w955552 w573381 hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _
lemma w479613 {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v) (hX: 1 < v RatFunc.X) {p: K[X]}
    (hp: p ≠ 0): primrecSucc (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree*primrecSucc (v RatFunc.X) := by
  rw [w189563 w573381 hX hp, w650837 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]
variable (D: Derivation K (RatFunc K) (RatFunc K))
lemma w598958 (hD: D RatFunc.X = 1) (p: K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1: ∀ m (a: K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X^m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring
lemma w267246 {a b: RatFunc K} (hb: b ≠ 0): D (a / b)*b^2 = b*D a - a*D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring
lemma w635994 (p q: K[X]) (h: derivative p*q - p*derivative q ≠ 0) :
    (derivative p*q - p*derivative q).natDegree+1 ≤ p.natDegree+q.natDegree := by
  have hA: derivative p*q = 0 ∨
      (derivative p*q).natDegree+1 ≤ p.natDegree+q.natDegree := by
    by_cases hp: p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB: p*derivative q = 0 ∨
      (p*derivative q).natDegree+1 ≤ p.natDegree+q.natDegree := by
    by_cases hq: q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p*q) (p*derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega
end w240650
namespace w240650
variable {K: Type} [Field K] (D: Derivation K (RatFunc K) (RatFunc K))
lemma w679183 (hD: D RatFunc.X = 1) {v: Valuation (RatFunc K) Γ} (w573381: PlaceImpl K v)
    (hX: 1 < v RatFunc.X) (g: RatFunc K) (hg: D g ≠ 0) :
    (0 ≤ primrecSucc (v g) → 2 * -primrecSucc (v RatFunc.X) ≤ primrecSucc (v (D g))) ∧
      -primrecSucc (v RatFunc.X) ≤ primrecSucc (v (D g)) - primrecSucc (v g) := by
  have hL5: v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho: primrecSucc (v RatFunc.X) < 0 := by
    have := mt (v884831 hL5 (w573381.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q: K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have hL3: algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have hL6 := w267246 D (a := algebraMap K[X] (RatFunc K) p) hL3
  rw [w598958 D hD, w598958 D hD, ← map_mul, ← map_mul, ← map_sub] at hL6
  set r := q*derivative p - p*derivative q with hr
  have hr0: r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hL6
    exact hg ((mul_eq_zero.1 hL6).resolve_right (pow_ne_zero _ hL3))
  have hp: p ≠ 0 := by rintro rfl; simp at hg
  have hL32: v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have hL12: v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 hL3
  have e1 := congrArg (fun z => primrecSucc (v z)) hL6
  simp only [map_mul, map_pow] at e1
  rw [w295601 hL32 (pow_ne_zero _ hL12), w650837 hL12, w479613 w573381 hX hq, w479613 w573381 hX hr0] at e1
  have hL25: v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) hL3)
  have e2: primrecSucc (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      primrecSucc (v (algebraMap K[X] (RatFunc K) q)) = primrecSucc (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← w295601 hL25 hL12, ← map_mul, div_mul_cancel₀ _ hL3]
  rw [w479613 w573381 hX hq, w479613 w573381 hX hp] at e2
  have hw: r = derivative p*q - p*derivative q := by rw [hr]; ring
  have hdr := w635994 p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := primrecSucc (v RatFunc.X)
  constructor
  · intro hg0
    have hpq: p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have: (0: ℤ) < (p.natDegree - q.natDegree: ℤ) := by omega
      nlinarith
    have key: r.natDegree+2 ≤ 2*q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq: q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc: c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c*q
        have hw1: r = derivative p1*q - p1*derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1: p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have hL2: p.degree = (C c*q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc: p.leadingCoeff = (C c*q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left hL2 hp hlc)
        have h2 := w635994 p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3: (0: ℤ) ≤ 2*q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3: (0: ℤ) ≤ p.natDegree+q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
lemma atTopAlgebraMap [IsAlgClosed K] [CharZero K] (hD: D RatFunc.X = 1) (u: Fin 4 → K[X])
    (hL0: ∀ i, u i ≠ 0) (hcop: ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0: Fin 4}
    (hd: 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (hL0 i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have hL28: (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have hL40: algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (hL0 j)
  have e := w267246 D (a := algebraMap K[X] (RatFunc K) (u i0)) hL40
  rw [h0, zero_mul, w598958 D hD, w598958 D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (hL0 i0)).2 hb
  obtain ⟨s, hs, w361782⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (hL0 i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have hL24: (X - C b)^k' * (u j*(C ((k' + 1: ℕ): K)*s+(X - C b)*derivative s) -
      (X - C b)*s*derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 hL24 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have hL38: s.eval b ≠ 0 := fun h' => w361782 (dvd_iff_isRoot.2 h')
    have hL34: ((k' + 1: ℕ): K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero hL28 (mul_ne_zero hL34 hL38) this
end w240650
namespace w240650
lemma w749994 {F: Type} [Field F] (N: ℕ) (L: List F): (univImage N L).Finite := by
  refine ((Set.Finite.pi (t := fun _: Fin L.length => Set.Icc (-(N: ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i^e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩
lemma v076777 {K F: Type} [Field K] [Field F] [Algebra K F] {p: ℕ} {D: Derivation K F F}
    {base: Set F} {T: (F → F) → Set F} (C: FourTermSeventhPowers.Complex p K F D base T) (L: C.V → ℝ)
    (s: (Σ x, (C.S x).Dir) → ℤ)
    (h1: ∀ x, ∃ f: (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2: ∀ e e', C.Edge e e' → ∃ len: ℝ, 0 < len ∧ L e'.1 = L e.1 - len*s e)
    (h3: ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0: (C.S C.root).Dir) (h4: 0 < s ⟨C.root, d0⟩): False := by
  have := C.finite
  have: Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key: ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn: ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he: ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', w681963⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ w681963
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs: (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have: L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, hL11, hsum⟩ := h1 x
    have hL23: ∀ d, 0 ≤ f d := fun d => (hnn d).trans (hL11 d)
    have := single_le_finsum d hfin hL23
    have := hnn d
    have := hL11 d
    omega
  have step: ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have hL30: ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (hL30 _ (C.conn x0)) d0) h4.ne'
end w240650
namespace w240650
variable {K: Type} [Field K] [IsAlgClosed K] [CharZero K]
lemma w655293 (D: Derivation K (RatFunc K) (RatFunc K)) (hD: D RatFunc.X = 1)
    (hL10: SubmonoidEndPlaceCondition) (u: Fin 4 → K[X]) (m: K[X]) (d r: ℕ)
    (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (hL0: ∀ i, u i ≠ 0) (hcop: ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (hL2: ∃ i, (u i).natDegree = d)
    (hL7: ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree+7 ≤ d+r))
    (hm: m ≠ 0) (hL13: ∀ i π, Irreducible π → π ∣ u i → π^7 ∣ u i*m)
    (hlt: m.natDegree+r < 14)
    (w: Valuation (RatFunc K) Γ) (δ: RatFunc K → RatFunc K) (v: Valuation (RatFunc K) Γ)
    (n: ℤ) (hn: 0 ≤ n) (w573381: PlaceImpl K v)
    (hL9: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - 1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ: ∀ g, v (δ g) ≤ v g)
    (hT: ∀ g ∈ Arithmetic.LevelSeven.algebraMapIff D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14*primrecSucc (w (algebraMap K[X] (RatFunc K) m)) ∧
      (primrecSucc (v RatFunc.X) < 0 →
        0 < primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14*primrecSucc (w (algebraMap K[X] (RatFunc K) m))) := by
  set U: Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have hL20: ∀ g ∈ Arithmetic.LevelSeven.algebraMapIff D δ U, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have hL5: v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU: ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (hL0 i))
  have hL26: v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX: primrecSucc (v RatFunc.X) < 0
  ·
    have hX1: 1 < v RatFunc.X := by
      rw [← not_le, v884831 hL5 (w573381.1 _)]; omega
    set k := -primrecSucc (v RatFunc.X) with hk
    have hL8: 0 < k := by omega
    obtain ⟨i0, hL15⟩ := hL2
    have hnA: maxCoordinateValuation v U = v RatFunc.X^d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [w189563 w573381 hX1 (hL0 i)]
        apply pow_le_pow_right₀ hX1.le
        rcases hL7 i with h | h <;> omega
      · rw [← hL15, ← w189563 w573381 hX1 (hL0 i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t: ℤ := max (7 - (r: ℤ)) 0 with ht
    have hL14: ∀ i, valuationIdentity v U i = 0 ∨ k*t ≤ valuationIdentity v U i := by
      intro i
      have e: valuationIdentity v U i = k*(d - (u i).natDegree) := by
        simp only [valuationIdentity]
        rw [hnA, w650837 hL5, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          w479613 w573381 hX1 (hL0 i), hk]
        ring
      rw [e]
      rcases hL7 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ hL8.le
        omega
    have hE := hL10 K (RatFunc K) D U hL1 w δ v (2*k) k (k*t) w573381 hL8.le
      (mul_nonneg hL8.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := w679183 D hD w573381 hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ hL14 hL20
    have h7: 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo: primrecSucc (v M) = -(k*m.natDegree) := by
      rw [hM, w479613 w573381 hX1 hm, hk]; ring
    rw [hmo]
    have h13: 7 - t+m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 hL8.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1: v RatFunc.X ≤ 1 := (v884831 hL5 (w573381.1 _)).2 hX
    have hpos: ∀ p: K[X], p ≠ 0 → 0 ≤ primrecSucc (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (v884831 (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (w573381.1 _)).1
        (w551342 w573381 hX1 p)
    have hunit: ∃ j, v (U j) = 1 := by
      by_cases h: ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := v263823 w573381 (hL0 i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, w250023 w573381 hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (w551342 w573381 hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA: maxCoordinateValuation v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => w551342 w573381 hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := primrecSucc (v M) with hμ
    have hμ0: 0 ≤ μ := hpos m hm
    have hL14: ∀ i, valuationIdentity v U i = 0 ∨ max (7 - μ) 0 ≤ valuationIdentity v U i := by
      intro i
      have e: valuationIdentity v U i = primrecSucc (v (U i)) := by simp only [valuationIdentity, hnA, normRightCongrRight, sub_zero]
      rw [e]
      have h0 := hpos (u i) (hL0 i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have hL27: v (U i) < 1 := (v120212 (hvU i) (w573381.1 _)).2 h
        obtain ⟨b, w055743, hb⟩ := v263823 w573381 (hL0 i) hL27
        obtain ⟨s, hs⟩ := hL13 i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 w055743)
        have hs0: s ≠ 0 := by rintro rfl; simp [hL0 i, hm] at hs
        have hL22: RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1: v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [hL22]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (v120212 hb1 (w573381.1 _)).1 hb
        have e2 := congrArg (fun z => primrecSucc (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← hL22] at e2
        rw [w295601 (hvU i) hL26, w295601 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), w650837 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have w694113: primrecSucc (v (U i))+μ = 7*primrecSucc (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          primrecSucc (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < primrecSucc (v (U i)) := h
        omega
    have hE := hL10 K (RatFunc K) D U hL1 w δ v n 1 (max (7 - μ) 0) w573381 zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using hL9 g hg) hδ hL14 hL20
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩
end w240650
theorem w240650: AbcStatementRelativeInequalityAt := by
  intro hL41 w641307 hG
  obtain ⟨⟨⟨hL21, -, -, -⟩, -, w635249, -, -, -⟩, -, -, -, -, w510219, hL39, hL10, -, hL33⟩ :=
    hG
  intro u m d r hsum hL0 hoff hcop hd hL2 hL7 hm hL13
  by_contra hlt
  push Not at hlt
  have: Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := hL41 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U: Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (hL0 i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, hL15⟩ := hL2
      exact w240650.atTopAlgebraMap D hDX u hL0 hcop (i0 := i0) (hL15 ▸ hd)
  set B: Set (RatFunc (PadicAlgCl 2)) := Arithmetic.LevelSeven.algebraMapIdentity U ∪ {M} with hB
  set T: (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => Arithmetic.LevelSeven.algebraMapIff D δ U ∪ {M} with hT
  have hBf: B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun w842588: Fin 4 × Fin 4 => U w842588.1+U w842588.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have hL31: ∀ δ, (T δ).Finite := fun δ =>
    (w240650.w749994 _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf hL31
  have h2: ∀ x, (C.S x).finsuppStrictBound 2 < 1 := fun x => by simpa using (C.S x).small
  have hL37: ∀ x w396367, (C.S x).w w396367 2 < 1 := by
    intro x w396367
    have h0: (C.S x).finsuppStrictBound 2 ≠ 0 := ((C.S x).finsuppStrictBound).ne_zero_iff.2 two_ne_zero
    have hL35: (C.S x).w w396367 2 ≠ 0 := ((C.S x).w w396367).ne_zero_iff.2 two_ne_zero
    exact w240650.w457133 hL35
      (by rw [(C.S x).size w396367 2]; exact w240650.w805300 h0 (h2 x) ((C.S x).hPrimrecSuccEqZero 2))
  have hL29: ∀ x, ∃ q0: RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q: (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, FieldCharZeroCharZeroQuotData (C.S x) t) ∧ BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧
        ∀ w396367, BoundMaxOfFnData ((C.S x).w w396367) ((C.S x).δ w396367) (q w396367) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := w641307 (PadicAlgCl 2) D (C.S x) hDX (hdisc.mvPolynomialDistinct x)
    obtain ⟨q0, hL4⟩ := hL21 (PadicAlgCl 2) _ D U hL1 _ _ t (h2 x) (C.S x).subgroupEquivIdentity ht.1
    have hq: ∀ w396367, ∃ q, BoundMaxOfFnData ((C.S x).w w396367) ((C.S x).δ w396367) q := fun w396367 => by
      obtain ⟨t', ht'⟩ := hdir w396367
      exact hL21 (PadicAlgCl 2) _ D U hL1 _ _ t' (hL37 x w396367) ((C.S x).ap w396367) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, hL4, hq⟩
  choose q0 q hL16 hL4 hq using hL29
  have hcont := fun x =>
    w635249 (PadicAlgCl 2) _ D U hL1 (C.S x) (q0 x) (q x) (hL16 x) (hL4 x) (hq x)
  let s: (Σ x, (C.S x).Dir) → ℤ := fun e =>
    primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U)+14*primrecSucc ((C.S e.1).w e.2 M)
  let L: C.V → ℝ := fun x =>
    logLeNatAbs (Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 U)+14*logLeNatAbs ((C.S x).finsuppStrictBound M)
  have hL: ∀ x w396367, L x = logLeNatAbs (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w w396367) ((C.S x).δ w396367) U) +
      14*logLeNatAbs ((C.S x).w w396367 M) := by
    intro x w396367; simp only [L]; rw [hcont x w396367, (C.S x).size w396367 M]
  have hL19: ∀ x w396367 (n: ℤ), 0 ≤ n → (C.S x).AddSubgroupRealCondition (T ((C.S x).δ w396367)) n w396367 →
      0 ≤ s ⟨x, w396367⟩ ∧ (n = 2 → 0 < s ⟨x, w396367⟩) := by
    rintro x w396367 n hn ⟨v, hlg, hc, hL9, hδ, w933533⟩
    have hb := w240650.w655293 D hDX hL10 u m d r hL1 hL0 hcop hL2 hL7 hm hL13 hlt
      ((C.S x).w w396367) ((C.S x).δ w396367) v n hn ⟨hlg, hc⟩ hL9 hδ w933533
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (hL9 RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, w240650.normRightCongrRight, hn2] at this
    omega
  have h1: ∀ x, ∃ f: (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ w396367, s ⟨x, w396367⟩ ≤ f w396367) ∧
      ∑ᶠ w396367, f w396367 ≤ 0 := by
    intro x
    obtain ⟨f, hf, hL11, hsum'⟩ :=
      w510219 (PadicAlgCl 2) _ D U hL1 (C.S x) (q0 x) (q x) (hL16 x) (hL4 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp: (Function.support fun w396367 => 14*primrecSucc ((C.S x).w w396367 M)).Finite :=
      hfin.subset (fun w396367 w223204 => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at w223204; exact w223204.2)
    refine ⟨fun w396367 => f w396367+14*primrecSucc ((C.S x).w w396367 M), ?_, fun w396367 => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro w396367 w223204
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at w223204
    · have := hL11 w396367
      simp only [v739766] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun w396367 => primrecSucc ((C.S x).w w396367 M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len: ℝ, 0 < len ∧ L e'.1 = L e.1 - len*s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, w060250, w924505, w447933⟩ := (hL33 (PadicAlgCl 2) _ D U hL1 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl w060250)
    obtain ⟨-, l2Impl, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, w447933, w924505, l1, l2Impl]
    push_cast
    ring
  have h3: ∀ x w396367, (¬ ∃ e', C.Edge ⟨x, w396367⟩ e') → 0 ≤ s ⟨x, w396367⟩ := by
    intro x w396367 hne'
    rcases C.kinds x w396367 with he | hfr | ⟨n, hn, w841737⟩
    · exact absurd he hne'
    · have h0 := (hL39 (PadicAlgCl 2) _ D U hL1 (C.S x) (q0 x) (q x) (hL16 x) (hL4 x) (hq x)
        w396367 B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, hL17⟩ := hfr
      have hL18 := hR M (Or.inr rfl)
      have a1 := (hL17 M hL18.1).2.2
      have a2 := (hL17 _ hL18.2).2.2
      have hL36: (C.S x).w w396367 M ≠ 0 :=
        ((C.S x).w w396367).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, w240650.w234412 hL36] at a2
      simp only [v739766] at h0
      simp only [s]
      omega
    · exact (hL19 x w396367 n hn w841737).1
  exact w240650.v076777 C L s h1 h2' h3 (hdisc.up C.root)
    ((hL19 _ _ 2 (by norm_num) hdisc.top).2 rfl)
end Arithmetic.LevelSeven
end
end

/- P.M54383 · DirectionalValuations.DirMapEqOfSubLt -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w395085
def mk (a: ℝ) (b: ℤ): Γ := ((Multiplicative.ofAdd (toLex (a, b)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w968866 {x: Γ} (hx: x ≠ 0): x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, logLeNatAbs, primrecSucc]
theorem w270189 (a: ℝ) (b: ℤ): mk a b ≠ 0 := WithZero.coe_ne_zero
theorem v935861 (a a' : ℝ) (b b' : ℤ): mk a b*mk a' b' = mk (a+a') (b+b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem w104479 (a: ℝ) (b: ℤ): (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl
theorem w318744 (a: ℝ) (b: ℤ): primrecSucc (mk a b) = -b := by simp [mk, primrecSucc]
theorem w857264 (a: ℝ) (b: ℤ): logLeNatAbs (mk a b) = a := by simp [mk, logLeNatAbs]
theorem w557184 (a a' : ℝ) (b b' : ℤ): mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff
theorem v769813: (1: Γ) = mk 0 0 := by simp [mk]; rfl
theorem normRightCongrRight: primrecSucc 1 = 0 := by rw [v769813, w318744]; rfl
theorem valueEqZero_15: logLeNatAbs 1 = 0 := by rw [v769813, w857264]
theorem w295601 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  rw [w968866 hx, w968866 hy, v935861, w318744, w318744, w318744]; ring
theorem w234412 {x: Γ} (hx: x ≠ 0): primrecSucc x⁻¹ = -primrecSucc x := by
  rw [w968866 hx, w104479, w318744, w318744]
theorem w752792 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  rw [div_eq_mul_inv, w295601 hx (inv_ne_zero hy), w234412 hy]; ring
theorem w650837 {x: Γ} (hx: x ≠ 0) (n: ℕ): primrecSucc (x^n) = n*primrecSucc x := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring
theorem w898257 {ι: Type} (s: Finset ι) (f: ι → Γ) (hf: ∀ i, f i ≠ 0) :
    primrecSucc (∏ i ∈ s, f i) = ∑ i ∈ s, primrecSucc (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [normRightCongrRight]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, w295601 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]
theorem v171196 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  conv_lhs => rw [w968866 hx, w968866 hy]
  rw [w557184]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩
theorem v599491 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x) := by
  rw [← not_le, v171196 hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨hL39, h2'⟩) <;> linarith
end w395085
namespace w395085
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
theorem w917516 {g: F} (hg: g ≠ 0): S.finsuppStrictBound g = mk (logLeNatAbs (S.finsuppStrictBound g)) 0 := by
  conv_lhs => rw [w968866 ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.hPrimrecSuccEqZero]; rfl
theorem w059146 {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    S.finsuppStrictBound x < S.finsuppStrictBound y ↔ logLeNatAbs (S.finsuppStrictBound x) < logLeNatAbs (S.finsuppStrictBound y) := by
  rw [v599491 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  simp
theorem w345472 {x: F} (hx: x ≠ 0): S.finsuppStrictBound x = 1 ↔ logLeNatAbs (S.finsuppStrictBound x) = 0 := by
  constructor
  · intro h; rw [h, valueEqZero_15]
  · intro h; rw [w917516 S hx, h, v769813]
theorem w992195 {x y: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) (d: S.Dir): S.w d x < S.w d y := by
  have hy: y ≠ 0 := by rintro rfl; simp at h
  by_cases hx: x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [w059146 S hx hy] at h
  rw [v599491 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h
theorem w777057 {x y: F} (h: S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) (d: S.Dir) :
    primrecSucc (S.w d x) = primrecSucc (S.w d y) := by
  have := w992195 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]
theorem w949177 {g: F} (hg: S.finsuppStrictBound g = 1) (d: S.Dir): S.w d g ≤ 1 ↔ 0 ≤ primrecSucc (S.w d g) := by
  have w586492: g ≠ 0 := by rintro rfl; simp at hg
  rw [v171196 ((Valuation.ne_zero_iff _).mpr w586492) one_ne_zero, normRightCongrRight, valueEqZero_15, S.size, hg, valueEqZero_15]
  simp
theorem w261519 {g: F} (hg: S.finsuppStrictBound g = 1) (d: S.Dir): S.w d g < 1 ↔ 0 < primrecSucc (S.w d g) := by
  have w586492: g ≠ 0 := by rintro rfl; simp at hg
  rw [v599491 ((Valuation.ne_zero_iff _).mpr w586492) one_ne_zero, normRightCongrRight, valueEqZero_15, S.size, hg, valueEqZero_15]
  simp
theorem w139519 {c: K} (hc: S.finsuppStrictBound (algebraMap K F c) ≤ 1) (d: S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0: c = 0
  · simp [c0]
  have h0: algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : logLeNatAbs (S.finsuppStrictBound (algebraMap K F c)) ≤ 0 := by
    rw [v171196 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, valueEqZero_15] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [v171196 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, valueEqZero_15, normRightCongrRight, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩
theorem w587740 {c: K} (hc: S.finsuppStrictBound (algebraMap K F c) = 1) (d: S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0: algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [w968866 ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, valueEqZero_15, v769813]; rfl
theorem w809429 {g: F} (hg: S.finsuppStrictBound g = 1) {d: S.Dir} (hd: primrecSucc (S.w d g) < 0) {c: K}
    (hc: S.finsuppStrictBound (algebraMap K F c) ≤ 1): S.w d (algebraMap K F c) < S.w d g := by
  have h1: 1 < S.w d g := by
    rw [← not_le, w949177 S hg]; omega
  exact lt_of_le_of_lt (w139519 S hc d) h1
end w395085
namespace w395085
theorem v705769 (r: ℕ) (k: Fin r → ℕ) (l: ℕ) (hk: ∀ i, 0 < k i) (hl: 0 < l) (X: Prop)
    (o hL1: ℤ) (hL0: Fin r → ℤ) (hL37: o < 0 → ∀ i, hL0 i = o) (hnon: 0 ≤ o → ∀ i, 0 ≤ hL0 i)
    (huniq: ∀ i j, 0 < hL0 i → 0 < hL0 j → i = j) (c1: o - 1 ≤ hL1) (c2: 0 ≤ o → 0 ≤ hL1)
    (hL23: X → o ≤ hL1) (hL26: ∀ i, hL0 i - 1 ≤ hL1) (hL34: X → ∀ i, hL0 i ≤ hL1)
    (hL15: ¬X → (o < 0 → (l: ℤ) ∣ o) ∧ ∀ i, 0 < hL0 i → (k i: ℤ) ∣ hL0 i) :
    ((r: ℚ) - 1)*((max 0 (-o): ℤ): ℚ) - ((max 0 (-o): ℤ): ℚ) / l -
      ∑ i, ((max 0 (hL0 i): ℤ): ℚ) / k i ≤ ((hL1 - ∑ i, hL0 i: ℤ): ℚ) := by
  have hlq: (0: ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have hL18 := hL37 ho
    have hL8: ∀ i, ((max 0 (hL0 i): ℤ): ℚ) / k i = 0 := fun i => by
      rw [hL18 i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => hL8 i)]
    simp only [hL18, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX: X
    · have := hL23 hX
      have: (0: ℚ) ≤ (-(o: ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega: (0:ℤ) ≤ -o)) hlq.le
      have: (o: ℚ) ≤ hL1 := by exact_mod_cast hL23 hX
      nlinarith
    · have hd := (hL15 hX).1 ho
      have hle: (l: ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have: (1: ℚ) ≤ (-(o: ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have: (o: ℚ) - 1 ≤ hL1 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex: ∃ i, 0 < hL0 i
    · obtain ⟨i, hi⟩ := hex
      have hj: ∀ j, j ≠ i → hL0 j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs: ∑ j, hL0 j = hL0 i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (hL0 j): ℤ): ℚ) / k j = (hL0 i: ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have hL19: (0: ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX: X
      · have: (hL0 i: ℚ) ≤ hL1 := by exact_mod_cast hL34 hX i
        have: (0: ℚ) ≤ (hL0 i: ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) hL19.le
        linarith
      · have hd := (hL15 hX).2 i hi
        have hle: (k i: ℤ) ≤ hL0 i := Int.le_of_dvd hi hd
        have: (1: ℚ) ≤ (hL0 i: ℚ) / k i := by
          rw [le_div_iff₀ hL19, one_mul]; exact_mod_cast hle
        have: (hL0 i: ℚ) - 1 ≤ hL1 := by exact_mod_cast hL26 i
        linarith
    · push Not at hex
      have h0: ∀ i, hL0 i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho
end w395085
namespace w395085
theorem w060921 {Dir: Type} (s: Finset Dir) (r: ℕ) (k: Fin r → ℕ) (l: ℕ) (P H: Dir → ℚ)
    (Z: Fin r → Dir → ℚ) (hP: ∀ d, 0 ≤ P d) (d0: Dir) (hL2: d0 ∈ s) (hP0: 0 < P d0)
    (hH: ∑ d ∈ s, H d = 0) (hL8: ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (hL30: ∀ d, ((r: ℚ) - 1)*P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r: ℚ) - 1 ≤ ∑ i, (1: ℚ) / k i+1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have hL29: 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) hL2)
  have E: ∑ d ∈ s, (((r: ℚ) - 1)*P d - P d / l - ∑ i, Z i d / k i) =
      N*((r: ℚ) - 1 - 1 / l - ∑ i, (1: ℚ) / k i) := by
    have h1: ∑ d ∈ s, ((r: ℚ) - 1)*P d = ((r: ℚ) - 1)*N := (Finset.mul_sum _ _ _).symm
    have h2: ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3: ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, hL8]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4: N * ∑ i, (1: ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle: N*((r: ℚ) - 1 - 1 / l - ∑ i, (1: ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => hL30 d
  by_contra hq
  have: 0 < (r: ℚ) - 1 - 1 / l - ∑ i, (1: ℚ) / k i := by linarith
  have := mul_pos hL29 this
  linarith
end w395085
namespace w395085
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
def w088801 (X: Set S.Dir) (t: F): Prop := FieldCharZeroCharZeroQuotData S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.finsuppStrictBound (D g*t) = S.finsuppStrictBound g*S.finsuppStrictBound (D t) →
    ∀ d, primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) ∧ (0 ≤ primrecSucc (S.w d g) → 0 ≤ primrecSucc (S.w d (D g))) ∧
      (d ∈ X → primrecSucc (S.w d g) ≤ primrecSucc (S.w d (D g)))
theorem w752697 {g: F} (hg: S.finsuppStrictBound g = 1) {d0: S.Dir} (hL2: primrecSucc (S.w d0 g) < 0) {c: K}
    (hc: S.finsuppStrictBound (algebraMap K F c) ≤ 1): S.finsuppStrictBound (g - algebraMap K F c) = 1 := by
  have e: S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact w809429 S hg hL2 hc
  have w586492: S.w d0 g ≠ 0 := by
    intro h0; rw [h0, primrecSucc] at hL2; simp at hL2
  have h0: g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact w586492 e.symm
  rw [w345472 S h0, ← S.size d0, e, S.size, hg, valueEqZero_15]
theorem heightOfSplit (X: Set S.Dir) {t: F} (hT: w088801 S X t) {g: F} (hg: S.finsuppStrictBound g = 1) {d0: S.Dir}
    (hL2: primrecSucc (S.w d0 g) < 0) {r: ℕ} (c: Fin r → K) (k: Fin r → ℕ) (l: ℕ)
    (hk: ∀ i, Odd (k i)) (hl: Odd l)
    (hc: ∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1)
    (hL4: ∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l: ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i,
      0 < primrecSucc (S.w d (g - algebraMap K F (c i))) → (k i: ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i))))
    (hL3: S.finsuppStrictBound (D g*t) = S.finsuppStrictBound g*S.finsuppStrictBound (D t)) :
    (r: ℚ) - 1 ≤ ∑ i, (1: ℚ) / k i+1 / l := by
  obtain ⟨_, ht, w802711⟩ := hT
  have w586492: g ≠ 0 := by rintro rfl; simp at hg
  set gi: Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have hL5: ∀ i, S.finsuppStrictBound (gi i) = 1 := fun i => w752697 S hg hL2 (hc i).1
  have hL9: ∀ i, gi i ≠ 0 := fun i h => by have := hL5 i; rw [h] at this; simp at this
  have hL10: ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have hL36: S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hL16: D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at hL3; exact hL36 hL3.symm
  have cg := w802711 g w586492 hL3
  have hL22: ∀ i d, primrecSucc (S.w d (gi i)) - 1 ≤ primrecSucc (S.w d (D g)) ∧
      (0 ≤ primrecSucc (S.w d (gi i)) → 0 ≤ primrecSucc (S.w d (D g))) ∧
      (d ∈ X → primrecSucc (S.w d (gi i)) ≤ primrecSucc (S.w d (D g))) := fun i d => by
    have := w802711 (gi i) (hL9 i) (by rw [hL10 i, hL5 i, ← hg]; exact hL3) d
    rwa [hL10 i] at this
  set h := D g / ∏ i, gi i with hh
  have hL24: ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hL9 i
  have h0: h ≠ 0 := div_ne_zero hL16 hL24
  have nz: ∀ d {x: F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have hL33: ∀ d, primrecSucc (S.w d h) = primrecSucc (S.w d (D g)) - ∑ i, primrecSucc (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, w752792 (nz d hL16) (nz d hL24), map_prod, w898257 _ _ fun i => nz d (hL9 i)]
  have pole: ∀ d, primrecSucc (S.w d g) < 0 → ∀ i, primrecSucc (S.w d (gi i)) = primrecSucc (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact w809429 S hg hd (hc i).1
  have hL14: ∀ d, 0 ≤ primrecSucc (S.w d g) → ∀ i, 0 ≤ primrecSucc (S.w d (gi i)) := by
    intro d hd i
    rw [← w949177 S (hL5 i)]
    have h1 := (w949177 S hg d).mpr hd
    have h2 := w139519 S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq: ∀ d i j, 0 < primrecSucc (S.w d (gi i)) → 0 < primrecSucc (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← w261519 S (hL5 i)] at hi
    rw [← w261519 S (hL5 j)] at hj
    have e: gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := w587740 S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos: ∀ i, 0 < k i := fun i => (hk i).pos
  have hL25: 0 < l := hl.pos
  set s: Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum: ∀ x: F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, primrecSucc (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | primrecSucc (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel: ∀ d i, max 0 (primrecSucc (S.w d (gi i))) = primrecSucc (S.w d (gi i))+max 0 (-primrecSucc (S.w d g)) := by
    intro d i
    rcases lt_or_ge (primrecSucc (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := hL14 d ho i; omega
  have hL32: d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show primrecSucc (S.w d0 g) ≠ 0 by omega))
  refine w060921 s r k l (fun d => ((max 0 (-primrecSucc (S.w d g)): ℤ): ℚ)) (fun d => (primrecSucc (S.w d h): ℚ))
    (fun i d => ((max 0 (primrecSucc (S.w d (gi i))): ℤ): ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 hL32 (by exact_mod_cast (show 0 < max 0 (-primrecSucc (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (primrecSucc (S.w d (gi i)): ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := v705769 r k l kpos hL25 (d ∈ X) (primrecSucc (S.w d g)) (primrecSucc (S.w d (D g)))
      (fun i => primrecSucc (S.w d (gi i))) (pole d) (hL14 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (hL22 i d).1) (fun hX i => (hL22 i d).2.2 hX) (fun hX => hL4 d hX)
    rw [← hL33 d] at this
    exact this
end w395085
namespace w395085
theorem w647802 {n: ℕ} (hn: Odd n) {m: ℤ} (h: (n: ℤ) ∣ 2*m): (n: ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h
theorem w999960 {x: Γ} (h: x^2 ≤ 1): x ≤ 1 := by
  by_contra h1
  have h1: 1 < x := lt_of_not_ge h1
  have: 1*x ≤ x*x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)
theorem w136480 {x: Γ} (h: x^2 = 1): x = 1 := by
  refine le_antisymm (w999960 h.le) ?_
  by_contra h1
  have h1: x < 1 := lt_of_not_ge h1
  have: x*x ≤ x*1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
theorem w280035: S.finsuppStrictBound (2: F) < 1 := by
  have := S.small; simpa using this
theorem w375758 {x: F} (hx: S.finsuppStrictBound x ≤ 1): S.finsuppStrictBound (2*x) < 1 := by
  rw [map_mul]
  calc S.finsuppStrictBound 2*S.finsuppStrictBound x ≤ S.finsuppStrictBound 2*1 := mul_le_mul_right hx _
    _ = S.finsuppStrictBound 2 := mul_one _
    _ < 1 := w280035 S
theorem w351926 {X: Set S.Dir} {t: F} (hT: w088801 S X t) {g: F} (hg: S.finsuppStrictBound g = 1)
    (hna: S.finsuppStrictBound (D g*t) ≠ S.finsuppStrictBound g*S.finsuppStrictBound (D t)): ∃ a, S.finsuppStrictBound (g - a^2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, hL7⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (w280035 S)
  set e := g - a^2 - t*b^2 with w878028
  have hs1: S.finsuppStrictBound (a^2+t*b^2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a^2+t*b^2 - g = -e by rw [w878028]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have hL12: S.finsuppStrictBound a^2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2: S.finsuppStrictBound t*S.finsuppStrictBound b^2 ≤ 1 := hs1 ▸ le_max_right _ _
  have hL38 := w999960 hL12
  have hL28: S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hL17: 0 < S.finsuppStrictBound (D t) := zero_lt_iff.mpr hL28
  have hL35: S.finsuppStrictBound (t*b^2) < 1 := by
    by_contra hL11
    have h1: S.finsuppStrictBound (t*b^2) = 1 := by
      rw [map_mul, map_pow] at hL11 ⊢; exact le_antisymm hb2 (not_lt.mp hL11)
    apply hna
    rw [hg, one_mul]
    have hL27: D g*t = (D e*t+2*a*(D a*t)+2*(t*b)*(D b*t)) +
        (t*b^2)*D t := by
      have: g = e+a^2+t*b^2 := by rw [w878028]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [hL27, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have hL20: ∀ y: Γ, y ≤ S.finsuppStrictBound 2*S.finsuppStrictBound (D t) → y < S.finsuppStrictBound (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.finsuppStrictBound 2*S.finsuppStrictBound (D t) < 1*S.finsuppStrictBound (D t) := mul_lt_mul_of_pos_right (w280035 S) hL17
          _ = S.finsuppStrictBound (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.finsuppStrictBound (D e*t) ≤ S.finsuppStrictBound e*S.finsuppStrictBound (D t) := hL7 e
        _ < 1*S.finsuppStrictBound (D t) := mul_lt_mul_of_pos_right he1 hL17
        _ = S.finsuppStrictBound (D t) := one_mul _
    · apply hL20
      rw [map_mul, map_mul]
      calc S.finsuppStrictBound 2*S.finsuppStrictBound a*S.finsuppStrictBound (D a*t) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound a*(S.finsuppStrictBound a*S.finsuppStrictBound (D t)) :=
            mul_le_mul_right (hL7 a) _
        _ = S.finsuppStrictBound 2*(S.finsuppStrictBound a^2*S.finsuppStrictBound (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.finsuppStrictBound 2*(1*S.finsuppStrictBound (D t)) := mul_le_mul_right (mul_le_mul_left hL12 _) _
        _ = S.finsuppStrictBound 2*S.finsuppStrictBound (D t) := by rw [one_mul]
    · apply hL20
      rw [map_mul, map_mul, map_mul]
      calc S.finsuppStrictBound 2*(S.finsuppStrictBound t*S.finsuppStrictBound b)*S.finsuppStrictBound (D b*t) ≤
            S.finsuppStrictBound 2*(S.finsuppStrictBound t*S.finsuppStrictBound b)*(S.finsuppStrictBound b*S.finsuppStrictBound (D t)) := mul_le_mul_right (hL7 b) _
        _ = S.finsuppStrictBound 2*((S.finsuppStrictBound t*S.finsuppStrictBound b^2)*S.finsuppStrictBound (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.finsuppStrictBound 2*(1*S.finsuppStrictBound (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.finsuppStrictBound 2*S.finsuppStrictBound (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a^2 = e+t*b^2 by rw [w878028]; ring]
  exact Valuation.map_add_lt _ he1 hL35
end w395085
namespace w395085
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
theorem w206726 {x y: F} (hx: S.finsuppStrictBound x = 1) (h: S.finsuppStrictBound (x - y^2) < 1) :
    S.finsuppStrictBound y = 1 ∧ ∀ d, primrecSucc (S.w d x) = 2*primrecSucc (S.w d y) := by
  have h2: S.finsuppStrictBound (y^2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y^2 - x = -(x - y^2) by ring, Valuation.map_neg, hx]; exact h
  have hL13: S.finsuppStrictBound y = 1 := w136480 (by rw [← map_pow]; exact h2)
  have hL31: y ≠ 0 := by rintro rfl; simp at hL13
  refine ⟨hL13, fun d => ?_⟩
  rw [w777057 S (by rw [h2]; exact h) d, map_pow,
    w650837 ((Valuation.ne_zero_iff _).mpr hL31) 2]
  push_cast; ring
theorem w373761 {a A g: F} (hA: S.finsuppStrictBound A ≤ 1) (ha: S.finsuppStrictBound a ≤ 1) (hga: S.finsuppStrictBound (g - a^2) < 1) :
    S.finsuppStrictBound (g - A^2 - (a - A)^2) < 1 := by
  rw [show g - A^2 - (a - A)^2 = (g - a^2)+2*(A*(a - A)) by ring]
  refine Valuation.map_add_lt _ hga (w375758 S ?_)
  rw [map_mul]
  calc S.finsuppStrictBound A*S.finsuppStrictBound (a - A) ≤ S.finsuppStrictBound A*1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.finsuppStrictBound A := mul_one _
    _ ≤ 1 := hA
theorem w355757 {B C: F} (hB: S.finsuppStrictBound B ≤ 1) (hC: S.finsuppStrictBound C ≤ 1) (h: S.finsuppStrictBound (B^2 - C^2) = 1) :
    S.finsuppStrictBound (B - C) = 1 := by
  apply w136480
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C)^2 - (B^2 - C^2) = 2*(C*(C - B)) by ring, h]
  refine w375758 S ?_
  rw [map_mul]
  calc S.finsuppStrictBound C*S.finsuppStrictBound (C - B) ≤ S.finsuppStrictBound C*1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.finsuppStrictBound C := mul_one _
    _ ≤ 1 := hC
theorem adjoinEqTop [IsAlgClosed K] (X: Set S.Dir) {t: F} (hT: w088801 S X t) {r: ℕ} (k: Fin r → ℕ)
    (l: ℕ) (hk: ∀ i, Odd (k i)) (hl: Odd l) (d0: S.Dir) (n: ℕ) :
    ∀ (g: F) (c: Fin r → K), S.finsuppStrictBound g = 1 → primrecSucc (S.w d0 g) = -(n: ℤ) → 0 < n →
    (∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l: ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i,
      0 < primrecSucc (S.w d (g - algebraMap K F (c i))) →
        (k i: ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i)))) →
    (r: ℚ) - 1 ≤ ∑ i, (1: ℚ) / k i+1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn w252948 hc hL4
  by_cases hL3: S.finsuppStrictBound (D g*t) = S.finsuppStrictBound g*S.finsuppStrictBound (D t)
  · exact heightOfSplit S X hT hg (d0 := d0) (by omega) c k l hk hl hc hL4 hL3
  obtain ⟨a, ha⟩ := w351926 S hT hg hL3
  obtain ⟨a1, hga⟩ := w206726 S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have hL6: ∀ i, algebraMap K F (c i) = algebraMap K F (s i)^2 := fun i => by
    rw [← hs i, map_pow]
  have hA1: ∀ i, S.finsuppStrictBound (algebraMap K F (s i)) ≤ 1 := fun i =>
    w999960 (by rw [← map_pow, ← hL6]; exact (hc i).1)
  have hL21: ∀ i d, primrecSucc (S.w d (g - algebraMap K F (c i))) =
      2*primrecSucc (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := w752697 S hg (show primrecSucc (S.w d0 g) < 0 by omega) (hc i).1
    rw [hL6 i] at hu ⊢
    exact (w206726 S hu (w373761 S (hA1 i) a1.le ha)).2 d
  have hm: primrecSucc (S.w d0 a) = -((n / 2: ℕ): ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply w355757 S (hA1 i) (hA1 j)
    rw [← hL6, ← hL6, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := hL4 d hd
    refine ⟨fun hneg => w647802 hl ?_, fun i hpos => w647802 (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← hL21 i d]; exact h2 i (by rw [hL21 i d]; omega)
end w395085
theorem w395085: w950006 := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ hL4
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, hL2⟩ : ∃ d0, primrecSucc (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (w395085.w949177 S hg d).mpr (h d)
    exact hnc a ha
  exact w395085.adjoinEqTop S X hT k l hk hl d0 (-primrecSucc (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    hL4
end Arithmetic.LevelSeven
end
end
end
