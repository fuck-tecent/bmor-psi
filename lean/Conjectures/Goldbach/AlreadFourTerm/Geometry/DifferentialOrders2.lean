import Conjectures.Goldbach.AlreadFourTerm.Geometry.DifferentialOrders1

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
namespace w665436
theorem w449205 {F: Type} [Field F] (K: Type) [Field K] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have hL98: δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he: w (δ (-g)+δ g) ≤ w 2*w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, hL98, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e: δ (-g)+δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have w503105: w (2: F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL27: w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key: jjImpl D δ (-g) h - jjImpl D δ g h = -((δ (-g)+δ g)*D h) / (2*g*h) := by
    simp only [jjImpl, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, subringIdentity, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g)+δ g)*w (D h)*(w 2*w g*w h)⁻¹
      ≤ (w 2*w g)*w (D h)*(w 2*w g*w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h)*(w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero w503105 hL27)]
theorem w422063 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have w503105: S.finsuppStrictBound (2: F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb: ∀ x: F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ*D x) / (2*x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.finsuppStrictBound (S.δ d x - S.δ0 x - φ*D x)*(S.finsuppStrictBound 2*S.finsuppStrictBound x)⁻¹
        ≤ (S.finsuppStrictBound 2*S.finsuppStrictBound x)*(S.finsuppStrictBound 2*S.finsuppStrictBound x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero w503105 hx')
  have key: jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ*D g) / (2*g)*subringIdentity D h -
        (S.δ d h - S.δ0 h - φ*D h) / (2*h)*subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)
theorem w732208 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
  have hL15: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u := hS.2.2.2.2.2.2.1
  rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hL15]
  have hm: max (maxWronskianRatio D S.finsuppStrictBound u) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) =
      maxWronskianRatio D S.finsuppStrictBound u := max_eq_left hL1
  rw [hm]
theorem w553171 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir) :
    S.w d (subringIdentity D (u 2 / u 3)) = S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) ∧ logLeNatAbs (S.w d τ) = 0 ∧
      S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0: S.finsuppStrictBound (τ^2*subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e: τ^2*subringIdentity D (u 1 / u 3)+(subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) =
      subringIdentity D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [w977660 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact w604711.1
theorem w382863 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have hu: SubMatrixRelEqCases D u := hS.2.1
  have hU := (w133312 hS).1
  have h2: (2: F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hg: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hh: u 2 / u 3 ≠ 0 := div_ne_zero (hL0 2) (hL0 3)
  have hc: S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h1: S.finsuppStrictBound (τ^2*subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3: S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) <
        S.finsuppStrictBound (τ^2*subringIdentity D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound h3
    have e: τ^2*subringIdentity D (u 1 / u 3)+(subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) =
        subringIdentity D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep: maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
    rw [(w373749 D u S.finsuppStrictBound hu hU).1, hc, max_self]
  have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hL0 0)
  have hk: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 0) ≤ w114185 D S.finsuppStrictBound S.δ0 u :=
    Finset.le_sup (f := fun k: Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 := by
    unfold matrixIdentityEqToP
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have hL47: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h7: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3))^7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
      rw [← hjk, ← hep]; exact hk.trans hL1
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti: ∀ g h: F, jjImpl D S.δ0 g h = -jjImpl D S.δ0 h g := by
    intro g h; unfold jjImpl symbol; ring
  have hom_neg: ∀ g: F, subringIdentity D (-g) = subringIdentity D g := by
    intro g; unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with w799495
  set h := u 2 / u 3 with w730680
  have d1 := w449205 K D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 hg (neg_ne_zero.mpr hh)
  have d2 := w449205 K D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 hh hg
  rw [hom_neg] at d1
  have w694113: jjImpl D S.δ0 (-g) (-h) = jjImpl D S.δ0 g h+(jjImpl D S.δ0 (-g) (-h) - jjImpl D S.δ0 g (-h)) -
      (jjImpl D S.δ0 (-h) g - jjImpl D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [w694113, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ hL47 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2
theorem w170225 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
  have hA := w617096 hS
  have hU := (w133312 hS).1
  have hj := w382863 hS hτ hL1
  have hc := (w553171 hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, w589802⟩, -⟩ := hL
  have hep := (w373749 D u S.finsuppStrictBound hu hU).1
  rw [hc, max_self] at hep
  have ha0: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h0: S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
    rw [max_eq_left hL1, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have e1: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, hom]
  have e2: subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by rw [neg_div, hom]
  have hg: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hL199: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) ≤
      S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3)^2 :=
    w589802 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have hL24: size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 :=
    calc _ ≤ S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3)^2 := hL199
      _ ≤ S.finsuppStrictBound 2*S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hL24 2) _
      _ < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e: prodMemF D (S.δ d) (q d) u = prodMemF D S.δ0 q0 u+(prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff
theorem w906254 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hl: logLeNatAbs x = logLeNatAbs y)
    (ho: primrecSucc x = primrecSucc y): x = y :=
  le_antisymm ((w589848 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((w589848 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))
theorem w657393 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hl: logLeNatAbs x = logLeNatAbs y)
    (ho: primrecSucc y < primrecSucc x): x < y :=
  not_le.mp fun h => by
    rcases (w589848 hy hx).mp h with h | ⟨_, h⟩ <;> linarith
theorem w517066 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  rcases (w589848 hx hy).mp h with h | ⟨h, _⟩ <;> linarith
theorem w282699 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) {g h: F} (hg: g ≠ 0) (hgh: S.finsuppStrictBound g < S.finsuppStrictBound h) :
    logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
  have hh: h ≠ 0 := by rintro rfl; simp at hgh
  have hg0: S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0: S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((w589848 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]⟩
theorem w733577 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) (ht: 1 < S.w d τ) :
    S.w d ((u 0+u 2) / u 3*jjImpl D (S.δ d) (u 2 / u 3) ((u 0+u 2) / u 3)) =
      S.w d (subringIdentity D (u 1 / u 3))*S.w d τ := by
  have hu: SubMatrixRelEqCases D u := hS.2.1
  have hO: ArithmeticLevelSevenCondition S.finsuppStrictBound u := hS.2.2.2.2.2.2.2
  have hL9: BoundMaxOfFnData (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨hL94, hL20, w286148⟩ := w133312 hS
  obtain ⟨hct, hlt, hc0⟩ := w553171 hS hτ d
  have hL6: (2: F) ≠ 0 := by
    have: (algebraMap K F) 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hL161: 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have hL208: 0 < S.finsuppStrictBound (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13: S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, hL20 d 1, hL20 d 3, div_self]
    rw [← hL20 d 3]; exact hL161.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0+u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have hL13: b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have hL123: b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0+u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b: 1+b = -u 1 / u 3 := by rw [hL123, neg_div]; ring
  have hL49: D b = -(u 1 / u 3*subringIdentity D (u 1 / u 3)) := by
    rw [hL123, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, subringIdentity,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have hL25: S.w d (D b) = S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hL49, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have hL171: S.w d (1+b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv: S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ hL161, hL20 d 3, ← hL20 d 2]
    exact w286148 d 0 2
  have hL298: logLeNatAbs (S.w d b) < 0 := by
    rw [S.size]
    have h0: S.finsuppStrictBound b < S.finsuppStrictBound 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ hL208, hL94 3]
      exact hO 0 2
    have := w282699 S hL13 h0
    rwa [Valuation.map_one, w604711.1] at this
  have hL22: S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have hL21: S.w d 2 < 1 := by
    simpa using w376490 S d hL22
  have hL294: logLeNatAbs (S.w d 2) < 0 := by
    rw [S.size]
    have := w282699 S hL6 hL22
    rwa [Valuation.map_one, w604711.1] at this
  have ha0: subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hL8: S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have hL254: primrecSucc (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have: S.w d τ ≤ 1 := (w589848 hL8 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, w604711.1], by rw [w604711.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU: -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hL183: subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by
    simp only [subringIdentity, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
    simp only [subringIdentity, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hL110: S.w d (subringIdentity D (-u 2 / u 3)) = S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) := by rw [hL183, hct]
  have hL30: S.w d (subringIdentity D (-u 2 / u 3)) ≠ 0 := by
    rw [hL110]; exact mul_ne_zero (pow_ne_zero 2 hL8) hx0
  have hL52: logLeNatAbs (S.w d (subringIdentity D (-u 2 / u 3))) = logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [hL110, (w817129 (pow_ne_zero 2 hL8) hx0).1, (w445395 hL8 2).1, hlt]; ring
  have hL41: S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr hL13
  have hL167: S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr hL6
  have hL72 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hL21 (S.ap d) hL9 (-u 2 / u 3) b 1
    hU hL13 one_ne_zero
  have hE := hL72.2.2.2 hbv.le hL171
  have hL70: D b = b*subringIdentity D b := by rw [subringIdentity, mul_div_cancel₀ _ hL13]
  have hX: b^2*(q d b / b^2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 hL13)
  have w759487: (b*jjImpl D (S.δ d) (-u 2 / u 3) b)^2 =
      -(subringIdentity D (-u 2 / u 3)*D b) +
      ((1+b)^2*natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1+b) + -((1+b)^2
          * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1+b) -
          b^2*natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) b -
          b*subringIdentity D (-u 2 / u 3)*(subringIdentity D b - subringIdentity D (-u 2 / u 3)))+b*subringIdentity D (-u 2 / u 3)^2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3)^2*D b^2) +
        -(q d b*subringIdentity D (-u 2 / u 3)^2) + -(b*subringIdentity D (-u 2 / u 3)*D b)) := by
    simp only [natDegreeIdentity]
    linear_combination (subringIdentity D (-u 2 / u 3)+q d (-u 2 / u 3) / (-u 2 / u 3)^2*(D b+b
        * subringIdentity D b) +
      b*subringIdentity D (-u 2 / u 3))*hL70 - subringIdentity D (-u 2 / u 3)^2*hX
  have hM: S.w d (-(subringIdentity D (-u 2 / u 3)*D b)) = S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, hL110, hL25]
  have hL33: S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hL8) hx0) hx0
  have hL38: logLeNatAbs (S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3))) = 2
      * logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [(w817129 (mul_ne_zero (pow_ne_zero 2 hL8) hx0) hx0).1,
      (w817129 (pow_ne_zero 2 hL8) hx0).1, (w445395 hL8 2).1, hlt]
    ring
  have hL121: primrecSucc (S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3))) = 2
      * primrecSucc (S.w d τ)+2*primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [(w817129 (mul_ne_zero (pow_ne_zero 2 hL8) hx0) hx0).2,
      (w817129 (pow_ne_zero 2 hL8) hx0).2, (w445395 hL8 2).2]
    push_cast; ring
  have hx2: S.w d (subringIdentity D (u 1 / u 3))^2 < S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    refine w657393 (pow_ne_zero 2 hx0) hL33 ?_ ?_
    · rw [hL38, (w445395 hx0 2).1]; push_cast; ring
    · rw [hL121, (w445395 hx0 2).2]; push_cast; omega
  have hL198: S.w d (prodMemF D (S.δ d) (q d) u) < S.w d (subringIdentity D (u 1 / u 3))^2 := by
    have h := w170225 hS hτ hL1 d
    rw [← Valuation.map_pow] at h
    have h' := w376490 S d h
    rwa [Valuation.map_pow] at h'
  have hL220: natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1+b) = prodMemF D (S.δ d) (q d) u := by
    rw [h1b]; simp only [prodMemF, natDegreeIdentity, jjImpl, symbol]; ring
  have ta: S.w d ((1+b)^2*natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1+b)) < S.w d τ^2
      * S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, hL171, one_pow, one_mul, hL220]
    exact lt_trans hL198 hx2
  have hL236: S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1+b)) = 0 ∨
      logLeNatAbs (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1+b))) ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    by_cases hz: jjImpl D (S.δ d) (-u 2 / u 3) (1+b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle: S.finsuppStrictBound (jjImpl D (S.δ d) (-u 2 / u 3) (1+b)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [h1b]
      have e1: jjImpl D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [jjImpl, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := w422063 S d hL6 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, hL183, hc0, max_self] at hc
      have hj := w382863 hS hτ hL1
      rw [← sub_add_cancel (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact w517066 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb: S.w d (-((1+b)^2*natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1+b) -
          b^2*natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) b -
          b*subringIdentity D (-u 2 / u 3)*(subringIdentity D b - subringIdentity D (-u 2 / u 3)))) < S.w d τ^2
              * S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0: max (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1+b))) (S.w d (subringIdentity D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr hL30) (le_max_right _ _)).ne'
    have hlm: logLeNatAbs (max (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1+b))) (S.w d (subringIdentity D (-u 2 / u 3))))
        ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
      rcases le_total (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1+b)))
          (S.w d (subringIdentity D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, hL52]
      · rw [max_eq_left h]
        rcases hL236 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) hL30
        · exact h'
    apply w574241 hL33
    rw [(w817129 (mul_ne_zero hL167 hm0) hL30).1, (w817129 hL167 hm0).1, hL52, hL38]
    linarith
  have hL241: S.w d (b*subringIdentity D (-u 2 / u 3)^2) < S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply w574241 hL33
    rw [(w817129 hL41 (pow_ne_zero 2 hL30)).1, (w445395 hL30 2).1, hL52, hL38]
    push_cast; linarith
  have hL253: S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3)^2*D b^2)) < S.w d τ^2
      * S.w d (subringIdentity D (u 1 / u 3))*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, hL25]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (hL9.bound _)
  have hL255: S.w d (-(q d b*subringIdentity D (-u 2 / u 3)^2)) < S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (hL9.bound b) le_rfl) ?_
    apply w574241 hL33
    rw [(w817129 (pow_ne_zero 2 hL41) (pow_ne_zero 2 hL30)).1, (w445395 hL41 2).1,
      (w445395 hL30 2).1, hL52, hL38]
    push_cast; linarith
  have w589363: S.w d (-(b*subringIdentity D (-u 2 / u 3)*D b)) < S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, hL25]
    apply w574241 hL33
    rw [(w817129 (mul_ne_zero hL41 hL30) hx0).1, (w817129 hL41 hL30).1, hL52, hL38]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) hL241) hL253) hL255) w589363
  rw [← hM] at hR
  have hsq: S.w d (b*jjImpl D (S.δ d) (-u 2 / u 3) b)^2 = S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, w759487, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have hL109: S.w d (b*jjImpl D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hL33 hsq.symm
  have hL150: S.w d (subringIdentity D (u 1 / u 3))*S.w d τ ≠ 0 := mul_ne_zero hx0 hL8
  have hbj: S.w d (b*jjImpl D (S.δ d) (-u 2 / u 3) b) = S.w d (subringIdentity D (u 1 / u 3))*S.w d τ := by
    have hl := congrArg logLeNatAbs hsq
    have ho := congrArg primrecSucc hsq
    rw [(w445395 hL109 2).1, hL38] at hl
    rw [(w445395 hL109 2).2, hL121] at ho
    refine w906254 hL109 hL150 ?_ ?_
    · rw [(w817129 hx0 hL8).1, hlt]; push_cast at hl; linarith
    · rw [(w817129 hx0 hL8).2]; push_cast at ho; omega
  have hneg := w449205 K D (S.w d) (S.δ d) (S.ap d) hL6 (div_ne_zero hu2 hu3) hL13
  rw [← neg_div] at hneg
  have hL28: S.w d (b*(jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b*jjImpl D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b*S.w d (jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b*S.w d (subringIdentity D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (subringIdentity D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← hL70, hL25]
      _ < S.w d (subringIdentity D (u 1 / u 3))*S.w d τ := w657393 hx0 hL150
          (by rw [(w817129 hx0 hL8).1, hlt, add_zero])
          (by rw [(w817129 hx0 hL8).2]; omega)
  have e2: b*jjImpl D (S.δ d) (u 2 / u 3) b = b*jjImpl D (S.δ d) (-u 2 / u 3) b -
      b*(jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ hL28, hbj]
theorem w983069 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) (d: S.Dir) (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) < maxWronskianRatio D (S.w d) u) :
    maxNonnegative D (S.w d) (S.δ d) (toFunInvFun 1 u) =
      S.w d ((u 0+u 2) / u 3*jjImpl D (S.δ d) (u 2 / u 3) ((u 0+u 2) / u 3))^7 ∧
      smallerPairValuationRatio (S.w d) (toFunInvFun 1 u) = 1 := by
  have hu: SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := w133312 hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := w979036 D u (S.w d)
  have e0: toFunInvFun 1 u 0 = u 0 := rfl
  have e1: toFunInvFun 1 u 1 = u 2 := rfl
  have e2: toFunInvFun 1 u 2 = u 1 := rfl
  have w694113: toFunInvFun 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN: maxCoordinateValuation (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have hL111: CondSuccCondition D (S.w d) (toFunInvFun 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, w694113, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [Arithmetic.LevelSeven.maxNonnegative, if_pos hL111, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA: (∏ i, toFunInvFun 1 u i)*nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 1 u)^7*u 3^3 =
        ((u 0+u 2) / u 3*jjImpl D (S.δ d) (u 2 / u 3) ((u 0+u 2) / u 3))^7 *
          (u 0*u 1*u 3^4 / u 2^6) := by
      simp only [nonnegativeMaxNonnegative, Fin.prod_univ_four, e0, e1, e2, w694113]
      field_simp
    have hL221: S.w d (u 0*u 1*u 3^4 / u 2^6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, hL221, mul_one, Valuation.map_pow]
  · rw [smallerPairValuationRatio, hnA, e0, e1, e2, w694113, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]
theorem w335530 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) < maxWronskianRatio D (S.w d) u) :
    v739766 u S d ≤ 14*primrecSucc (maxWronskianRatio D (S.w d) u)+56*w882494 S τ d := by
  have hu: SubMatrixRelEqCases D u := hS.2.1
  have hL21: S.w d 2 < 1 := by
    have h := w376490 S d (g := (2: F)) (h := 1) (by simpa using S.small)
    simpa using h
  have hL9: BoundMaxOfFnData (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hL21 (S.ap d) hL9
  have hL235 := hS.1.2.1 K F D (toFunInvFun 1 u) (w626191 hu) (S.w d) (S.δ d) (q d) hL21 (S.ap d) hL9
  obtain ⟨_, w822471⟩ := w979036 D u (S.w d)
  have hL80: dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1: Fin 4) 2)]
    exact hL235.2.2 (by rw [w822471]; exact hd)
  obtain ⟨hL94, hL20, -⟩ := w133312 hS
  obtain ⟨hc', hlt, hc0⟩ := w553171 hS hτ d
  have hxd: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht: 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := w373749 D u (S.w d) hu (hL20 d)
    have hle: maxWronskianRatio D (S.w d) u ≤ pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) ≤ 1*S.w d (subringIdentity D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd: S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hL185: maxWronskianRatio D (S.w d) u = (S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)))^7 := by
    rw [(w373749 D u (S.w d) hu (hL20 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have hL35: maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
    rw [(w373749 D u S.finsuppStrictBound hu hL94).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have hL290 := w732208 hS hL1
  obtain ⟨hjs, hL51⟩ := w983069 hS d hd
  have hL61 := w733577 hS hτ hL1 d ht
  have hC: (smallerPairValuationRatio (S.w d) (toFunInvFun 1 u)*maxWronskianRatio D (S.w d) (toFunInvFun 1 u))^6 *
      maxNonnegative D (S.w d) (S.δ d) (toFunInvFun 1 u)^8 ≤ dEqAdd D (S.w d) (S.δ d) u := by
    rw [hL80]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_max_of_le_right (le_max_left _ _)
  rw [hL51, one_mul, w822471, hL185, hjs, hL61] at hC
  have hA: S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB: S.w d (subringIdentity D (u 1 / u 3))*S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have hL89: (S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)))^7 ≠ 0 := pow_ne_zero _ hA
  have hL75: (S.w d (subringIdentity D (u 1 / u 3))*S.w d τ)^7 ≠ 0 := pow_ne_zero _ hB
  have hL181 := w817129 (pow_ne_zero 6 hL89) (pow_ne_zero 8 hL75)
  have hL187 := w445395 hL89 6
  have hL175 := w445395 hL75 8
  have hA' := w445395 hA 7
  have hB' := w445395 hB 7
  have hL74 := w817129 (pow_ne_zero 2 htd) hxd
  have hL157 := w817129 hxd htd
  have hL31 := w445395 htd 2
  have hL288: dEqAdd D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hL216: logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 98*logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [hcont, hL290, hL35, ← pow_mul, (w445395 hx0 _).1, S.size]
    push_cast; ring
  have hL19 := w885938 (mul_ne_zero (pow_ne_zero 6 hL89) (pow_ne_zero 8 hL75)) hL288 hC (by
    rw [hL216, hL181.1, hL187.1, hL175.1, hA'.1, hB'.1, hL74.1, hL157.1, hL31.1, hlt]
    push_cast; ring)
  rw [hL181.2, hL187.2, hL175.2, hA'.2, hB'.2, hL74.2, hL157.2, hL31.2] at hL19
  have hL254: primrecSucc (S.w d τ) < 0 := by
    have h1 := w885938 one_ne_zero htd ht.le (by rw [w604711.1, hlt])
    rw [w604711.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have: S.w d τ ≤ 1 := (w589848 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, w604711.1], by rw [w604711.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have hL195: S.w d (τ+1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk: w882494 S τ d = -primrecSucc (S.w d τ) := by
    unfold w882494
    rw [hL195]
    omega
  have hL67: v739766 u S d = primrecSucc (dEqAdd D (S.w d) (S.δ d) u) := rfl
  rw [hL67, hk, hL185, (w445395 hA 7).2, hL74.2, hL31.2]
  push_cast at hL19 ⊢
  linarith
end w665436
end Arithmetic.LevelSeven
end
end

/- P.M21678 · DirectionalValuations.DirCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w665436
theorem w584722 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff
theorem w295332 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) :
    logLeNatAbs (x*y) = logLeNatAbs x+logLeNatAbs y ∧ primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩
theorem w041571: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have h: (1: Γ) ≠ 0 := one_ne_zero
  have := w295332 h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]
theorem w900027 {x: Γ} (hx: x ≠ 0) (n: ℕ) :
    logLeNatAbs (x^n) = n*logLeNatAbs x ∧ primrecSucc (x^n) = n*primrecSucc x := by
  induction n with
  | zero => simpa using w041571
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w295332 (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring
theorem w366372 {x y: Γ} (hy: y ≠ 0) (h: logLeNatAbs x < logLeNatAbs y): x < y := by
  by_cases hx: x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (w584722 hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith
theorem w162585 {x y: Γ} (hx: x ≠ 0) (hxo: primrecSucc x = 0) (hyo: primrecSucc y = 0) (h: x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy: y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (w584722 hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((w584722 hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))
theorem w005468 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (hl: logLeNatAbs x = logLeNatAbs y) (h: x ≤ y) :
    primrecSucc y ≤ primrecSucc x := by
  rcases (w584722 hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'
theorem w203813 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) {x y: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) (d: S.Dir): S.w d x < S.w d y := by
  have hy: y ≠ 0 := by rintro rfl; simp at h
  have hL18: S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx: x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr hL18
  apply w366372 hL18
  rw [S.size d x, S.size d y]
  exact w162585 ((Valuation.ne_zero_iff _).mpr hx) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h
theorem w379726 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) {x y: F} (h: S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) (d: S.Dir): S.w d x = S.w d y := by
  have h' := w203813 S h d
  calc S.w d x = S.w d ((x - y)+y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'
theorem w322337 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) {u: Fin 4 → F} (hO: ArithmeticLevelSevenCondition S.finsuppStrictBound u) :
    (∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hj' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u j) := hj
  have h1: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro i
    have h: S.finsuppStrictBound (u i - -u j) < S.finsuppStrictBound (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.finsuppStrictBound h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h: S.finsuppStrictBound (u i - -u 3) < S.finsuppStrictBound (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [w379726 S h d, Valuation.map_neg]
theorem w343468 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (c: Γ)
    (h: ∀ i, w (u i) = c): maxCoordinateValuation w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _
theorem w989391 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w557110 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (c: Γ) (hc: c ≠ 0) (h: ∀ i, w (u i) = c) (i j: Fin 4) :
    LevelSeven.pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
  unfold LevelSeven.pp
  rw [w343468 w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]
theorem w263955 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (hn: maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u) :
    LevelSeven.maxWronskianRatio D w (u ∘ σ) = LevelSeven.maxWronskianRatio D w u := by
  have hp: ∀ i j, LevelSeven.pp D w (u ∘ σ) i j = LevelSeven.pp D w u (σ i) (σ j) := by
    intro i j; unfold LevelSeven.pp; rw [hn]; rfl
  unfold LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
theorem w631046 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring
theorem w123519 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {τ: F} (hu: LevelSeven.SubMatrixRelEqCases D u)
    (hL2: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hτ: w224903 u S τ) :
    LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
  have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hL2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg: ∀ k, S.finsuppStrictBound (u k / u 3) = 1 := fun k => by rw [map_div₀, hL2 k, hL2 3, div_self hnA]
  have hom: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) = S.finsuppStrictBound (D (u k / u 3)) := fun k => by
    unfold subringIdentity; rw [map_div₀, hg k, div_one]
  have hc: S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e: subringIdentity D (u 2 / u 3) =
        (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3))+τ^2*subringIdentity D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum: D (u 0 / u 3) = -(D (u 1 / u 3)+D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e: u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb: ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.finsuppStrictBound (subringIdentity D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold subringIdentity
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle: LevelSeven.pp D S.finsuppStrictBound u 1 3 ≤ LevelSeven.maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [w557110 D S.finsuppStrictBound u _ hnA hL2] at hle
  refine le_antisymm ?_ hle
  unfold LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  show LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 ≤ _
  rw [w557110 D S.finsuppStrictBound u _ hnA hL2]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    w631046 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))
namespace w370480
theorem w230607 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  rcases (w584722 hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le
theorem w871737 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {τ: F} (hu: LevelSeven.SubMatrixRelEqCases D u)
    (hL2: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hL7: ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ: w224903 u S τ) (d: S.Dir) (hL0: LevelSeven.maxWronskianRatio D (S.w d) u ≠ 0) :
    logLeNatAbs (LevelSeven.maxWronskianRatio D (S.w d) u) ≤ 7*logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := by
  have hL81: S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hL2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c: Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
  have he: LevelSeven.maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u c.1 / u c.2))^7 := by
    rw [← w557110 D (S.w d) u _ hL81 (hL7 d)]; exact hc
  have hom: subringIdentity D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at hL0; exact hL0 rfl
  have hw0: S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle: S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2))^7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^7 := by
    rw [← w557110 D S.finsuppStrictBound u _ hnA hL2, ← w123519 hu hL2 hτ]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := w230607 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(w900027 hw0 7).1, (w900027 ha0 7).1] at h7
  rw [he, (w900027 ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7
theorem w779268 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (τ+1) < 1 ∧
      S.w d (subringIdentity D (u 2 / u 1)) = S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨hL2, hL7⟩ := w322337 S hS.2.2.2.2.2.2.2
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have hL81: S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hL156: S.finsuppStrictBound ((τ - 1) - (τ+1)) < S.finsuppStrictBound (τ+1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ+1) = -(2: F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have hL267: S.w d (τ - 1) = S.w d (τ+1) := w379726 S hL156 d
  have hom: subringIdentity D (u 2 / u 1) =
      (τ+1)*(τ - 1)*subringIdentity D (u 1 / u 3)+(subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      w631046 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE: S.w d (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) <
      S.w d ((τ+1)*(τ - 1)*subringIdentity D (u 1 / u 3)) := by
    have h0: S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) <
        S.finsuppStrictBound ((τ+1)*(τ - 1)*subringIdentity D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ hL156, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact w203813 S h0 d
  have hL120: S.w d (subringIdentity D (u 2 / u 1)) = S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, hL267, sq]
  refine ⟨?_, hL120⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1: S.w d (τ+1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hL58: logLeNatAbs (S.w d (τ+1)) = 0 := by rw [S.size, hτ.2.2.2]; exact w041571.1
  have hL115: primrecSucc (S.w d (τ+1)) ≤ 0 := by
    have := w005468 one_ne_zero hτ1 (by rw [hL58, w041571.1]) hlt
    rwa [w041571.2] at this
  have hL238: primrecSucc (S.w d (τ+1)) ≤ min 0 (primrecSucc (S.w d τ)) := by
    refine le_min hL115 ?_
    by_cases hneg: primrecSucc (S.w d τ) < 0
    · have hL3: S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [primrecSucc] at hneg
      have hgt: S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (w584722 hL3         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, w041571.1] at h; exact lt_irrefl _ h
        · rw [w041571.2] at h';         omega
      exact (congrArg primrecSucc (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact hL115.trans hneg
  have hL184: S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn: (S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)))^7 ≤
      LevelSeven.pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [w557110 D (S.w d) (toFunInvFun 2 u) (S.w d (u 3)) hL81 (fun i => hL7 d _), ← hL120]
    exact le_of_eq (by simp [toFunInvFun, Equiv.swap_apply_def])
  have hL0: LevelSeven.maxWronskianRatio D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hL160 := w871737 hu hL2 hL7 hτ d hL0
  have hL178 := w058443 hS hτ d
  obtain ⟨hm1, w304552⟩ := w295332 (pow_ne_zero 2 hτ1) ha
  obtain ⟨hL73, w423175⟩ := w900027 hτ1 2
  obtain ⟨hp1, hp2⟩ := w900027 hL184 7
  have hla: logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) = logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := S.size d _
  have hep: LevelSeven.maxWronskianRatio D (S.w d) u ≤ (S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)))^7 := by
    rw [w584722 hL0 (pow_ne_zero 7 hL184), hp1, hp2, hm1, w304552, hL73, w423175, hL58]
    push_cast at hL160 hL178 ⊢
    rcases lt_or_eq_of_le hL160 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [hL178]; nlinarith [hL238]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)
theorem w306255 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {g g' h: F} (hg: g ≠ 0) (hg' : g' ≠ 0) (hL4: h ≠ 0) :
    symbol D δ (g*g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g) / (g*g')*subringIdentity D h := by
  unfold symbol subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w487205 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) {h: F} (hL4: h ≠ 0) :
    symbol D δ (-1) h = -δ (-1)*subringIdentity D h := by
  unfold symbol subringIdentity
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring
theorem w631738 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have hL64: δ 0 = 0 := by simpa using h0
  rw [hL64, zero_sub] at hs
  have hL17: w (δ 1) ≤ w 2 := by
    have e: δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e: δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ hL17)
  rw [Valuation.map_neg]; exact hs
theorem w526587 {F: Type} [Field F] (w: Valuation F Γ) (h2: (2: F) ≠ 0)
    (a x: F) (ha: w a ≤ w 2): w (a*x / 2) ≤ w x := by
  have ht: w (2: F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr
theorem w489865 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {g g' h: F} (hg: g ≠ 0) (hg' : g' ≠ 0)
    (hL4: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) ∧
      w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
  by_cases h2: (2: F) = 0
  · simp [jjImpl, h2]
  have e1: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g) / (g*g')*subringIdentity D h / 2 := by
    rw [← w306255 D δ hg hg' hL4]; unfold jjImpl; ring
  have e2: jjImpl D δ (-1) h = -δ (-1)*subringIdentity D h / 2 := by
    unfold jjImpl; rw [w487205 D δ hL4]
  rw [e1, e2]
  refine ⟨w526587 w h2 _ _ ?_, w526587 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg: w (g*g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact w631738 w δ hA
theorem w905788 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {g h: F} (hg: g ≠ 0) (hL4: h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hL69: ((2: ℕ): F) = 2 := by norm_num
  simp only [hL69] at hφ
  have hsym: symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ*D g) / g*subringIdentity D h - (S.δ d h - S.δ0 h - φ*D h) / h*subringIdentity D g := by
    simp only [symbol, subringIdentity]
    field_simp
    ring
  have hL194: jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ*D g) / g*subringIdentity D h -
        (S.δ d h - S.δ0 h - φ*D h) / h*subringIdentity D g) / 2 := by
    simp only [jjImpl]
    rw [← sub_div, hsym]
  rw [hL194]
  by_cases h2: (2: F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have w503105: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq: ∀ x: F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ*D x) / x) ≤ S.finsuppStrictBound 2 := by
    intro x hx
    have hwx: S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h hL4)
theorem w669856 {x y: Γ} (h: x^7 ≤ y^7): x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h
theorem w298370 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {s: F} (hs: s^2 = 1) (x: F): subringIdentity D (s*x) = subringIdentity D x := by
  have h: (s - 1)*(s+1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold subringIdentity
    rw [neg_one_mul, map_neg, neg_div_neg_eq]
theorem w936602 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  simp only [jjImpl, symbol]
  ring
theorem w062533 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  simp only [jjImpl, symbol, sub_self, zero_div]
theorem w664976 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {h: F}
    (hL4: h ≠ 0): w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
  have e := (w489865 D w δ hA one_ne_zero one_ne_zero hL4).1
  rwa [one_mul, show jjImpl D δ 1 h - jjImpl D δ 1 h - jjImpl D δ 1 h = -jjImpl D δ 1 h by ring,
    Valuation.map_neg] at e
theorem w795182 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {g g' h: F}
    (hg: g ≠ 0) (hg' : g' ≠ 0) (hL4: h ≠ 0) {A: Γ} (hom: w (subringIdentity D h) ≤ A)
    (h1: w (jjImpl D δ g h) ≤ A) (h2: w (jjImpl D δ g' h) ≤ A): w (jjImpl D δ (g*g') h) ≤ A := by
  have e := (w489865 D w δ hA hg hg' hL4).1
  rw [show jjImpl D δ (g*g') h =
      (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h)+jjImpl D δ g h+jjImpl D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)
theorem w041852 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {g h: F}
    (hg: g ≠ 0) (hL4: h ≠ 0) {A: Γ} (hom: w (subringIdentity D h) ≤ A) (h1: w (jjImpl D δ g h) ≤ A) :
    w (jjImpl D δ g⁻¹ h) ≤ A := by
  have e := (w489865 D w δ hA hg (inv_ne_zero hg) hL4).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := w664976 D w δ hA hL4
  rw [show jjImpl D δ g⁻¹ h =
      jjImpl D δ 1 h - (jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ g⁻¹ h) - jjImpl D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)
theorem w834181 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {s h: F}
    (hs: s^2 = 1) (hL4: h ≠ 0): w (jjImpl D δ s h) ≤ w (subringIdentity D h) := by
  have h' : (s - 1)*(s+1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact w664976 D w δ hA hL4
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (w489865 D w δ hA one_ne_zero one_ne_zero hL4).2
theorem w519095 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) {s a b h: F}
    (hs: s^2 = 1) (ha: a ≠ 0) (hb: b ≠ 0) (hL4: h ≠ 0) {A: Γ} (hom: w (subringIdentity D h) ≤ A)
    (h1: w (jjImpl D δ a h) ≤ A) (h2: w (jjImpl D δ b h) ≤ A): w (jjImpl D δ (s*(a / b)) h) ≤ A := by
  have hs0: s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine w795182 D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) hL4 hom
    ((w834181 D w δ hA hs hL4).trans hom) ?_
  exact w795182 D w δ hA ha (inv_ne_zero hb) hL4 hom h1
    (w041852 D w δ hA hb hL4 hom h2)
theorem w245204 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (c: Γ) (hc: c ≠ 0)
    (h: ∀ i, w (v i) = c): LevelSeven.matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^7 := by
  unfold LevelSeven.matrixIdentityEqToP
  rw [w343468 w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)
theorem w456358 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    (∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) ∧
      ∀ s t: F, s^2 = 1 → t^2 = 1 → ∀ i j k l,
        S.finsuppStrictBound (jjImpl D S.δ0 (s*(u i / u j)) (t*(u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
          ∀ d, S.finsuppStrictBound (jjImpl D (S.δ d) (s*(u i / u j)) (t*(u k / u l))) ≤
            S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨hL2, -⟩ := w322337 S hS.2.2.2.2.2.2.2
  have hnA: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hL2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := w123519 hu hL2 hτ
  have hom: ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro i j
    have hle: LevelSeven.pp D S.finsuppStrictBound u i j ≤ LevelSeven.maxWronskianRatio D S.finsuppStrictBound u :=
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [w557110 D S.finsuppStrictBound u _ hnA hL2, hep] at hle
    exact w669856 hle
  have hk: ∀ k: Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    have h1: LevelSeven.matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k) ≤ w114185 D S.finsuppStrictBound S.δ0 u :=
      Finset.le_sup (f := fun k: Fin 4 => LevelSeven.matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [w245204 D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => hL2 _)] at h1
    exact w669856 ((h1.trans hL1).trans_eq hep)
  have w575353: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa using hk 0
  have r1: S.finsuppStrictBound (jjImpl D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2: S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr: ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have w169351: ∀ g h: F, S.finsuppStrictBound (jjImpl D S.δ0 g h) = S.finsuppStrictBound (jjImpl D S.δ0 h g) := fun g h => by
    rw [w936602, Valuation.map_neg]
  have base: ∀ a b: Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have hL100: u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero: ∀ g, S.finsuppStrictBound (jjImpl D S.δ0 g g) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := fun g => by
      rw [w062533, Valuation.map_zero]; exact zero_le
    have one: ∀ b, S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
      fun b => by
        rw [hL100]; exact (w664976 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (hr b)).trans (hom b 3)
    have one' : ∀ a, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
      fun a => (w169351 _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (w169351 _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact w575353
    | 1, 3 => exact one' _
    | 2, 0 => exact (w169351 _ _).trans_le r1
    | 2, 1 => exact (w169351 _ _).trans_le w575353
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen: ∀ s t: F, s^2 = 1 → t^2 = 1 → ∀ i j k l,
      S.finsuppStrictBound (jjImpl D S.δ0 (s*(u i / u j)) (t*(u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q: ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have hL8: t ≠ 0 := by rintro rfl; norm_num at ht
    have hh: t*(u k / u l) ≠ 0 := mul_ne_zero hL8 (div_ne_zero (hu.ne k) (hu.ne l))
    have hL76: S.finsuppStrictBound (subringIdentity D (t*(u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [w298370 D ht]; exact hom k l
    have hL126: ∀ a, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (t*(u k / u l))) ≤
        S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      intro a
      rw [w169351, q k l]
      exact w519095 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact w519095 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hs (hr i) (hr j) hh hL76 (hL126 i) (hL126 j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0: s ≠ 0 := by rintro rfl; norm_num at hs
  have hL8: t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := w905788 S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero hL8 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [w298370 D hs, w298370 D ht] at hC
  rw [show jjImpl D (S.δ d) (s*(u i / u j)) (t*(u k / u l)) =
      (jjImpl D (S.δ d) (s*(u i / u j)) (t*(u k / u l)) -
        jjImpl D S.δ0 (s*(u i / u j)) (t*(u k / u l))) +
        jjImpl D S.δ0 (s*(u i / u j)) (t*(u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))
theorem w397881 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have hL2 := (w322337 S hS.2.2.2.2.2.2.2).1
  have hep := w123519 (S := S) hu hL2 hτ
  have ha0: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0: S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
    have hA := w617096 hS
    rw [max_eq_left hL1, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, hL265⟩ := w456358 hS hτ hL1
  have hneg: ∀ x: F, -x = (-1)*x := fun x => by ring
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := by
    intro x; unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hs: size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (hL265 (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2: S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  have hpos: 0 < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3)^2
        ≤ S.finsuppStrictBound 2*S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1*S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := one_mul _
  calc S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u)
      = S.finsuppStrictBound ((prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u)+prodMemF D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u)) (S.finsuppStrictBound (prodMemF D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := max_lt hdiff h0
theorem w510819 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a: Γ} (ha: a ≠ 0) {z m: F}
    (hz: S.w d z ≤ S.w d 2*S.w d m^2) (hm: S.finsuppStrictBound m ≤ a): S.finsuppStrictBound z < a^2 := by
  by_cases hL14: z = 0
  · subst hL14; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz: S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hL14
  have hR: S.w d 2*S.w d m^2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2: S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0: S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm: m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have hL22: (2: F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have hL271: S.finsuppStrictBound m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have hL130: logLeNatAbs (S.w d z) ≤ logLeNatAbs (S.w d 2*S.w d m^2) := by
    rcases (w584722 hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := w295332 h2 (pow_ne_zero 2 hm0)
  have hL234 := w900027 hm0 2
  have hs: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
  have hL297: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := w162585 ((Valuation.ne_zero_iff _).mpr hL22) (S.hPrimrecSuccEqZero 2)
      (by rw [← Valuation.map_one S.finsuppStrictBound]; exact S.hPrimrecSuccEqZero 1) hs
    rwa [w041571.1] at this
  have hlm: logLeNatAbs (S.finsuppStrictBound m) ≤ logLeNatAbs a := by
    rcases (w584722 hL271 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := w900027 ha 2
  apply w366372 (pow_ne_zero 2 ha)
  rw [hmul.1, hL234.1, S.size d 2, S.size d m, S.size d z] at hL130
  rw [hpa.1]
  push_cast at hL130 ⊢
  linarith
theorem w852295 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a M N: Γ} (hM: ∃ m, M = S.w d m ∧ S.finsuppStrictBound m ≤ a)
    (hN: ∃ m, N = S.w d m ∧ S.finsuppStrictBound m ≤ a): ∃ m, max M N = S.w d m ∧ S.finsuppStrictBound m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN
theorem w428232 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {a: Γ} {g h: F} (hj: S.finsuppStrictBound (jjImpl D (S.δ d) g h) ≤ a)
    (hg: S.finsuppStrictBound (subringIdentity D g) ≤ a) (hL4: S.finsuppStrictBound (subringIdentity D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.finsuppStrictBound m ≤ a :=
  w852295 S d ⟨_, rfl, hj⟩ (w852295 S d ⟨_, rfl, hg⟩ ⟨_, rfl, hL4⟩)
theorem w615950 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  simp only [natDegreeIdentity, jjImpl, symbol]
  ring
theorem w843456 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w949144 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u)+prodMemF D (S.δ d) (q d) u) <
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL21: S.w d 2 < 1 := by
    have h: S.finsuppStrictBound (2: F) < S.finsuppStrictBound 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using w203813 S h d
  have hL29 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hL21 (S.ap d) (hS.2.2.2.2.1 d)
  have hL43 := w456358 hS hτ hL1
  have ha: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR: ∀ z z' : F, (∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ z = s*(u i / u j)) →
      (∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ z' = s*(u i / u j)) →
      z ≠ 0 ∧ S.finsuppStrictBound (subringIdentity D z) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
        S.finsuppStrictBound (jjImpl D (S.δ d) z z') ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have hL223: s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hL31: t^2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((hL43.2 s t hL223 hL31 i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact hL43.1 i j
      · rw [neg_one_mul, w843456]; exact hL43.1 i j
  have hL24: ∀ z z' : F, (∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ z = s*(u i / u j)) →
      (∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ z' = s*(u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
    fun z z' hz hz' => w428232 S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx: ∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s*(u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have hL26: ∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s*(u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have w682062: ∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s*(u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have hL59: ∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s*(u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have hL45: ∃ (s: F) (i j: Fin 4), (s = 1 ∨ s = -1) ∧ (-1: F) = s*(u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x: F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y: F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g: F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at hL26
  rw [← hg] at w682062 hL59
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y hL26 hL26).1
  have hg0 := (hR g g w682062 w682062).1
  have hL277 := (hR _ _ hL59 hL59).1
  have hm0 := (hR _ _ hL45 hL45).1
  have hxg: x*g = (-1)*(-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have hL230: prodMemF D δ Q (toFunInvFun 2 u) = natDegreeIdentity D δ Q (y * -g) g := by
    rw [w615950]
    show natDegreeIdentity D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have hL212: prodMemF D δ Q u = natDegreeIdentity D δ Q x y := by rw [hx, hy]; rfl
  have s1: natDegreeIdentity D δ Q ((-1)*g) g = natDegreeIdentity D δ Q (-g) g := by rw [neg_one_mul]
  have s2: natDegreeIdentity D δ Q (x*g) y = natDegreeIdentity D δ Q ((-1)*(-1)) y := by rw [hxg]
  have hL281: natDegreeIdentity D δ Q y g = natDegreeIdentity D δ Q g y := w615950 D δ Q y g
  have key: prodMemF D δ Q (toFunInvFun 2 u)+prodMemF D δ Q u =
      (natDegreeIdentity D δ Q (y * -g) g - natDegreeIdentity D δ Q y g - natDegreeIdentity D δ Q (-g) g) +
      (natDegreeIdentity D δ Q ((-1)*g) g - natDegreeIdentity D δ Q (-1) g - natDegreeIdentity D δ Q g g) +
      (natDegreeIdentity D δ Q (-1) g - subringIdentity D g^2)+(natDegreeIdentity D δ Q g g - subringIdentity D g^2) +
      -(natDegreeIdentity D δ Q (x*g) y - natDegreeIdentity D δ Q x y - natDegreeIdentity D δ Q g y) +
      (natDegreeIdentity D δ Q ((-1)*(-1)) y - natDegreeIdentity D δ Q (-1) y - natDegreeIdentity D δ Q (-1) y) +
      (natDegreeIdentity D δ Q (-1) y - subringIdentity D y^2)+(natDegreeIdentity D δ Q (-1) y - subringIdentity D y^2) +
      2*subringIdentity D g^2+2*subringIdentity D y^2 := by
    linear_combination hL230+hL212+hL281 - s1+s2
  rw [key]
  have tr := fun {z m: F} (hz: S.w d z ≤ S.w d 2*S.w d m^2)
    (hm: S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) => w510819 S d ha hz hm
  have hL63: ∀ {z: F} {M: Γ}, S.w d z ≤ S.w d 2*M^2 →
      (∃ m, M = S.w d m ∧ S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) →
      S.finsuppStrictBound z < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have hL117: ∀ z: F, S.finsuppStrictBound (subringIdentity D z) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) →
      S.finsuppStrictBound (2*subringIdentity D z^2) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3))^2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have w330596 := (hR g g w682062 w682062).2.1
  have hL141 := (hR y y hL26 hL26).2.1
  have hL286 := hL63 (hL29 y g (-g) hy0 hg0 hL277).1
    (w852295 S d (hL24 y g hL26 w682062) (hL24 _ g hL59 w682062))
  have E2 := hL63 (hL29 (-1) g g hm0 hg0 hg0).1
    (w852295 S d (hL24 _ g hL45 w682062) (hL24 g g w682062 w682062))
  have w209888 := tr (hL29 g g g hg0 hg0 hg0).2.1 w330596
  have hL250 := tr (hL29 g g g hg0 hg0 hg0).2.2.1 w330596
  have hL131 := hL63 (hL29 x y g hx0 hy0 hg0).1
    (w852295 S d (hL24 x y Rx hL26) (hL24 g y w682062 hL26))
  rw [← Valuation.map_neg] at hL131
  have E6 := hL63 (hL29 (-1) y (-1) hm0 hy0 hm0).1
    (w852295 S d (hL24 _ y hL45 hL26) (hL24 _ y hL45 hL26))
  have E7 := tr (hL29 y y y hy0 hy0 hy0).2.1 hL141
  have E8 := hL117 g w330596
  have hL256 := hL117 y hL141
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ hL286 E2) w209888) hL250) hL131) E6)
    E7) E7) E8) hL256
theorem w112087 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) {g h: F} (hg: g ≠ 0) (hL4: h ≠ 0) :
    h^2*natDegreeIdentity D δ q g h =
      (h*jjImpl D δ g h)^2+q g / g^2*D h^2+q h*subringIdentity D g^2+h*subringIdentity D g*D h := by
  unfold natDegreeIdentity
  simp only [subringIdentity]
  field_simp
theorem w578113 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y z: F} (hz: S.finsuppStrictBound z = 1) (hy: y ≠ 0)
    (h: S.finsuppStrictBound x < S.finsuppStrictBound y): S.w d x < S.w d y*S.w d z := by
  have hL14: z ≠ 0 := by rintro rfl; simp at hz
  have hL18: S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hL40: S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hL14
  by_cases hx: x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero hL18 hL40)
  apply w366372 (mul_ne_zero hL18 hL40)
  rw [(w295332 hL18 hL40).1, S.size d x, S.size d y, S.size d z, hz, w041571.1, add_zero]
  exact w162585 ((Valuation.ne_zero_iff _).mpr hx) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h
theorem w780502 {F: Type} [Field F] (w: Valuation F Γ) {m a: F} (h2: w 2 < 1)
    (ha: a ≠ 0) (hm: w m ≤ w a): w (2*m*a) < w (a^2) := by
  have hwa: 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2*(w m*w a) ≤ w 2*(w a*w a) := by gcongr
    _ < 1*(w a*w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a*w a := one_mul _
theorem w775323 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (((u 0+u 3) / u 1*jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1))^2 -
        subringIdentity D (u 1 / u 3)*D ((u 0+u 3) / u 1)) <
      (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^2 := by
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨hL2, hL7⟩ := w322337 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL83: u 0+u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, w129519⟩ := w779268 hS hτ d hd
  have hL9 := hS.2.2.2.2.1 d
  have hL29 := hS.1.1.2.1
  obtain ⟨-, hL43⟩ := w456358 hS hτ hL1
  have hL71 := w397881 hS hτ hL1 d
  have hF0 := w949144 hS hτ hL1 d
  have ha0: subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have hL3: τ+1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hL147: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
  have hL192: S.w d (2: F) < 1 := by
    have := w203813 S (x := (2: F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hL13: (u 0+u 3) / u 1 ≠ 0 := div_ne_zero hL83 h1
  have hnA: 0 < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← hL2 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have hL155: S.finsuppStrictBound ((u 0+u 3) / u 1) < 1 := by
    rw [map_div₀, hL2 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have hL154: S.w d ((u 0+u 3) / u 1) < 1 := by
    have := w203813 S (x := (u 0+u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1: 1+(u 0+u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have hL133: S.w d (1+(u 0+u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, hL7 d 2, hL7 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0: -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have hL27: S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hL7 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hL262: subringIdentity D (-u 3 / u 1) = -subringIdentity D (u 1 / u 3) := by
    rw [w631046 D (neg_ne_zero.mpr h3) h1, w631046 D h1 h3]
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
    ring
  have hL49: D ((u 0+u 3) / u 1) = -(u 2 / u 1*subringIdentity D (u 2 / u 1)) := by
    have e: (u 0+u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hL97: S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hL7 d 2, hL7 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hL25: S.w d (D ((u 0+u 3) / u 1)) =
      S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hL49, Valuation.map_neg, map_mul, hL97, one_mul, w129519]
  have hσ1: (Equiv.swap (1: Fin 4) 3) 1 = 3 := by decide
  have hσ2: (Equiv.swap (1: Fin 4) 3) 2 = 2 := by decide
  have hL48: (Equiv.swap (1: Fin 4) 3) 3 = 1 := by decide
  have hL96: prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) =
      natDegreeIdentity D (S.δ d) (q d) (-u 3 / u 1) (1+(u 0+u 3) / u 1) := by
    rw [hb1, show toFunInvFun 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [prodMemF, Function.comp_apply, hσ1, hσ2, hL48]
  have hL191: S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)^2) := by
    rw [map_pow]
    have e: prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) =
        (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u)+prodMemF D (S.δ d) (q d) u) - prodMemF D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 hL71)
  have hL47: S.finsuppStrictBound (jjImpl D (S.δ d) (-u 3 / u 1) (1+(u 0+u 3) / u 1)) ≤
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have := (hL43 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have hL85 := (hL29 K F D u hu (S.w d) (S.δ d) (q d) hL192 (S.ap d) hL9 (-u 3 / u 1)
    ((u 0+u 3) / u 1) 1 hg0 hL13 one_ne_zero).2.2.2 hL154.le hL133
  have hL163 := w112087 D (S.δ d) (q d) hg0 hL13
  have hL70: (u 0+u 3) / u 1*subringIdentity D ((u 0+u 3) / u 1) = D ((u 0+u 3) / u 1) := by
    unfold subringIdentity; field_simp
  rw [hL262] at hL85 hL163
  set b := (u 0+u 3) / u 1 with w860044
  set g := -u 3 / u 1 with w799495
  set a := subringIdentity D (u 1 / u 3) with w692773
  set E := (1+b)^2*natDegreeIdentity D (S.δ d) (q d) g (1+b) - b^2*natDegreeIdentity D (S.δ d) (q d) g b -
    b * -a*(subringIdentity D b - -a) with w730890
  have key: (b*jjImpl D (S.δ d) g b)^2 - a*D b =
      (1+b)^2*natDegreeIdentity D (S.δ d) (q d) g (1+b) - E+b*a^2 -
        q d g / g^2*D b^2 - q d b*a^2+b*a*D b := by
    rw [w730890]
    linear_combination (-1: F)*hL163+a*hL70
  rw [key]
  have hT: ∀ x, S.finsuppStrictBound x < S.finsuppStrictBound (a^2) →
      S.w d x < (S.w d a*S.w d (τ+1))^2 := by
    intro x hx
    have := w578113 S d (z := (τ+1)^2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa: 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt: 0 < S.w d (τ+1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hL3)
  have hL23: 0 < S.finsuppStrictBound a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1: S.w d ((1+b)^2*natDegreeIdentity D (S.δ d) (q d) g (1+b)) <
      (S.w d a*S.w d (τ+1))^2 := by
    rw [map_mul, map_pow, hL133, one_pow, one_mul, ← hL96]
    exact hT _ hL191
  have t2: S.w d E < (S.w d a*S.w d (τ+1))^2 := by
    rw [Valuation.map_neg] at hL85
    refine lt_of_le_of_lt hL85 ?_
    rcases max_choice (S.w d (jjImpl D (S.δ d) g (1+b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (w780502 S.finsuppStrictBound hL147 ha0 hL47)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (w780502 S.finsuppStrictBound hL147 ha0 le_rfl)
  have w823203: S.w d (b*a^2) < (S.w d a*S.w d (τ+1))^2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hL23 2) hL155
  have w748634: S.w d (q d g / g^2*D b^2) < (S.w d a*S.w d (τ+1))^2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, hL27, one_pow, div_one, hL25]
    have hq: S.w d (q d g) ≤ 1 := by
      have := hL9.bound g; rwa [hL27, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a^2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have hL279: S.w d (q d b*a^2) < (S.w d a*S.w d (τ+1))^2 := by
    refine lt_of_le_of_lt ?_ (hT (b^2*a^2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact hL9.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hL23 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le hL155 two_ne_zero
  have hL257: S.w d (b*a*D b) < (S.w d a*S.w d (τ+1))^2 := by
    rw [map_mul, map_mul, hL25]
    have e: S.w d b*S.w d a*(S.w d (τ+1)^2*S.w d a) =
        S.w d b*(S.w d a*S.w d (τ+1))^2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) hL154
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) w823203) w748634) hL279) hL257
end w370480
theorem w713875 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1) ≤ S.w d (u 1*nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 2 u)) := by
  obtain ⟨hτ1, w129519⟩ := w370480.w779268 hS hτ d hd
  have hL122 := w370480.w775323 hS hτ hL1 d hd
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨-, hL7⟩ := w322337 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL13: (u 0+u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV: u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have hL83: u 0+u 3 ≠ 0 := hu.off 0 3 (by decide)
  have hL65: (Equiv.swap (1: Fin 4) 3) 0 = 0 := by decide
  have hσ1: (Equiv.swap (1: Fin 4) 3) 1 = 3 := by decide
  have hL48: (Equiv.swap (1: Fin 4) 3) 3 = 1 := by decide
  have hG: u 1*nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 2 u) =
      (u 0+u 3) / u 1*jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1)*(u 1 / u 3) := by
    rw [show toFunInvFun 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [nonnegativeMaxNonnegative, Function.comp_apply, hL65, hσ1, hL48]
    field_simp
  have hL237: S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, hL7 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hL97: S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hL7 d 2, hL7 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hL49: D ((u 0+u 3) / u 1) = -(u 2 / u 1*subringIdentity D (u 2 / u 1)) := by
    have e: (u 0+u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hL25: S.w d (D ((u 0+u 3) / u 1)) =
      S.w d (τ+1)^2*S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hL49, Valuation.map_neg, map_mul, hL97, one_mul, w129519]
  have ha0: subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have hL3: τ+1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt: S.w d (τ+1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hL3
  have hT: S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1) ≠ 0 := mul_ne_zero hwa hwt
  have hL240: S.w d (D ((u 0+u 3) / u 1)) < S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1) := by
    rw [hL25, sq, mul_assoc, mul_comm (S.w d (subringIdentity D (u 1 / u 3))) (S.w d (τ+1))]
    calc S.w d (τ+1)*(S.w d (τ+1)*S.w d (subringIdentity D (u 1 / u 3)))
        < 1*(S.w d (τ+1)*S.w d (subringIdentity D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ+1)*S.w d (subringIdentity D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, w347809⟩ := w370480.w489865 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0+u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV hL13
  rw [neg_one_mul, ← neg_div] at hB1
  have hL295: S.w d (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1) -
      jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1)) ≤ S.w d (subringIdentity D ((u 0+u 3) / u 1)) := by
    have e: jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1) -
        jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1) =
        (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1) - jjImpl D (S.δ d) (-1) ((u 0+u 3) / u 1) -
          jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1))+jjImpl D (S.δ d) (-1) ((u 0+u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 w347809)
  have hdiff: S.w d ((u 0+u 3) / u 1*jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1) -
      (u 0+u 3) / u 1*jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1)) <
      S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ hL240
    calc S.w d ((u 0+u 3) / u 1)*S.w d (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1) -
          jjImpl D (S.δ d) (u 3 / u 1) ((u 0+u 3) / u 1))
        ≤ S.w d ((u 0+u 3) / u 1)*S.w d (subringIdentity D ((u 0+u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0+u 3) / u 1)) := by
          unfold subringIdentity
          rw [← map_mul]
          congr 1
          field_simp [hL83]
  have hsq: S.w d (((u 0+u 3) / u 1*jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1))^2) =
      (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^2 := by
    have hL197: S.w d (subringIdentity D (u 1 / u 3)*D ((u 0+u 3) / u 1)) =
        (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^2 := by
      rw [map_mul, hL25, mul_pow, sq, sq]; ac_rfl
    rw [← hL197] at hL122 ⊢
    exact Valuation.map_eq_of_sub_lt _ hL122
  have hL149: S.w d ((u 0+u 3) / u 1*jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1)) =
      S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1) := by
    rw [map_pow] at hsq
    have key: ∀ x y: Γ, x < y → x^2 < y^2 := fun x y h => by
      have hy: y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x*x ≤ x*y := by gcongr
        _ < y*y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0+u 3) / u 1*jjImpl D (S.δ d) (-u 3 / u 1) ((u 0+u 3) / u 1)))
      (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, hL237, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq hL149.symm), hL149]
theorem w370480 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ)
    (hL1: w114185 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d: S.Dir)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    v739766 u S d ≤ 14*primrecSucc (maxWronskianRatio D (S.w d) u)+56*w882494 S τ d := by
  have hL := hS.1
  have hu: LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have hL15 := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := w058443 hS hτ d
  have hL61 := w713875 hS hτ hL1 d hd
  obtain ⟨ha0, w242877, hL3, hτ1⟩ := hτ
  obtain ⟨hL2, hL7⟩ := w322337 S hO
  have hN: S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hL21: S.w d 2 < 1 := by
    have h: S.finsuppStrictBound (2: F) < S.finsuppStrictBound 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using w203813 S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) hL21 (S.ap d) (hF d)
  have hu' := w989391 hu (Equiv.swap 1 3)
  have hL247 := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) hL21 (S.ap d) (hF d)
  have hL44: ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => hL7 d _
  have hL209: maxCoordinateValuation (S.w d) (u ∘ Equiv.swap 1 3) = maxCoordinateValuation (S.w d) u := by
    rw [w343468 _ _ _ hL44, w343468 _ _ _ (hL7 d)]
  have hep := w263955 D (S.w d) u (Equiv.swap 1 3) hL209
  have hL34: toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [hL34] at hd hL61
  have hL80: dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact hL247.2.2 (by rw [hep]; exact hd)
  have hL65: (Equiv.swap (1: Fin 4) 3) 0 = 0 := by decide
  have hσ1: (Equiv.swap (1: Fin 4) 3) 1 = 3 := by decide
  have hL48: (Equiv.swap (1: Fin 4) 3) 3 = 1 := by decide
  have hL266: CondSuccCondition D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, hL65, hσ1]
      exact w203813 S (by rw [hL2 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, hL65, hσ1, hL48]
      exact w203813 S (by rw [hL2 1]; exact hO 0 3) d
  have hjs: maxNonnegative D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1*nonnegativeMaxNonnegative D (S.δ d) (u ∘ Equiv.swap 1 3))^7 := by
    unfold LevelSeven.maxNonnegative
    rw [if_pos hL266, w343468 _ _ _ hL44, map_mul, map_pow, map_prod]
    simp only [hL44, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, hL7 d 1, mul_pow, mul_right_comm, ← pow_add]
  have hL51: smallerPairValuationRatio (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold smallerPairValuationRatio
    rw [w343468 _ _ _ hL44]
    simp only [hL44, max_self, min_self]
    exact div_self hN
  have hL168: ∀ E, E ≤ maxWronskianRatio D (S.w d) u →
      E^6*(S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^56 ≤ dEqAdd D (S.w d) (S.δ d) u := by
    intro E hE
    rw [hL80]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [hL51, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' hL61 56)
  have hL35 := w123519 hu hL2 ⟨ha0, w242877, hL3, hτ1⟩
  have hL274: dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
    unfold LevelSeven.dEqAdd; rw [dif_neg hL15]; exact congrArg (· ^ 14) (max_eq_left hL1)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have hL23: S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hL136: logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 98*logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := by
    rw [hcont, hL274, hL35, ← pow_mul, (w900027 hL23 _).1]
    norm_num
  have hL127: dEqAdd D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have hL202: τ+1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have hL57: τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hL3; exact zero_ne_one hL3
  have hwa: S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1: S.w d (τ+1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hL202
  have hwt: S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hL57
  have hL158: logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) = logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := S.size d _
  have hL58: logLeNatAbs (S.w d (τ+1)) = 0 := by rw [S.size, hτ1]; exact w041571.1
  have hL189: logLeNatAbs (S.w d τ) = 0 := by rw [S.size, hL3]; exact w041571.1
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  unfold w882494
  by_cases ht: 0 ≤ primrecSucc (S.w d τ)
  · have hE: S.w d (subringIdentity D (u 1 / u 3))^7 ≤ maxWronskianRatio D (S.w d) u := by
      rw [← w557110 D (S.w d) u _ hN (hL7 d) 1 3]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := hL168 _ hE
    have hL79: (S.w d (subringIdentity D (u 1 / u 3))^7)^6 *
        (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := w295332 (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := w900027 (pow_ne_zero 7 hwa) 6
    have p2 := w900027 hwa 7
    have hL42 := w900027 (mul_ne_zero hwa hw1) 56
    have w066881 := w295332 hwa hw1
    have hL77: logLeNatAbs ((S.w d (subringIdentity D (u 1 / u 3))^7)^6 *
        (S.w d (subringIdentity D (u 1 / u 3))*S.w d (τ+1))^56) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hL136, hm.1, p1.1, p2.1, hL42.1, w066881.1, hL58, hL158]; push_cast; ring
    have hL19 := w005468 hL79 hL127 hL77 hC
    rw [hm.2, p1.2, p2.2, hL42.2, w066881.2] at hL19
    push_cast at hL19
    omega
  · rw [not_le] at ht
    have hgt: 1 < S.w d τ := by
      have h1: (1: Γ) ≤ S.w d τ := (w584722 one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [hL189, w041571.1], by rw [w041571.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, w041571.2] at ht
      exact lt_irrefl _ ht
    have hL269: S.w d (τ+1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc: S.w d (subringIdentity D (u 2 / u 3)) = S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) := by
      rw [w379726 S (y := τ^2*subringIdentity D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, hL3, one_pow, one_mul]
      exact w242877
    have hE: (S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)))^7 ≤ maxWronskianRatio D (S.w d) u := by
      rw [← hc, ← w557110 D (S.w d) u _ hN (hL7 d) 2 3]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := hL168 _ hE
    rw [hL269] at hC
    have hx: S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have hL79: ((S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)))^7)^6 *
        (S.w d (subringIdentity D (u 1 / u 3))*S.w d τ)^56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := w295332 (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := w900027 (pow_ne_zero 7 hx) 6
    have p2 := w900027 hx 7
    have hL42 := w900027 (mul_ne_zero hwa hwt) 56
    have w066881 := w295332 hwa hwt
    have hL179 := w295332 (pow_ne_zero 2 hwt) hwa
    have hL125 := w900027 hwt 2
    have hL77: logLeNatAbs (((S.w d τ^2*S.w d (subringIdentity D (u 1 / u 3)))^7)^6 *
        (S.w d (subringIdentity D (u 1 / u 3))*S.w d τ)^56) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hL136, hm.1, p1.1, p2.1, hL42.1, w066881.1, hL179.1, hL125.1, hL189, hL158]; push_cast; ring
    have hL19 := w005468 hL79 hL127 hL77 hC
    rw [hm.2, p1.2, p2.2, hL42.2, w066881.2, hL179.2, hL125.2] at hL19
    push_cast at hL19
    omega
theorem w276040 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)
theorem w121577 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b)
    (h2: primrecSucc b ≤ primrecSucc a): a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have: Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le
theorem w865378: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  constructor <;> rfl
theorem w522949 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) :
    S.w d x < S.w d y := by
  have hy: y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy: S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx: x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x: S.finsuppStrictBound x ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hx
  have hL134: S.finsuppStrictBound y ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hy
  apply w276040 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (w276040 hL134 h0x hlt).le)
  · exact absurd h (not_lt.mpr (w121577 hL134 h0x heq (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])))
theorem w218680 {F: Type} [Field F] (v: Valuation F Γ) {a b: F}
    (h: v (a+b) < v b): v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this
theorem w011954 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w535640 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) {U: Γ} (hU: U ≠ 0) (w573381: ∀ k, w (v k) = U)
    (a b: Fin 4): Arithmetic.LevelSeven.pp D w v a b = w (subringIdentity D (v a / v b))^7 := by
  have hN: maxCoordinateValuation w v = U := by
    unfold maxCoordinateValuation
    simp only [w573381]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold Arithmetic.LevelSeven.pp
  rw [hN, map_mul, map_mul, map_pow, w573381, w573381, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]
theorem w592763 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) {τ: F} (hτ: w224903 u S τ) (d: S.Dir) (i: Fin 3)
    (hd: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) :
    0 < w882494 S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [w882494, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hL16, hR, hL3, hτ1⟩ := hτ
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  set finsuppStrictBound := S.finsuppStrictBound with hw0
  set w := S.w d with hw
  set A := subringIdentity D (u 1 / u 3) with w948971
  set B := subringIdentity D (u 2 / u 3) with w332491
  set C := subringIdentity D (u 0 / u 3) with w517777
  have hN: ∀ i, finsuppStrictBound (u i+u 3) < finsuppStrictBound (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => finsuppStrictBound (u i)
    have h3: finsuppStrictBound (u 3) = finsuppStrictBound (u k) := w218680 finsuppStrictBound (by
      have := hO 3 k
      rwa [maxCoordinateValuation, hk] at this)
    intro i
    have := hO i 3
    rwa [maxCoordinateValuation, hk, ← h3] at this
  have hL20: ∀ i, w (u i) = w (u 3) := fun i =>
    w218680 w (w522949 S d (hN i))
  have hU: w (u 3) ≠ 0 := w.ne_zero_iff.mpr (hL0 3)
  have hrel: u 0*C+u 1*A+u 2*B = 0 := by
    have hsum: u 0+u 1+u 2+u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have hL68: ∀ i, D (u i) = subringIdentity D (u i)*u i := fun i => by
      unfold subringIdentity
      rw [div_mul_cancel₀ _ (hL0 i)]
    rw [w948971, w332491, w517777, w011954 D (hL0 0) (hL0 3),
      w011954 D (hL0 1) (hL0 3), w011954 D (hL0 2) (hL0 3)]
    linear_combination hD - hL68 0 - hL68 1 - hL68 2 - hL68 3 - subringIdentity D (u 3)*hsum
  have hα: finsuppStrictBound A ≠ 0 := finsuppStrictBound.ne_zero_iff.mpr hL16
  have hτ2: finsuppStrictBound (τ^2*A) = finsuppStrictBound A := by rw [map_mul, map_pow, hL3, one_pow, one_mul]
  have hB0: finsuppStrictBound B = finsuppStrictBound A := by
    rw [← hτ2]
    exact finsuppStrictBound.map_eq_of_sub_lt (by rwa [hτ2])
  have hε: ∀ i, finsuppStrictBound ((u i+u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (finsuppStrictBound.ne_zero_iff.mpr (hL0 3)))).mpr (hN i)
  have hL246: A+B+C = (u 0+u 3) / u 3*C+(u 1+u 3) / u 3*A +
      (u 2+u 3) / u 3*B := by
    field_simp [hL0 3]
    linear_combination -hrel
  have hL28: ∀ i X β, finsuppStrictBound X ≤ β → β ≠ 0 → finsuppStrictBound ((u i+u 3) / u 3*X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc finsuppStrictBound ((u i+u 3) / u 3)*finsuppStrictBound X ≤ finsuppStrictBound ((u i+u 3) / u 3)*β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have hL173: ∀ β, finsuppStrictBound A ≤ β → finsuppStrictBound C ≤ β → finsuppStrictBound (A+B+C) < β := by
    intro β w610600 w921742
    have hβ: β ≠ 0 := ne_bot_of_le_ne_bot hα w610600
    rw [hL246]
    refine lt_of_le_of_lt (finsuppStrictBound.map_add _ _) (max_lt (lt_of_le_of_lt (finsuppStrictBound.map_add _ _)
      (max_lt (hL28 0 C β w921742 hβ) (hL28 1 A β w610600 hβ))) (hL28 2 B β (hB0 ▸ w610600) hβ))
  have hL107: finsuppStrictBound C ≤ finsuppStrictBound A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hL173 (finsuppStrictBound C) hlt.le le_rfl
    have h2: finsuppStrictBound (A+B) < finsuppStrictBound C :=
      lt_of_le_of_lt (finsuppStrictBound.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3: C = (A+B+C) - (A+B) := by ring
    have h4 := lt_of_le_of_lt (finsuppStrictBound.map_sub (A+B+C) (A+B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have hL287: finsuppStrictBound (C+(1+τ^2)*A) < finsuppStrictBound A := by
    have h3: C+(1+τ^2)*A = (A+B+C) - (B - τ^2*A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (finsuppStrictBound.map_sub _ _) (max_lt (hL173 _ le_rfl hL107) hR)
  have hL10: w τ = 1 := by
    have hL57: τ ≠ 0 := by
      rintro rfl
      simp at hL3
    apply le_antisymm
    · exact w121577 (w.ne_zero_iff.mpr hL57) one_ne_zero
        (by rw [hw, S.size, hL3]) (by rw [w865378.2]; omega)
    · exact w121577 one_ne_zero (w.ne_zero_iff.mpr hL57)
        (by rw [hw, S.size, hL3]) (by rw [w865378.2]; omega)
  have hL264: w (τ+1) = 1 := by
    have hne1: τ+1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ+1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [hL10, map_one, max_self]
    · exact w121577 one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [w865378.2]; omega)
  have hL21: w 2 < 1 := by
    have h := w522949 S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq: w (1+τ^2) = 1 := by
    have h4: w ((τ+1)^2) = 1 := by rw [map_pow, hL264, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3: 1+τ^2 - (τ+1)^2 = -(2*τ) := by ring
    rw [h3, w.map_neg, map_mul, hL10, mul_one, h4]
    exact hL21
  have hM: w A ≠ 0 := w.ne_zero_iff.mpr hL16
  have hL132: w B = w A := by
    have h5: w (τ^2*A) = w A := by rw [map_mul, map_pow, hL10, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact w522949 S d hR)
  have hL66: w C = w A := by
    have h5: w (-((1+τ^2)*A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact w522949 S d hL287)
  have hΔ: ∀ i, w (subringIdentity D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact hL66.le
    · exact le_rfl
    · exact hL132.le
    · simp [subringIdentity, div_self (hL0 3)]
  have hL5: ∀ a b, w (subringIdentity D (u a / u b)) ≤ w A := by
    intro a b
    have hL283: subringIdentity D (u a / u b) = subringIdentity D (u a / u 3) - subringIdentity D (u b / u 3) := by
      rw [w011954 D (hL0 a) (hL0 b), w011954 D (hL0 a) (hL0 3),
        w011954 D (hL0 b) (hL0 3)]
      ring
    rw [hL283]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ w A^7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    rw [w535640 D w u hU hL20]
    exact pow_le_pow_left' (hL5 _ _) 7
  have hL34: ∀ k, w (toFunInvFun i u k) = w (u 3) := fun k => hL20 _
  have hnn: w A^7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [w535640 D w (toFunInvFun i u) hU hL34, w535640 D w (toFunInvFun i u) hU hL34]
    simp only [toFunInvFun, Function.comp_apply]
    rcases (by decide: ∀ j: Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2: Equiv.swap (1: Fin 4) (Fin.succ (0: Fin 3)) 2 = 2 := by decide
      have w694113: Equiv.swap (1: Fin 4) (Fin.succ (0: Fin 3)) 3 = 3 := by decide
      simp only [e2, w694113]
      exact le_max_of_le_right (pow_le_pow_left' hL132.ge 7)
    · have e2: Equiv.swap (1: Fin 4) (Fin.succ (1: Fin 3)) 2 = 1 := by decide
      have w694113: Equiv.swap (1: Fin 4) (Fin.succ (1: Fin 3)) 3 = 3 := by decide
      simp only [e2, w694113]
      exact le_max_right _ _
    · have e0: Equiv.swap (1: Fin 4) (Fin.succ (2: Fin 3)) 0 = 0 := by decide
      have e1: Equiv.swap (1: Fin 4) (Fin.succ (2: Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' hL66.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))
theorem w983658: primrecSucc (1: Γ) = 0 ∧ logLeNatAbs (1: Γ) = 0 := by
  constructor <;> simp [primrecSucc, logLeNatAbs] <;> rfl
theorem w129453 {γ γ' : Γ} (h: γ ≠ 0) (h' : γ' ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩
theorem w060672 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (τ: F) (hτ: S.finsuppStrictBound τ = 1) (hτ1: S.finsuppStrictBound (τ+1) = 1) (d: S.Dir) :
    (0 < primrecSucc (S.w d τ) → primrecSucc (S.w d (τ+1)) = 0) ∧
    (primrecSucc (S.w d τ) < 0 → primrecSucc (S.w d (τ+1)) = primrecSucc (S.w d τ)) ∧
    (primrecSucc (S.w d τ) = 0 → 0 ≤ primrecSucc (S.w d (τ+1))) := by
  obtain ⟨w802905, -⟩ := w983658
  have n0: τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1: τ+1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0: S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1: S.w d (τ+1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1: S.w d 1 = 1 := Valuation.map_one _
  have hL169: logLeNatAbs (S.w d τ) = logLeNatAbs 1 := by rw [S.size, hτ]
  have l1: logLeNatAbs (S.w d (τ+1)) = logLeNatAbs 1 := by rw [S.size, hτ1]
  have c0 := w129453 a0 one_ne_zero hL169
  have hL204 := w129453 one_ne_zero a0 hL169.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt: S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, w802905]
  · have hlt: S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (hL204.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle: S.w d (τ+1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (w129453 a1 one_ne_zero l1).1 hle
    omega
theorem w593129 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (a τ: F) (hτ: S.finsuppStrictBound τ = 1) (hτ1: S.finsuppStrictBound (τ+1) = 1) (d: S.Dir) :
    98*(primrecSucc (S.w d a)+2*min 0 (primrecSucc (S.w d τ)))+56*w882494 S τ d =
        98*primrecSucc (S.w d a)+56*primrecSucc (S.w d τ)+56*primrecSucc (S.w d (τ+1)) -
          28*max 0 (-primrecSucc (S.w d τ)) ∧
      w882494 S τ d = primrecSucc (S.w d τ)+primrecSucc (S.w d (τ+1))+3*max 0 (-primrecSucc (S.w d τ)) ∧
      0 ≤ w882494 S τ d := by
  obtain ⟨h1, h2, h3⟩ := w060672 S τ hτ hτ1 d
  simp only [w882494]
  omega
theorem w760097 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (a τ: F) (hτ: S.finsuppStrictBound τ = 1) (hτ1: S.finsuppStrictBound (τ+1) = 1) :
    (Function.support fun d => 98*(primrecSucc (S.w d a)+2*min 0 (primrecSucc (S.w d τ)))+56*w882494 S τ d).Finite ∧
    ∑ᶠ d, (98*(primrecSucc (S.w d a)+2*min 0 (primrecSucc (S.w d τ)))+56*w882494 S τ d) ≤ 0 ∧
    (∑ᶠ d, (98*(primrecSucc (S.w d a)+2*min 0 (primrecSucc (S.w d τ)))+56*w882494 S τ d) = 0 →
      ∀ d, w882494 S τ d = 0) := by
  have hT: ({d | primrecSucc (S.w d a) ≠ 0} ∪ {d | primrecSucc (S.w d τ) ≠ 0} ∪
      {d | primrecSucc (S.w d (τ+1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := w593129 S a τ hτ hτ1
  have out: ∀ d, d ∉ hT.toFinset → primrecSucc (S.w d a) = 0 ∧ primrecSucc (S.w d τ) = 0 ∧
      primrecSucc (S.w d (τ+1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub: ∀ g: S.Dir → ℤ, (∀ d, primrecSucc (S.w d a) = 0 → primrecSucc (S.w d τ) = 0 →
      primrecSucc (S.w d (τ+1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, w694113⟩ := out d hn
    exact hd (hg d e1 e2 w694113)
  have hL243: ∑ d ∈ hT.toFinset, primrecSucc (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st: ∑ d ∈ hT.toFinset, primrecSucc (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have hL116: ∑ d ∈ hT.toFinset, primrecSucc (S.w d (τ+1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ+1)
  have hm: 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf: ∑ᶠ d, (98*(primrecSucc (S.w d a)+2*min 0 (primrecSucc (S.w d τ)))+56*w882494 S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hL243, st, hL116]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk: ∑ d ∈ hT.toFinset, w882494 S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, hL116]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, w694113⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd: d ∈ hT.toFinset
    · have hs: ∑ d ∈ hT.toFinset, w882494 S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, w694113⟩ := out d hd
      have := key d
      omega
end w665436
theorem w665436: w202038 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF w285542 hL15 hO
  have hS: w665436.w192698 u S q0 q := ⟨hL, hu, hB, hF0, hF, w285542, hL15, hO⟩
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hA := w665436.w617096 hS
  obtain ⟨hP, X, hX, hn⟩ := w665436.w828276 D u S.finsuppStrictBound S.δ0 q0 hL hu h2 S.subgroupEquivIdentity hF0 hO
  have hC := w665436.w055436 D u S.finsuppStrictBound S.δ0 q0 hL hu h2 S.subgroupEquivIdentity hF0 hO
  obtain ⟨hL1, hH⟩ := w665436.w497507 S.finsuppStrictBound _ X _ _ _ _ hP hX hn hC hA
  have hτ := w665436.w589574 hS X hX hH
  obtain ⟨hfin, hsum, w579418⟩ := w665436.w760097 S (subringIdentity D (u 1 / u 3)) (X / subringIdentity D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have hL46: ∀ d, 0 ≤ w665436.w882494 S (X / subringIdentity D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have hL67: ∀ d, v739766 u S d ≤ 98*(primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) +
      2*min 0 (primrecSucc (S.w d (X / subringIdentity D (u 1 / u 3))))) +
      56*w665436.w882494 S (X / subringIdentity D (u 1 / u 3)) d := by
    intro d
    have e := w665436.w058443 hS hτ d
    have k := hL46 d
    by_cases hz: NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := w665436.w299892 hS hτ hL1 d hi
        omega
      · have := w665436.w335530 hS hτ hL1 d hi
        omega
      · have := w665436.w370480 hS hτ hL1 d hi
        omega
    · have := w665436.w476432 hS hL1 d hz
      omega
  refine ⟨⟨_, hfin, hL67, hsum⟩, fun hL291 d hz => ?_⟩
  have hL193: ∀ d, 0 ≤ 98*(primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) +
      2*min 0 (primrecSucc (S.w d (X / subringIdentity D (u 1 / u 3))))) +
      56*w665436.w882494 S (X / subringIdentity D (u 1 / u 3)) d :=
    fun d => (hL291 d) ▸ hL67 d
  have h0 := w579418 (le_antisymm hsum (finsum_nonneg hL193)) d
  obtain ⟨i, hi⟩ := hz
  have := w665436.w592763 hS hτ d i hi
  omega
end Arithmetic.LevelSeven
end
end
end
