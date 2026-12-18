import Conjectures.Goldbach.AlreadFourTerm.Geometry.DirectionalSymbols1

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
namespace SymbolDirection
theorem w582757 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {v: Fin 4 → F} (w573381: SubMatrixRelEqCases D v) (h: CondSuccCondition D (S.w d) v) :
    S.finsuppStrictBound (v 0+v 1) ≤ S.finsuppStrictBound (v 3) ∧ S.finsuppStrictBound (v 2) = S.finsuppStrictBound (v 3) ∧ S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) := by
  obtain ⟨_, hL2, hL6⟩ := h
  have hs: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hL61: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  refine ⟨w862197 S d hL61 (w573381.ne 3) hL6, ?_, ?_⟩
  · apply w043632 S d (w573381.ne 2) (w573381.ne 3)
    have e: v 2 = -(v 0+v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply w043632 S d (w573381.ne 0) (w573381.ne 1)
    have e: v 0 = (v 0+v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right hL2]
theorem w383485 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y: F} (h: S.w d x ≤ S.w d y): S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  by_cases hx: x = 0
  · simp [hx]
  by_cases hy: y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply w814957 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x)
      (S.hPrimrecSuccEqZero y)
  rw [← S.size d x, ← S.size d y]
  exact w068296 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
theorem w309861 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} (ap: IsHomogeneousSubalgebraCondition 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0: δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have hL221: δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e: δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, hL221]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm
theorem w413765 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol; ring
theorem w108145 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g g' h: F} (hg: g ≠ 0)
    (hg' : g' ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g*g') - g*δ g' - g' * δ g) / (g*g')*subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have w503105: (0: Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have hL55: (0: Γ) < w (g*g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
    div_mul_eq_mul_div, div_le_iff₀ hL55, Valuation.map_mul]
  calc w (δ (g*g') - g*δ g' - g' * δ g)*w (subringIdentity D h) ≤ w 2*(w g*w g')*w (subringIdentity D h) := by
        gcongr
    _ = _ := by ac_rfl
theorem w816900 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (h: F) :
    w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) ∧ w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
  have w503105: (0: Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := w309861 ap
  have e1: jjImpl D δ 1 h = δ 1*subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [Derivation.map_one_eq_zero]; ring
  have em: jjImpl D δ (-1) h = -(δ (-1)*subringIdentity D h / 2) := by
    unfold jjImpl symbol subringIdentity; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ w503105]
    calc w (δ 1)*w (subringIdentity D h) ≤ w 2*w (subringIdentity D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ w503105]
    calc w (δ (-1))*w (subringIdentity D h) ≤ w 2*w (subringIdentity D h) := by gcongr
      _ = _ := by ac_rfl
theorem w170521 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F) :
    subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
theorem w271570 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y: F} (hx: x ≠ 0)
    (hy: y ≠ 0): w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have hny: -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := w108145 D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (w816900 D ap h2 (-y)).2
  have a3 := w108145 D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have hL83 := (w816900 D ap h2 x).2
  rw [w170521] at a1 a2
  have e: jjImpl D δ (-x) (-y) - jjImpl D δ x y = (jjImpl D δ (-1*x) (-y) - jjImpl D δ (-1) (-y) - jjImpl D δ x
      (-y)) +
      jjImpl D δ (-1) (-y) - (jjImpl D δ (-1*y) x - jjImpl D δ (-1) x - jjImpl D δ y x) - jjImpl D δ (-1) x := by
    rw [w413765 D δ x (-y), w413765 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hL83.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)
theorem w448872 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y: F} (hx: x ≠ 0)
    (hy: y ≠ 0): w (jjImpl D δ x⁻¹ (y*x⁻¹)+jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D (y*x⁻¹)))
        := by
  have hxi: x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz: y*x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := w108145 D ap h2 hx hxi hz
  have a2 := (w816900 D ap h2 (y*x⁻¹)).1
  have a3 := w108145 D ap h2 hy hxi hx
  have hL83 := w108145 D ap h2 hx hxi hx
  have hL218 := (w816900 D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 hL83
  have hs: jjImpl D δ x x = 0 := by unfold jjImpl symbol; ring
  have e: jjImpl D δ x⁻¹ (y*x⁻¹)+jjImpl D δ x y = -(jjImpl D δ 1 (y*x⁻¹) - jjImpl D δ x (y*x⁻¹) - jjImpl D δ
      x⁻¹ (y*x⁻¹))
      + jjImpl D δ 1 (y*x⁻¹)+(jjImpl D δ (y*x⁻¹) x - jjImpl D δ y x - jjImpl D δ x⁻¹ x)
      - (jjImpl D δ 1 x - jjImpl D δ x x - jjImpl D δ x⁻¹ x)+jjImpl D δ 1 x := by
    rw [w413765 D δ x (y*x⁻¹), w413765 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (hL218.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hL83.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)
theorem w706990 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have hL87 := hφ h
  simp only [Nat.cast_ofNat] at eg hL87
  have e: jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ*D g) / g*subringIdentity D h / 2 - (S.δ d h - S.δ0 h - φ*D h) / h*subringIdentity D g /
          2 := by
    unfold jjImpl symbol subringIdentity; field_simp; ring
  have w503105: (0: Γ) < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr h2)
  have hL55: (0: Γ) < S.finsuppStrictBound g := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr hg)
  have hL197: (0: Γ) < S.finsuppStrictBound h := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
        div_mul_eq_mul_div,
      div_le_iff₀ hL55]
    calc S.finsuppStrictBound (S.δ d g - S.δ0 g - φ*D g)*S.finsuppStrictBound (subringIdentity D h) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound g*S.finsuppStrictBound (subringIdentity D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
        div_mul_eq_mul_div,
      div_le_iff₀ hL197]
    calc S.finsuppStrictBound (S.δ d h - S.δ0 h - φ*D h)*S.finsuppStrictBound (subringIdentity D g) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound h*S.finsuppStrictBound (subringIdentity D g) :=
        by gcongr
      _ = _ := by ac_rfl
theorem w676159 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0 :
        F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v)
    (hn: CondSuccCondition D (S.w d) v) (hL19: (2: F) ≠ 0) :
    S.finsuppStrictBound (prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) ≤
      S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3)^2 := by
  have hL21 := w582757 S d w573381 hn
  set b := (v 0+v 1) / v 3 with w860044
  set U := -v 1 / v 3 with hU
  have hs: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have h3 := w573381.ne 3
  have e1: -v 2 / v 3 = 1+b := by
    rw [w860044]; field_simp; linear_combination -hs
  have hL48: U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (w573381.ne 1)) h3
  have hL27: b ≠ 0 := div_ne_zero (w573381.off 0 1 (by decide)) h3
  have hL146: (1+b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (w573381.ne 2)) h3
  obtain ⟨_, hL2, hL6⟩ := hn
  have hL126: (0: Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have hL58: S.w d b ≤ 1 := by
    rw [w860044, Valuation.map_div, div_le_iff₀ hL126, one_mul]; exact hL6.le
  have hL237: S.w d (v 2) = S.w d (v 3) := by
    have e: v 2 = -(v 0+v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have hL214: S.w d (1+b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, hL237, div_self hL126.ne']
  have h1b: S.finsuppStrictBound (1+b) = 1 := by
    have hL178: S.finsuppStrictBound (v 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, hL21.2.1, div_self hL178]
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL227: S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := w383485 S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) hL227 (S.ap d) (hq d) U b U hL48 hL27
      hL48).2.2.2 hL58 hL214
  have hL35 := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d U (1+b) hL48 hL146
  rw [e1]
  set s := size D S.finsuppStrictBound S.δ0 U (1+b) with w039754
  have hL287: S.finsuppStrictBound (subringIdentity D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1+b)^2*natDegreeIdentity D (S.δ d) (q d) U (1+b) - b^2*natDegreeIdentity D (S.δ d) (q d) U b -
    b*subringIdentity D U*(subringIdentity D b - subringIdentity D U) with w902749
  have hN: S.finsuppStrictBound N ≤ S.finsuppStrictBound 2*s^2 := by
    by_cases hM: S.w d (jjImpl D (S.δ d) U (1+b)) ≤ S.w d (subringIdentity D U)
    · rw [max_eq_right hM] at hL
      have ht := w383485 S d (x := N) (y := 2*subringIdentity D U*subringIdentity D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := w383485 S d (x := N) (y := 2*jjImpl D (S.δ d) U (1+b)*subringIdentity D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj: S.finsuppStrictBound (jjImpl D (S.δ d) U (1+b)) ≤ s := by
        have e: jjImpl D (S.δ d) U (1+b) = (jjImpl D (S.δ d) U (1+b) - jjImpl D S.δ0 U (1+b))+jjImpl D
            S.δ0 U (1+b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (w706990 S d hL19 hL48 hL146).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key: prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v =
      -(natDegreeIdentity D (S.δ d) (q d) U (1+b) - natDegreeIdentity D S.δ0 q0 U (1+b))+N / (1+b)^2 := by
    have hL166: prodMemF D S.δ0 q0 v = natDegreeIdentity D S.δ0 q0 U (1+b) := by unfold prodMemF; rw [e1]
    have hL172: gam_3 D (S.δ d) (q d) v =
        (b^2*natDegreeIdentity D (S.δ d) (q d) U b+b*subringIdentity D U*(subringIdentity D b - subringIdentity D U)) / (1+b)^2 := rfl
    rw [hL166, hL172, w902749]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact hL35
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN
theorem w117120 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (τ: Perm
    (Fin 4)) :
    maxCoordinateValuation w (v ∘ τ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this
theorem w380517 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (τ: Perm (Fin 4)): maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio pp
  rw [w117120]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c: Fin 4 × Fin 4 => w (v c.1*v c.2*subringIdentity D (v c.1 / v c.2)^7) / maxCoordinateValuation w v^2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c: Fin 4 × Fin 4 => w ((v ∘ τ) c.1*(v ∘ τ) c.2*subringIdentity D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2)^7) /
        maxCoordinateValuation w v^2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this
theorem w441162 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {v: Fin 4 → F} (w573381: ∀ i, v i ≠ 0) (h0: w (v 0) = maxCoordinateValuation w v) (i j k: Fin 4)
    (hp: (∏ i, v i) = v 0*v i*v j*v k) :
    w ((∏ i, v i)^2*subringIdentity D (v i / v j)^14 / v 0^8) = pp D w v i j^2*w (v k / v 0)^2
        := by
  unfold pp
  rw [← h0, hp]
  have hL245 := w573381 0
  have e: (v 0*v i*v j*v k)^2*subringIdentity D (v i / v j)^14 / v 0^8 =
      (v i*v j*subringIdentity D (v i / v j)^7 / v 0^2)^2*(v k / v 0)^2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]
theorem w981903 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) {v: Fin 4 → F} (w573381: ∀ i, v i ≠ 0) (h0: w (v 0) = maxCoordinateValuation w v) :
    w ((∏ i, v i)^2*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^14 / v 0^8) = matrixIdentityEqToP D w δ v^2 := by
  unfold matrixIdentityEqToP
  rw [← h0]
  have hL245 := w573381 0
  have e: (∏ i, v i)^2*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^14 / v 0^8 =
      ((∏ i, v i)*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^7 / v 0^4)^2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]
theorem w818271 (hS: v652425) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (ap: IsHomogeneousSubalgebraCondition 2 w δ) (fr: BoundMaxOfFnData w δ q) {v: Fin 4 → F} (w573381: SubMatrixRelEqCases D v) (τ: Perm (Fin 4))
    (hz: pairedWronskianRatio D w (v ∘ τ) < maxWronskianRatio D w v): dEqAdd D w δ v = maxNonnegative_2 D w δ (v ∘ τ) := by
  rw [← (hS K F D v w573381 w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (w767378 w573381 τ) w δ q h2 ap fr).2.2 (by rwa [w380517])
theorem w229017 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (t: Fin 4 → F) (hn: ¬ CondSuccCondition D w t) (h0: w (t 0) = maxCoordinateValuation w t) :
    maxNonnegative D w δ t = matrixIdentityEqToP D w δ t := by
  unfold maxNonnegative; rw [if_neg hn, if_pos h0]
theorem w647021 {F: Type} [Field F] (w: Valuation F Γ) (t: Fin 4 → F) (e: Γ)
    (hL2: w (t 0+t 1) = maxCoordinateValuation w t) (hL7: smallerPairValuationRatio w t = 1) (hA: maxCoordinateValuation w t ≠ 0) :
    ((w (t 0+t 1) / maxCoordinateValuation w t)^7*e^2 / smallerPairValuationRatio w t^5)^7 = e^14 := by
  rw [hL2, div_self hA, hL7]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]
theorem w584057 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (t: Fin 4 → F) :
    maxNonnegative D w δ t^14 ≤ maxNonnegative_2 D w δ t ∧ (w (t 0+t 1) = maxCoordinateValuation w t → smallerPairValuationRatio w t = 1 → maxCoordinateValuation w t ≠ 0 →
      maxWronskianRatio D w t^14 ≤ maxNonnegative_2 D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun hL2 hL7 hA => ?_⟩
  unfold maxNonnegative_2
  rw [w647021 w t _ hL2 hL7 hA]
  exact le_max_of_le_left (le_max_right _ _)
theorem w943388 {y e: Γ} (h: y ≤ e^2): y^7 ≤ e^14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])
theorem w155061 {F: Type} [Field F] (w: Valuation F Γ) (P a: F) {z z' : F}
    (h: w z ≤ w z'): w (P^2*z^14 / a^8) ≤ w (P^2*z' ^ 14 / a^8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'
end SymbolDirection
end Arithmetic.LevelSeven
end
end

/- P.M75425 · DirectionalValuations.SwapApplyDefSymbol -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace SymbolDirection
theorem w079383 (hS: v652425) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (ap: IsHomogeneousSubalgebraCondition 2 w δ) (fr: BoundMaxOfFnData w δ q) {v: Fin 4 → F} (w573381: SubMatrixRelEqCases D v) (hL19: (2: F) ≠ 0)
    (h0: w (v 0) = maxCoordinateValuation w v) (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3))
    (hb: w (v 0+v 1) ≤ w (v 3)) (hL8: ∀ i, ¬ CondSuccCondition D w (toFunInvFun i v)) :
    w ((∏ i, v i)^2*subringIdentity D (v 1 / v 3)^14 / v 0^8)^7 ≤ dEqAdd D w δ v ∧
    w ((∏ i, v i)^2*subringIdentity D (v 2 / v 3)^14 / v 0^8)^7 ≤ dEqAdd D w δ v ∧
    w ((∏ i, v i)^2*jjImpl D δ (v 1 / v 3) (v 2 / v 3)^14 / v 0^8)^7 ≤ dEqAdd D w δ v := by
  have hL0 := w573381.ne
  have hL100: (∏ i, v i) = v 0*v 1*v 2*v 3 := Fin.prod_univ_four _
  have hL154 := w441162 D w hL0 h0 1 3 2 (by rw [hL100]; ring)
  have hL219 := w441162 D w hL0 h0 2 3 1 (by rw [hL100]; ring)
  have hL179 := w441162 D w hL0 h0 2 1 3 (by rw [hL100]; ring)
  have hL101 := w981903 D w δ hL0 h0
  have hL42: w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (hL0 0)
  have hle: ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr: ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hL42), one_mul]; exact hle i
  have hr1: w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← hL2, div_self hL42]
  have hpp: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hL66: pp D w v 1 3^2*w (v 2 / v 0)^2 ≤ maxWronskianRatio D w v^2 := by
    calc pp D w v 1 3^2*w (v 2 / v 0)^2 ≤ maxWronskianRatio D w v^2*1^2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have hL99: pp D w v 2 3^2*w (v 1 / v 0)^2 ≤ maxWronskianRatio D w v^2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have hL248: pp D w v 2 1^2*w (v 3 / v 0)^2 ≤ maxWronskianRatio D w v^2 := by
    calc pp D w v 2 1^2*w (v 3 / v 0)^2 ≤ maxWronskianRatio D w v^2*1^2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]
  have hL69: ∀ t: Fin 4 → F, (matrixIdentityEqToP D w δ t^2)^7 = matrixIdentityEqToP D w δ t^14 := fun t => by rw [←
      pow_mul]
  have hL205: w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ: w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (hL0 3) (hL0 0))
  rw [hL154, hL219]
  by_cases hz: NonnegativeMaxNonnegativeCondition D w v
  swap
  · have hR: dEqAdd D w δ v =
        max (maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k))^14 := by
      unfold dEqAdd; rw [dif_neg hz]
    rw [hR, hL101, hL69]
    have hjk: matrixIdentityEqToP D w δ v ≤ Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨w943388 (hL66.trans ?_), w943388 (hL99.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht: toFunInvFun 0 v = v := by funext j; simp [toFunInvFun]
    change pairedWronskianRatio D w (toFunInvFun 0 v) < maxWronskianRatio D w v at hi
    rw [ht] at hi
    have hL30 := hL8 0
    rw [ht] at hL30
    rw [(hS K F D v w573381 w δ q h2 ap fr).2.2 hi, hL101, hL69]
    have he: w (v 0+v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => hL30 ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans hL2.le), hlt⟩)
    have hL7: smallerPairValuationRatio w v = w (v 3 / v 0) := by
      unfold smallerPairValuationRatio
      rw [← hL2, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have hL263: (w (v 3 / v 0)^2*maxWronskianRatio D w v^2)^7 ≤ maxNonnegative_2 D w δ v := by
      calc (w (v 3 / v 0)^2*maxWronskianRatio D w v^2)^7 =
            ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7 := by
            rw [he, hL7, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ maxNonnegative_2 D w δ v := by unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans hL263, ?_, ?_⟩
    · rw [hL205, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _: _ ≤ maxNonnegative_2 D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (w584057 D w δ v).1
      rwa [w229017 D w δ v hL30 h0] at h
  ·
    change pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v at hi
    have hR := w818271 hS D w δ q h2 ap fr w573381 (Equiv.swap 1 (Fin.succ 1)) hi
    change dEqAdd D w δ v = maxNonnegative_2 D w δ (toFunInvFun 1 v) at hR
    have hnt := hL8 1
    set t := toFunInvFun 1 v with w709570
    have t0: t 0 = v 0 := by simp [w709570, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have t1: t 1 = v 2 := by simp [w709570, toFunInvFun]
    have t2: t 2 = v 1 := by simp [w709570, toFunInvFun]
    have w823203: t 3 = v 3 := by simp [w709570, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hnA: maxCoordinateValuation w t = maxCoordinateValuation w v := w117120 w v _
    have hL59: maxWronskianRatio D w t = maxWronskianRatio D w v := w380517 D w v _
    have hL107: pairedWronskianRatio D w t < maxWronskianRatio D w t := by rw [hL59]; exact hi
    have he: w (t 0+t 1) = maxCoordinateValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hL107, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, w823203, ← h23, heq]; exact hc
    have hL7: smallerPairValuationRatio w t = 1 := by
      unfold smallerPairValuationRatio
      rw [t0, t1, t2, w823203, hnA, ← h0, ← hL2, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self hL42]
    have hT := (w584057 D w δ t).2 he hL7 (by rw [hnA, ← h0]; exact hL42)
    rw [hL59] at hT
    have hL96: (∏ i, t i) = ∏ i, v i := by
      simp only [w709570, toFunInvFun, Function.comp]; exact Equiv.prod_comp _ v
    have hjk: matrixIdentityEqToP D w δ t = matrixIdentityEqToP D w δ v := by
      unfold matrixIdentityEqToP
      rw [hnA, hL96, t1, t2, w823203, w413765 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (w584057 D w δ t).1
    rw [w229017 D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, hL101, hL69]
    exact ⟨(w943388 hL66).trans hT, (w943388 hL99).trans hT, hjs⟩
  ·
    change pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v at hi
    have hR := w818271 hS D w δ q h2 ap fr w573381 (Equiv.swap 1 (Fin.succ 2)) hi
    change dEqAdd D w δ v = maxNonnegative_2 D w δ (toFunInvFun 2 v) at hR
    have hnt := hL8 2
    set t := toFunInvFun 2 v with w709570
    have t0: t 0 = v 0 := by simp [w709570, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have t1: t 1 = v 3 := by simp [w709570, toFunInvFun]
    have t2: t 2 = v 2 := by simp [w709570, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have w823203: t 3 = v 1 := by simp [w709570, toFunInvFun]
    have hnA: maxCoordinateValuation w t = maxCoordinateValuation w v := w117120 w v _
    have hL59: maxWronskianRatio D w t = maxWronskianRatio D w v := w380517 D w v _
    have hL107: pairedWronskianRatio D w t < maxWronskianRatio D w t := by rw [hL59]; exact hi
    have he: w (t 0+t 1) = maxCoordinateValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hL107, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, w823203, ← hL2]; exact hc
    have hL7: smallerPairValuationRatio w t = 1 := by
      unfold smallerPairValuationRatio
      rw [t0, t1, t2, w823203, hnA, ← h0, ← hL2, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self hL42]
    have hT := (w584057 D w δ t).2 he hL7 (by rw [hnA, ← h0]; exact hL42)
    rw [hL59] at hT
    have hL96: (∏ i, t i) = ∏ i, v i := by
      simp only [w709570, toFunInvFun, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (w584057 D w δ t).1
    rw [w229017 D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have hL121 := w981903 D w δ (v := t)
      (fun i => by simp only [w709570, toFunInvFun, Function.comp]; exact hL0 _)
      (by rw [t0, hnA, h0])
    rw [hL96, t0, t1, t2, w823203] at hL121
    have hx: v 1 / v 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
    have hy: v 2 / v 3 ≠ 0 := div_ne_zero (hL0 2) (hL0 3)
    have hinv := w448872 D ap hL19 hx hy
    have e1: (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2: v 2 / v 3*(v 3 / v 1) = v 2 / v 1 := by
      have := hL0 3; field_simp
    rw [e1, e2] at hinv
    have hL171: w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (jjImpl D δ (v 3 / v 1) (v 2 / v 1))) (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v
            1)))) := by
      have e: jjImpl D δ (v 1 / v 3) (v 2 / v 3) =
          (jjImpl D δ (v 3 / v 1) (v 2 / v 1)+jjImpl D δ (v 1 / v 3) (v 2 / v 3)) - jjImpl D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(w943388 hL66).trans hT, (w943388 hL99).trans hT, ?_⟩
    rcases le_max_iff.mp hL171 with h | h
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [hL121, hL69]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [hL154]; exact (w943388 hL66).trans hT
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [hL179]; exact (w943388 hL248).trans hT
theorem w766043 {F: Type} [Field F] (w: Valuation F Γ) {X z P a: F} (ha: a ≠ 0)
    (h: w X ≤ w 2*w z^2) :
    w (P^2*(X / a)^7 / a) ≤ w 2^7*w (P^2*z^14 / a^8) := by
  have e: P^2*(X / a)^7 / a = P^2*X^7 / a^8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P^2*w X^7 / w a^8 ≤ w P^2*(w 2*w z^2)^7 / w a^8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2^7*(w P^2*w z^14 / w a^8) := by
        rw [mul_pow, ← pow_mul, show 2*7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]
theorem w287618 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: CondSuccCondition D (S.w d) (u ∘ σ)) (hL12: ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) (hL8: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ))))
    (hL4: S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have w573381 := w767378 hu σ
  have hL19: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL21 := w582757 S d w573381 h1
  have hL201 := w676159 hA D u hu S q0 q hB hL1 hq d (u ∘ σ) w573381 h1 hL19
  have hL58 := w079383 hS D S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 w573381 hL19 hL4 hL21.2.2 hL21.2.1
      hL21.1 hL8
  have hL13: dEqAdd D S.finsuppStrictBound S.δ0 u = dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2.1 σ).symm
  set v := u ∘ σ with w826706
  have hL0 := w573381.ne
  have hx: v 1 / v 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hy: v 2 / v 3 ≠ 0 := div_ne_zero (hL0 2) (hL0 3)
  have hL26: size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, w170521, w170521]
    refine max_le ?_ (le_max_right _ _)
    have hj := w271570 D S.subgroupEquivIdentity hL19 hx hy
    have e: jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.finsuppStrictBound.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu: (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0: u 0 = v 0 := by rw [w826706, Function.comp, hσ]
  have hfin: ∀ z: F, size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.finsuppStrictBound z →
      S.finsuppStrictBound ((∏ i, v i)^2*z^14 / v 0^8)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v →
      isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 v / v 0) - (gam_3 D (S.δ d) (q d) v / v 0)) ≤
        S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
    intro z hz hG
    unfold isUnitIffEval
    rw [hpu, hu0, ← sub_div, hL13]
    have hX: S.finsuppStrictBound (prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound z^2 :=
      hL201.trans (by gcongr)
    calc S.finsuppStrictBound ((∏ i, v i)^2*((prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) / v 0)^7 / v 0)^7
        ≤ (S.finsuppStrictBound 2^7*S.finsuppStrictBound ((∏ i, v i)^2*z^14 / v 0^8))^7 :=
          pow_le_pow_left' (w766043 S.finsuppStrictBound (hL0 0) hX) 7
      _ = S.finsuppStrictBound 2^49*S.finsuppStrictBound ((∏ i, v i)^2*z^14 / v 0^8)^7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 v := by gcongr
  rcases le_max_iff.mp hL26 with h | h
  · exact hfin _ h hL58.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h hL58.1
  · exact hfin _ h hL58.2.1
namespace w937597
def w209888 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ q: F → F) (v: Fin 4 → F): F :=
  v 0*prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2^2+subringIdentity D (v 1 / v 3)*gam D v / v 2
def P {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F)
    (v: Fin 4 → F): Γ :=
  max (w (subringIdentity D (v 1 / v 3))*max (w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))))
    (w (v 0) / w (v 3)*max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1))) (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))))^2)
def B {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F)
    (v: Fin 4 → F): Γ :=
  max (max (w (subringIdentity D (v 1 / v 3))*w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))*w (subringIdentity D (v 2 / v 3))))
    (max (w (v 0) / w (v 3)*max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))^2) (w (v 3*w209888 D δ q v)))
def v357555 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ q: F → F) (v: Fin 4 → F): F :=
  natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) - 2*subringIdentity D (-v 1 / v 3)^2 - natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0+v 1) / v 1)
def e2 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ q: F → F) (v: Fin 4 → F): F :=
  (1 + -(v 0+v 1) / v 1)^2*natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0+v 1) / v 1) -
    (-(v 0+v 1) / v 1)^2*natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0+v 1) / v 1) -
    -(v 0+v 1) / v 1*subringIdentity D (-v 1 / v 3)*(subringIdentity D (-(v 0+v 1) / v 1) - subringIdentity D (-v 1 / v 3))
def w694113 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ q: F → F) (v: Fin 4 → F): F :=
  natDegreeIdentity D δ q (-v 1 / v 3) ((v 0+v 1) / v 3) - natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0+v 1) / v 1) - subringIdentity D (-v 1 / v 3)^2
def v044035 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (v: Fin 4 → F): F :=
  2*subringIdentity D (v 1 / v 3)*(-v 1 / v 3*subringIdentity D (v 1 / v 3) - (1+(v 0+v 1) / v 3)*subringIdentity D (v 0 / v 1))
theorem w332367 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F}
    (hu: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w663377 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (E: F): isUnitIffEval w (u ∘ σ) E = isUnitIffEval w u E := by
  unfold isUnitIffEval
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]
theorem w385092 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (hs: ∑ i, v i = 0)
    (h3: v 3 ≠ 0) (h23: w (v 2) = w (v 3)): w (1+(v 0+v 1) / v 3) = 1 := by
  have hs' : v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e: 1+(v 0+v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3
theorem w974259 {F: Type} [Field F] (w: Valuation F Γ) (X Y c: F) (hc: c ≠ 0)
    (hX: w X ≤ w c): w (X*Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr
theorem w089328 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0: δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1: w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e: δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this
theorem w152822 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
    (δ: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) :
    (∀ g h: F, g ≠ 0 → h ≠ 0 → w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ g g' h: F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ g h: F, g ≠ 0 → 1+g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1+g)*jjImpl D δ (1+g) h - g*jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ g h: F, jjImpl D δ g h = -jjImpl D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := w089328 w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases hL34: (2: F) = 0
    · simp [jjImpl, hL34]
    have e: jjImpl D δ (-g) h - jjImpl D δ g h = -(δ (-g)+δ g)*subringIdentity D h / (2*g) := by
      unfold jjImpl symbol subringIdentity
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ (mul_ne_zero hL34 hg) ?_
    have e2: -(δ (-g)+δ g) = -((δ (-1*g) - -1*δ g - g*δ (-1))+g*δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases hL34: (2: F) = 0
    · simp [jjImpl, hL34]
    have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
        (δ (g*g') - g*δ g' - g' * δ g)*subringIdentity D h / (2*g*g') := by
      unfold jjImpl symbol subringIdentity
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ (mul_ne_zero (mul_ne_zero hL34 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh hL55
    by_cases hL34: (2: F) = 0
    · simp [jjImpl, hL34]
    have e: (1+g)*jjImpl D δ (1+g) h - g*jjImpl D δ g h = (δ (1+g) - δ g)*subringIdentity D h / 2 := by
      unfold jjImpl symbol subringIdentity
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ hL34 ?_
    have e2: δ (1+g) - δ g = (δ (1+g) - δ 1 - δ g)+δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left hL55, mul_one] at this
    exact this
  · intro g h
    unfold jjImpl symbol
    ring
theorem w083253 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b) (hL209: primrecSucc a = 0)
    (hL274: primrecSucc b = 0): a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl hL209 hL274
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)
theorem w670899 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
    (d: S.Dir) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0) (h1: CondSuccCondition D (S.w d) v): S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) := by
  unfold CondSuccCondition at h1
  have hd: S.w d (v 0) = S.w d (v 1) := by
    by_contra hL0
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) hL0] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply w083253
  · exact (Valuation.ne_zero_iff _).2 (w573381 0)
  · exact (Valuation.ne_zero_iff _).2 (w573381 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.hPrimrecSuccEqZero _
  · exact S.hPrimrecSuccEqZero _
theorem w788174 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w887123 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ q: F → F)
    (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) :
    v 3*(w209888 D δ q v - gam_3 D δ q v / v 0)*(1+(v 0+v 1) / v 3)^2 =
      v044035 D v + -v 0 / v 1*(-v 1 / v 3)*v357555 D δ q v + -v 1 / v 3*e2 D δ q v / (-v 0 / v 1) -
        (-(v 0+v 1) / v 1)^2*(-v 1 / v 3)*w694113 D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, hL0, hoff, -⟩ := w573381
  have h0 := hL0 0
  have h1 := hL0 1
  have h2 := hL0 2
  have h3 := hL0 3
  have hL2: v 0+v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs: v 2 = -(v 0+v 1+v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold w209888 prodMemF gam_3 gam v357555 e2 w694113 v044035
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide: (1: Fin 4) ≠ 0) (by decide: (1: Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide: (3: Fin 4) ≠ 0) (by decide: (3: Fin 4) ≠ 2)]
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0+v 1) / v 1) = f2
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0+v 1) / v 1) = w207706
  generalize natDegreeIdentity D δ q (-v 1 / v 3) ((v 0+v 1) / v 3) = w816711
  rw [w788174 D h1 h3, w788174 D (neg_ne_zero.2 h1) h3,
    w788174 D h0 h1, w788174 D h2 h3, w788174 D hL2 h3,
    w788174 D (neg_ne_zero.2 hL2) h1]
  have hL281: v 0+v 1+v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc: c+(a+b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring
theorem w930814 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w761318 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  simp [subringIdentity, neg_div_neg_eq]
theorem w081913 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g g' : F) (hg: g ≠ 0) (hg' : g' ≠ 0): subringIdentity D (g*g') = subringIdentity D g+subringIdentity D g' := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w151964 {F: Type} [Field F] (w: Valuation F Γ) (a b c d: F) (m: Γ)
    (ha: w a ≤ m) (hb: w b ≤ m) (hc: w c ≤ m) (hd: w d ≤ m): w (a+b+c+d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)
theorem w397353 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (U: F) (hU: U ≠ 0): w (jjImpl D δ (-1) U) ≤ w (subringIdentity D U) := by
  have hL14 := (w152822 D w δ h2 hap).1 1 U one_ne_zero hU
  have e: jjImpl D δ 1 U = δ 1 / 2*subringIdentity D U := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_one_eq_zero]
    ring
  have h1: w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3: w (jjImpl D δ 1 U) ≤ w (subringIdentity D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2*w (subringIdentity D U) ≤ 1*w (subringIdentity D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (subringIdentity D U) := one_mul _
  calc w (jjImpl D δ (-1) U) = w ((jjImpl D δ (-1) U - jjImpl D δ 1 U)+jjImpl D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (subringIdentity D U) := max_le hL14 h3
theorem w701492 (hL: v602443) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) :
    w (-v 0 / v 1*(-v 1 / v 3)*v357555 D δ q v) ≤ w 2*P D w δ v := by
  have hl := hL K F D v w573381 w δ q h2 hap hq
  have hL14 := w152822 D w δ h2 hap
  have h0 := w573381.ne 0
  have h1 := w573381.ne 1
  have h3 := w573381.ne 3
  have hU: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA: -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU: -v 0 / v 1*(-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA: 1 + -(v 0+v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB: -v 0 / v 3 = -1*(-v 0 / v 1*(-v 1 / v 3)) := by
    field_simp
  have hcU: subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by
    rw [neg_div, w761318]
  have hL267: subringIdentity D (-v 0 / v 1) = subringIdentity D (v 0 / v 1) := by
    rw [neg_div, w761318]
  obtain ⟨M, hM⟩ : ∃ M: Γ, M = max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := ⟨_, rfl⟩
  have hL18: w (subringIdentity D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have hL106: w (subringIdentity D (-v 0 / v 1)) ≤ M := by
    rw [hL267, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have hL211: w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hL123: w (jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := hL14.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := hL14.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (jjImpl D δ (-v 0 / v 1) (v 1 / v 3) - jjImpl D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (jjImpl D δ (-v 1 / v 3) (-v 0 / v 1) - jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans hL106
    rw [hL14.2.2.2, Valuation.map_neg]
    calc w (jjImpl D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((jjImpl D δ (-v 1 / v 3) (-v 0 / v 1) - jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) +
            jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [hL14.2.2.2, Valuation.map_neg]
        calc w (jjImpl D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((jjImpl D δ (-v 0 / v 1) (v 1 / v 3) - jjImpl D δ (v 0 / v 1) (v 1 / v 3)) +
                jjImpl D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [hL14.2.2.2, Valuation.map_neg]
            exact hL211
  have hom1: subringIdentity D (-1: F) = 0 := by simp [subringIdentity]
  have hL77: jjImpl D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [jjImpl, symbol]
  have hs1: size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((w397353 D w δ h2 hap _ hU).trans hL18) (max_le zero_le hL18)
  have hL135: size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le hL123 (max_le hL106 hL18)
  have hL64: size D w δ (-v 0 / v 1*(-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := hL14.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [hL77, sub_zero] at t
    refine max_le ?_ (max_le ?_ hL18)
    · calc w (jjImpl D δ (-v 0 / v 1*(-v 1 / v 3)) (-v 1 / v 3))
          = w ((jjImpl D δ (-v 0 / v 1*(-v 1 / v 3)) (-v 1 / v 3) -
                jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) +
              jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans hL18) hL123
    · rw [w081913 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le hL106 hL18)
  have hL37: size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hL77, map_zero]
    exact max_le zero_le (max_le hL18 hL18)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1*(-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have hL173 := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have hL155 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono: ∀ a: Γ, a ≤ M → w 2*a^2 ≤ w 2*M^2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1: v357555 D δ q v =
      (natDegreeIdentity D δ q (-1*(-v 0 / v 1*(-v 1 / v 3))) (-v 1 / v 3) - natDegreeIdentity D δ q (-1) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 0 / v 1*(-v 1 / v 3)) (-v 1 / v 3)) +
        (natDegreeIdentity D δ q (-v 0 / v 1*(-v 1 / v 3)) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 0 / v 1) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (natDegreeIdentity D δ q (-1) (-v 1 / v 3) - subringIdentity D (-v 1 / v 3)^2) +
        (natDegreeIdentity D δ q (-v 1 / v 3) (-v 1 / v 3) - subringIdentity D (-v 1 / v 3)^2) := by
    unfold v357555
    rw [eA, eB, w930814 D δ q (-v 1 / v 3) (-1*(-v 0 / v 1*(-v 1 / v 3))),
      w930814 D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he: w (v357555 D δ q v) ≤ w 2*M^2 := by
    rw [he1]
    exact w151964 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 hL64)))
      (hL173.trans (mono _ (max_le hL135 hL37))) (hL155.1.trans (mono _ hL18)) (hL155.2.1.trans (mono _ hL18))
  have hρ: w (-v 0 / v 1*(-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, hL2,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1*(-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3)*w (v357555 D δ q v) ≤ w (v 0) / w (v 3)*(w 2*M^2) :=
        mul_le_mul_right he _
    _ = w 2*(w (v 0) / w (v 3)*M^2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _
theorem w933466 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  simp [subringIdentity, neg_div_neg_eq]
theorem w514372 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) (hg: g ≠ 0)
    (hh: h ≠ 0) :
    w (jjImpl D δ (-g) (-h)) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  obtain ⟨hJs, -, -, w112085⟩ := w152822 D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [w933466] at e1
  have hsplit: jjImpl D δ (-g) (-h) = (jjImpl D δ (-g) (-h) - jjImpl D δ g (-h))
      + (-(jjImpl D δ (-h) g - jjImpl D δ h g))+jjImpl D δ g h := by
    linear_combination w112085 g (-h) - w112085 g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))
theorem w490011 (hL: v602443) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) :
    w (v044035 D v) ≤ w 2*P D w δ v ∧ w (-v 1 / v 3*e2 D δ q v / (-v 0 / v 1)) ≤ w 2*P D w δ v := by
  have hL0 := w573381.ne
  have hv1: v 1 ≠ 0 := hL0 1
  have hL12: v 1 / v 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL4: v 0 / v 1 ≠ 0 := div_ne_zero (hL0 0) (hL0 1)
  have hw1: w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 1)
  have hU: w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← hL2]
  have hA1: w (v 0 / v 1) = 1 := by rw [map_div₀, hL2, div_self hw1]
  have hA: w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := w385092 w v w573381.eq (hL0 3) h23
  have hL153: P D w δ v = max (w (subringIdentity D (v 1 / v 3)) *
      max (w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))))
      (w (v 0) / w (v 3)*max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))))^2) := rfl
  constructor
  · unfold v044035
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx: w (-v 1 / v 3*subringIdentity D (v 1 / v 3)) = w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy: w ((1+(v 0+v 1) / v 3)*subringIdentity D (v 0 / v 1)) = w (subringIdentity D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub: w (-v 1 / v 3*subringIdentity D (v 1 / v 3) - (1+(v 0+v 1) / v 3)*subringIdentity D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [hL153]
    exact le_max_left _ _
  · have hg: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hL0 1)) (hL0 3)
    have hh: -(v 0+v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (w573381.off 0 1 (by decide))) (hL0 1)
    have hL133: 1 + -(v 0+v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have hL165: w (-(v 0+v 1) / v 1) ≤ 1 := by
      rw [show -(v 0+v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v w573381 w δ q h2 hap hq (-v 1 / v 3) (-(v 0+v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 hL165 (by rw [hL133, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2*max (w (jjImpl D δ (-v 1 / v 3) (1 + -(v 0+v 1) / v 1)))
        (w (subringIdentity D (-v 1 / v 3)))*w (subringIdentity D (-v 1 / v 3)) := hS
    rw [hL133, neg_div, w933466] at hS'
    have hL14 := w514372 D w δ h2 hap (v 1 / v 3) (v 0 / v 1) hL12 hL4
    have hL177: w (-v 1 / v 3*e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3)*w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1: max (w (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (subringIdentity D (v 1 / v 3))) ≤
        max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) :=
      max_le (hL14.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2: w (subringIdentity D (v 1 / v 3)) ≤
        max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [hL177, hL153]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl
theorem w262719 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w142789 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w955105 {F: Type} [Field F] (w: Valuation F Γ) (a b: F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b
theorem w372321 (a b c X: Γ) (hb: a*b ≤ X) (hc: a*c ≤ X) :
    a*max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption
theorem w971631 (hL: v602443) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v)
    (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (g U: F) (hg: g ≠ 0) (hU: U ≠ 0) :
    w (natDegreeIdentity D δ q U (g*U) - natDegreeIdentity D δ q U g - subringIdentity D U^2) ≤
      w 2*max (size D w δ g U) (w (subringIdentity D U))^2 := by
  obtain ⟨c1, -, hL29, -⟩ := hL K F D v w573381 w δ q h2 hap hq g U U hg hU hU
  have hL77: size D w δ U U = w (subringIdentity D U) := by
    simp only [size, jjImpl, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [hL77] at c1
  have e: natDegreeIdentity D δ q U (g*U) - natDegreeIdentity D δ q U g - subringIdentity D U^2 =
      (natDegreeIdentity D δ q (g*U) U - natDegreeIdentity D δ q g U - natDegreeIdentity D δ q U U) +
        (natDegreeIdentity D δ q U U - subringIdentity D U^2) := by
    rw [w262719 D δ q U (g*U), w262719 D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (hL29.trans ?_))
  gcongr
  exact le_max_right _ _
theorem w357243 (hL: v602443) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) :
    w ((-(v 0+v 1) / v 1)^2*(-v 1 / v 3)*w694113 D δ q v / (-v 0 / v 1)) ≤ w 2*P D w δ v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have hL36 := w573381.ne 3
  have hL39: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  obtain ⟨hL11, -, w710860, w507425⟩ := w152822 D w δ h2 hap
  have hb: (v 0+v 1) / v 3 = (-(v 0+v 1) / v 1)*(-v 1 / v 3) := by
    field_simp
  have hA1: 1 + -(v 0+v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have hL124: -(v 0+v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have hL114: -(v 0+v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hL39) n1
  have maxCoordinateValuation: -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have hL142: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) hL36
  have hL118: v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hL63: v 1 / v 3 ≠ 0 := div_ne_zero n1 hL36
  have hL194: w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have hL73: w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hL2, div_self hL194]
  have hL232: w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, hL2]
  have w132972: w (-(v 0+v 1) / v 1) ≤ 1 := by
    rw [hL124]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [hL73, map_one, max_self]
  have hL160: subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by
    rw [neg_div, w142789]
  have hL264: subringIdentity D (-v 0 / v 1) = subringIdentity D (v 0 / v 1) := by
    rw [neg_div, w142789]
  have hL271: w (jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    rw [w507425, Valuation.map_neg, neg_div, neg_div]
    have a1 := hL11 (v 1 / v 3) (-(v 0 / v 1)) hL63 (neg_ne_zero.2 hL118)
    have a2 := hL11 (v 0 / v 1) (v 1 / v 3) hL118 hL63
    rw [w142789] at a1
    have w747348: w (jjImpl D δ (v 1 / v 3) (-(v 0 / v 1))) = w (jjImpl D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [w507425, Valuation.map_neg]
    have hL222: w (jjImpl D δ (v 0 / v 1) (v 1 / v 3)) = w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [w507425, Valuation.map_neg]
    refine (w955105 w _ (jjImpl D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [w747348]
      refine (w955105 w _ (jjImpl D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [hL222]
        exact le_max_left _ _
  have hL139: w (-(v 0+v 1) / v 1)*w (subringIdentity D (-v 1 / v 3)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    rw [hL160]
    exact (mul_le_of_le_one_left' w132972).trans (le_max_of_le_right (le_max_right _ _))
  have hL184: w (-(v 0+v 1) / v 1)*w (subringIdentity D (-(v 0+v 1) / v 1)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    have e: -(v 0+v 1) / v 1*subringIdentity D (-(v 0+v 1) / v 1) = -v 0 / v 1*subringIdentity D (-v 0 / v 1) := by
      unfold subringIdentity
      rw [mul_div_cancel₀ _ hL114, mul_div_cancel₀ _ maxCoordinateValuation, hL124, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, hL73, one_mul, hL264]
    exact le_max_of_le_right (le_max_left _ _)
  have hL241: w (-(v 0+v 1) / v 1)*w (jjImpl D δ (-(v 0+v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    have t := w710860 (-(v 0+v 1) / v 1) (-v 1 / v 3) hL114 (by rw [hA1]; exact maxCoordinateValuation) hL142 w132972
    rw [hA1, hL160] at t
    rw [← map_mul]
    refine (w955105 w _ (-v 0 / v 1*jjImpl D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, hL73, one_mul]
      exact hL271
  have hL285: w (-(v 0+v 1) / v 1)*max (size D w δ (-(v 0+v 1) / v 1) (-v 1 / v 3))
      (w (subringIdentity D (-v 1 / v 3))) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    refine w372321 _ _ _ _ ?_ hL139
    exact w372321 _ _ _ _ hL241 (w372321 _ _ _ _ hL184 hL139)
  have E := w971631 hL D v w573381 w δ q h2 hap hq _ _ hL114 hL142
  unfold w694113
  rw [hb, map_div₀, hL73, div_one, map_mul, map_mul, map_pow, hL232]
  calc w (-(v 0+v 1) / v 1)^2*(w (v 0) / w (v 3)) *
        w (natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0+v 1) / v 1*(-v 1 / v 3)) -
          natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0+v 1) / v 1) - subringIdentity D (-v 1 / v 3)^2)
      ≤ w (-(v 0+v 1) / v 1)^2*(w (v 0) / w (v 3)) *
        (w 2*max (size D w δ (-(v 0+v 1) / v 1) (-v 1 / v 3)) (w (subringIdentity D (-v 1 / v 3)))^2) := by
        gcongr
    _ = w 2*(w (v 0) / w (v 3)*(w (-(v 0+v 1) / v 1) *
        max (size D w δ (-(v 0+v 1) / v 1) (-v 1 / v 3)) (w (subringIdentity D (-v 1 / v 3))))^2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2*(w (v 0) / w (v 3)*max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))))^2) := by
        gcongr
    _ ≤ w 2*P D w δ v := by
        gcongr
        exact le_max_right _ _
theorem w204203 {F: Type} [Field F] (w: Valuation F Γ) (a c: F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this
theorem w773253 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  simp only [subringIdentity, map_neg, neg_div_neg_eq]
theorem w876415 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g g' : F) (hg: g ≠ 0) (hg' : g' ≠ 0): subringIdentity D (g*g') = subringIdentity D g+subringIdentity D g' := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
theorem w238287 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g: F) (h4: ∀ g h: F, jjImpl D δ g h = -jjImpl D δ h g): jjImpl D δ g g = 0 := by
  by_cases h: (2: F) = 0
  · simp [jjImpl, h]
  · have e := h4 g g
    have: 2*jjImpl D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h
theorem w795508 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (x y: F) (hx: x ≠ 0)
    (hy: y ≠ 0) (hy1: -y - 1 ≠ 0) (hwy: w y = 1) :
    w (-y - 1)*size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (jjImpl D δ x y)) (max (w (subringIdentity D y)) (w (subringIdentity D x))) := by
  obtain ⟨hL11, w153466, w710860, w507425⟩ := w152822 D w δ h2 hap
  have hU: -x ≠ 0 := neg_ne_zero.2 hx
  have hA: -y ≠ 0 := neg_ne_zero.2 hy
  have hL138: w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D y)) (w (subringIdentity D x))) with hM
  have hL10: w (subringIdentity D (-x)) ≤ M := by
    rw [w773253]; exact le_max_of_le_right (le_max_right _ _)
  have w929975: w (subringIdentity D (-y)) ≤ M := by
    rw [w773253]; exact le_max_of_le_right (le_max_left _ _)
  have hcU: w (-y - 1)*w (subringIdentity D (-x)) ≤ M := (mul_le_of_le_one_left' hL138).trans hL10
  have w721339: w (jjImpl D δ (-y) (-x)) ≤ M := by
    have e1: jjImpl D δ (-y) (-x) = -jjImpl D δ (-x) (-y) := w507425 _ _
    have w456038 := hL11 x (-y) hx hA
    have w475049 := hL11 y x hy hx
    have e2: jjImpl D δ x (-y) = -jjImpl D δ (-y) x := w507425 _ _
    have w694113: jjImpl D δ y x = -jjImpl D δ x y := w507425 _ _
    rw [e1, Valuation.map_neg]
    refine (w204203 w _ (jjImpl D δ x (-y))).trans (max_le ?_ (w456038.trans w929975))
    rw [e2, Valuation.map_neg]
    refine (w204203 w _ (jjImpl D δ y x)).trans (max_le ?_ (w475049.trans ?_))
    · rw [w694113, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh: w ((-y - 1)*jjImpl D δ (-y - 1) (-x)) ≤ M := by
    have k := w710860 (-y - 1) (-x) hy1 (by rw [show 1+(-y - 1) = -y by ring]; exact hA) hU hL138
    rw [show 1+(-y - 1) = -y by ring] at k
    refine (w204203 w _ (-y*jjImpl D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact w721339
    · rw [Valuation.map_sub_swap]; exact k.trans hL10
  have hj: w (-y - 1)*w (jjImpl D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, w507425, mul_neg, Valuation.map_neg]
    have k := w153466 (-y - 1) (-x) (-x) hy1 hU hU
    rw [w238287 D δ (-x) w507425, sub_zero] at k
    refine (w204203 w _ ((-y - 1)*jjImpl D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb: w (-y - 1)*w (subringIdentity D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, w876415 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e: (-y - 1)*subringIdentity D (-y - 1) = -y*subringIdentity D (-y) := by
      simp only [subringIdentity, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact w929975
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)
theorem w132165 (hA: w851393) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (S: DualNumberInProof 2 K F D) (q0: F → F) (q: S.Dir → F → F)
    (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (hL2: S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1)) (h23: S.finsuppStrictBound (v 2) = S.finsuppStrictBound (v 3)) (hL6: S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 3)) :
    S.finsuppStrictBound (v 3*(gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0)) ≤ S.finsuppStrictBound 2*P D S.finsuppStrictBound S.δ0 v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have hL36 := w573381.ne 3
  have hL39: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hap: IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hL48: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) hL36
  have hL27: (v 0+v 1) / v 3 ≠ 0 := div_ne_zero hL39 hL36
  have huniq := hA.2.2.2 K F D v w573381 S q0 q hB hL1 hq d (-v 1 / v 3) ((v 0+v 1) / v 3) hL48 hL27
  have hunit: S.finsuppStrictBound (1+(v 0+v 1) / v 3) = 1 := w385092 S.finsuppStrictBound v w573381.eq hL36 h23
  have e1: v 3*(gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0) =
      v 3 / v 0*((v 0+v 1) / v 3)^2 *
        (natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0+v 1) / v 3) -
          natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0+v 1) / v 3)) / (1+(v 0+v 1) / v 3)^2 := by
    simp only [gam_3]
    ring
  have e2: v 3 / v 0*((v 0+v 1) / v 3)^2 =
      v 1 / v 0*(v 1 / v 3)*(-(v 0+v 1) / v 1)^2 := by
    field_simp
  have hy: v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx: v 1 / v 3 ≠ 0 := div_ne_zero n1 hL36
  have hL87: -(v 0+v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have hL176: -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have hL243: (v 0+v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1: -(v 0 / v 1) - 1 ≠ 0 := by rw [← hL87]; exact div_ne_zero (neg_ne_zero.2 hL39) n1
  have hwy: S.finsuppStrictBound (v 0 / v 1) = 1 := by
    rw [map_div₀, hL2, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hL26 := w795508 D S.finsuppStrictBound S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← hL243, ← hL87, ← hL176] at hL26
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1: S.finsuppStrictBound (v 1 / v 0) = 1 := by
    rw [map_div₀, hL2, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2: S.finsuppStrictBound (v 1 / v 3) = S.finsuppStrictBound (v 0) / S.finsuppStrictBound (v 3) := by rw [map_div₀, hL2]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.finsuppStrictBound (subringIdentity D (v 0 / v 1))) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3)))) with hM
  set ρ := S.finsuppStrictBound (v 0) / S.finsuppStrictBound (v 3)
  set hw := S.finsuppStrictBound (-(v 0+v 1) / v 1)
  set sz := size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3)
  calc ρ*hw^2*S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0+v 1) / v 3) -
          natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0+v 1) / v 3))
      ≤ ρ*hw^2*(S.finsuppStrictBound 2*sz^2) := mul_le_mul' le_rfl huniq
    _ = S.finsuppStrictBound 2*(ρ*(hw*sz)*(hw*sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.finsuppStrictBound 2*(ρ*M*M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hL26) hL26)
    _ = S.finsuppStrictBound 2*(ρ*M^2) := by rw [sq, mul_assoc]
    _ ≤ S.finsuppStrictBound 2*P D S.finsuppStrictBound S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)
theorem w226860 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w947307 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w972209 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g: F): jjImpl D δ g g = 0 := by
  simp [jjImpl, symbol]
theorem w930007 (a b c: Γ): a*max b c = max (a*b) (a*c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]
theorem w680939 (a b: Γ): max a b^2 = max (a^2) (b^2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]
theorem w962044 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (w586492 g1: F)
    (hg0: w586492 ≠ 0) (hg1: g1 ≠ 0) :
    w (jjImpl D δ g1 w586492) ≤
      max (w (jjImpl D δ (-g1) (-(w586492*g1)))) (max (w (subringIdentity D w586492)) (w (subringIdentity D g1))) := by
  obtain ⟨hJ1, hJ2, -, w984489⟩ := w152822 D w δ h2 hap
  have hP: w586492*g1 ≠ 0 := mul_ne_zero hg0 hg1
  have hL168: -(w586492*g1) ≠ 0 := neg_ne_zero.2 hP
  have hW: w (subringIdentity D (-(w586492*g1))) ≤ max (w (subringIdentity D w586492)) (w (subringIdentity D g1)) := by
    rw [w226860, w947307 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e: jjImpl D δ g1 w586492 = jjImpl D δ (-g1) (-(w586492*g1)) -
      (jjImpl D δ (-g1) (-(w586492*g1)) - jjImpl D δ g1 (-(w586492*g1))) +
      (jjImpl D δ (-(w586492*g1)) g1 - jjImpl D δ (w586492*g1) g1) +
      (jjImpl D δ (w586492*g1) g1 - jjImpl D δ w586492 g1 - jjImpl D δ g1 g1) := by
    rw [w984489 g1 w586492, w984489 (-(w586492*g1)) g1, w972209]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 hL168).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 w586492 g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))
theorem w559934 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (hq: BoundMaxOfFnData w δ q) (U W: F) (M: Γ)
    (hL18: w (subringIdentity D U) ≤ M) (hL143: w (subringIdentity D W) ≤ M) :
    w (jjImpl D δ U W)^2 ≤ max (w (natDegreeIdentity D δ q U W)) (M^2) := by
  have hb: ∀ g: F, w (q g / g^2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e: jjImpl D δ U W^2 = natDegreeIdentity D δ q U W -
      (q U / U^2*subringIdentity D W^2+q W / W^2*subringIdentity D U^2+subringIdentity D U*subringIdentity D W) := by
    unfold natDegreeIdentity
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1*M^2 := mul_le_mul' (hb U) (pow_le_pow_left' hL143 2)
      _ = M^2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1*M^2 := mul_le_mul' (hb W) (pow_le_pow_left' hL18 2)
      _ = M^2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' hL18 hL143
theorem w695784 (hL10 w929975 w246706 ρ w721339 t f X: Γ) (hL98: w721339 ≤ max t (max w929975 hL10))
    (hsq: t^2 ≤ max f (max w929975 hL10^2)) (hf: ρ*f ≤ max X (hL10*max w929975 w246706)) :
    max (hL10*max (ρ*hL10) w929975) (ρ*max w721339 (max w929975 hL10)^2) ≤
      max (max (hL10*w929975) (hL10*w246706)) (max (ρ*max w929975 hL10^2) X) := by
  have hM: ρ*max w929975 hL10^2 ≤ max (max (hL10*w929975) (hL10*w246706)) (max (ρ*max w929975 hL10^2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF: ρ*f ≤ max (max (hL10*w929975) (hL10*w246706)) (max (ρ*max w929975 hL10^2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [w930007]
    exact le_max_left _ _
  apply max_le
  · rw [w930007]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1: max w721339 (max w929975 hL10)^2 ≤ max f (max w929975 hL10^2) := by
      refine (pow_le_pow_left' (max_le hL98 (le_max_right _ _)) 2).trans ?_
      rw [w680939]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [w930007]
    exact max_le hF hM
theorem w787293 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (h23: w (v 2) = w (v 3)): P D w δ v ≤ B D w δ q v := by
  have hL0 := w573381.ne
  have h0 := hL0 0
  have h1 := hL0 1
  have h2n := hL0 2
  have h3 := hL0 3
  have hg0: v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1: v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have hL182: -v 0 / v 3 = -(v 0 / v 1*(v 1 / v 3)) := by field_simp
  have hL212: -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have hL80: prodMemF D δ q (v ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1*(v 1 / v 3))) := by
    simp only [prodMemF, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1: Fin 4) ≠ 0 by decide)
        (show (1: Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3: Fin 4) ≠ 0 by decide)
        (show (3: Fin 4) ≠ 2 by decide)]
    rw [hL212, hL182]
  have hW: w (subringIdentity D (-(v 0 / v 1*(v 1 / v 3)))) ≤
      max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) := by
    rw [w226860, w947307 D _ _ hg0 hg1]
    exact w.map_add _ _
  have hL18: w (subringIdentity D (-(v 1 / v 3))) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) := by
    rw [w226860]
    exact le_max_right _ _
  have hL98 := w962044 D w δ h2 hap _ _ hg0 hg1
  have hsq := w559934 D w δ q hq _ _ _ hL18 hW
  have hE: v 3*w209888 D δ q v =
      v 0 / v 3*natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1*(v 1 / v 3)))*(v 3 / v 2)^2 +
        subringIdentity D (v 1 / v 3)*gam D v*(v 3 / v 2) := by
    unfold w209888
    rw [hL80]
    field_simp
  have h32: w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have hL180: w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) := by
    unfold gam
    exact w.map_add _ _
  have hf: w (v 0) / w (v 3)*w (natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1*(v 1 / v 3)))) ≤
      max (w (v 3*w209888 D δ q v))
        (w (subringIdentity D (v 1 / v 3))*max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3)))) := by
    have e2: v 0 / v 3*natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1*(v 1 / v 3)))*(v 3 / v 2)^2 =
        v 3*w209888 D δ q v - subringIdentity D (v 1 / v 3)*gam D v*(v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3*natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1*(v 1 / v 3))) *
          (v 3 / v 2)^2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right hL180 _
  unfold P B
  exact w695784 _ _ _ _ _ _ _ _ hL98 hsq hf
theorem w982436 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (X: F) (hL40: Γ) (hX: w (v 3*X) ≤ w 2*hL40) :
    isUnitIffEval w v X ≤ w 2^49*((w (v 0) / w (v 3))^3*hL40^7)^7 := by
  have hx: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 0)
  have hn: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 3)
  have key: w ((∏ i, v i)^2*X^7 / v 0) = (w (v 0) / w (v 3))^3*w (v 3*X)^7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hL2, h23]
    have e1: (w (v 0)*w (v 0)*w (v 3)*w (v 3))^2*w X^7 / w (v 0) =
        w (v 0)^3*w (v 3)^4*w X^7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2: (w (v 0) / w (v 3))^3*(w (v 3)*w X)^7 =
        w (v 0)^3*w (v 3)^4*w X^7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step: (w (v 0) / w (v 3))^3*w (v 3*X)^7 ≤
      w 2^7*((w (v 0) / w (v 3))^3*hL40^7) := by
    calc (w (v 0) / w (v 3))^3*w (v 3*X)^7
        ≤ (w (v 0) / w (v 3))^3*(w 2*hL40)^7 := by gcongr
      _ = w 2^7*((w (v 0) / w (v 3))^3*hL40^7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold isUnitIffEval
  rw [key]
  calc ((w (v 0) / w (v 3))^3*w (v 3*X)^7)^7
      ≤ (w 2^7*((w (v 0) / w (v 3))^3*hL40^7))^7 := by gcongr
    _ = w 2^49*((w (v 0) / w (v 3))^3*hL40^7)^7 := by rw [mul_pow, ← pow_mul]
theorem w724945 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) :
    maxCoordinateValuation w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← hL2, h23, hL6.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
theorem w915679 (r x y R: Γ) (hx: (r^3*x^7)^7 ≤ R)
    (hy: (r^3*y^7)^7 ≤ R): (r^3*max x y^7)^7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption
theorem w921987 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) (hz: ¬ NonnegativeMaxNonnegativeCondition D w v) (hL47: isUnitIffEval w v (w209888 D δ q v) ≤ dEqAdd D w δ v) :
    ((w (v 0) / w (v 3))^3*B D w δ q v^7)^7 ≤ dEqAdd D w δ v := by
  have hc := w724945 w v hL2 h23 hL6
  have ha: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
  have hc0: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 3)
  have hρ: w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ hL6.le zero_le
  have hL117: ∀ n: ℕ, (w (v 0) / w (v 3))^n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hL13: maxWronskianRatio D w v^14 ≤ dEqAdd D w δ v := by
    unfold dEqAdd
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq: ∀ X: Γ, X ≤ maxWronskianRatio D w v^2 → X^7 ≤ dEqAdd D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact hL13)
  have hL54: pp D w v 0 1 = (w (v 0) / w (v 3))^2*w (subringIdentity D (v 0 / v 1))^7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hL2]
    field_simp
  have hL38: pp D w v 1 3 = w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))^7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hL2]
    field_simp
  have hL116: pp D w v 2 3 = w (subringIdentity D (v 2 / v 3))^7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine w915679 _ _ _ _ (w915679 _ _ _ _ ?_ ?_)
    (w915679 _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3*pp D w v 0 1 := by rw [hL38, hL54]; field_simp
      _ ≤ maxWronskianRatio D w v*maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = maxWronskianRatio D w v^2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3))^2*(pp D w v 1 3*pp D w v 2 3) := by
          rw [hL38, hL116]; field_simp
      _ ≤ pp D w v 1 3*pp D w v 2 3 := mul_le_of_le_one_left zero_le (hL117 2)
      _ ≤ maxWronskianRatio D w v*maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = maxWronskianRatio D w v^2 := (sq _).symm
  · rcases max_choice (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3))^6*(pp D w v 0 1*pp D w v 0 1) := by
            rw [hL54]; field_simp
        _ ≤ pp D w v 0 1*pp D w v 0 1 := mul_le_of_le_one_left zero_le (hL117 6)
        _ ≤ maxWronskianRatio D w v*maxWronskianRatio D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = maxWronskianRatio D w v^2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3))^8*(pp D w v 1 3*pp D w v 1 3) := by
            rw [hL38]; field_simp
        _ ≤ pp D w v 1 3*pp D w v 1 3 := mul_le_of_le_one_left zero_le (hL117 8)
        _ ≤ maxWronskianRatio D w v*maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = maxWronskianRatio D w v^2 := (sq _).symm
  · have e: (w (v 0) / w (v 3))^3*w (v 3*w209888 D δ q v)^7 =
        w ((∏ i, v i)^2*w209888 D δ q v^7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← hL2, h23]
      field_simp
    rw [e]
    exact hL47
theorem w059514 {F: Type} (v: Fin 4 → F): toFunInvFun 0 v = v := by
  funext j
  simp [toFunInvFun]
theorem w553824 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h
theorem w472640 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (v ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
  have hp: ∀ i j, Arithmetic.LevelSeven.pp D w (v ∘ σ) i j = Arithmetic.LevelSeven.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [Arithmetic.LevelSeven.pp, w553824, Function.comp_apply]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h
theorem w296583 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (w573381: ∀ i, v i ≠ 0) (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (X: F) :
    Arithmetic.LevelSeven.isUnitIffEval w v X = ((w (v 0) / w (v 3))^3*w (v 3*X)^7)^7 := by
  have hx: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 0)
  have hn: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 3)
  unfold Arithmetic.LevelSeven.isUnitIffEval
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hL2, h23]
  field_simp
theorem w309794 (r x1 w838305 w862646 w023185 R: Γ) (h1: (r^3*x1^7)^7 ≤ R)
    (h2: (r^3*w838305^7)^7 ≤ R) (h3: (r^3*w862646^7)^7 ≤ R)
    (h4: (r^3*w023185^7)^7 ≤ R): (r^3*max (max x1 w838305) (max w862646 w023185)^7)^7 ≤ R := by
  have hf: Monotone fun x: Γ => (r^3*x^7)^7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 w838305) (b := max w862646 w023185)
  have e2 := hf.map_max (a := x1) (b := w838305)
  have w694113 := hf.map_max (a := w862646) (b := w023185)
  rw [e1, e2, w694113]
  exact max_le (max_le h1 h2) (max_le h3 h4)
theorem w717473 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) (hL6: w (v 0) < w (v 3)) (hn: ¬ CondSuccCondition D w v) (hz: NonnegativeMaxNonnegativeCondition D w v) (hL47: isUnitIffEval w v (w209888 D δ q v) ≤ dEqAdd D w δ v) :
    ((w (v 0) / w (v 3))^3*B D w δ q v^7)^7 ≤ dEqAdd D w δ v := by
  have hN: w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 3)
  have ha: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
  have hnA: maxCoordinateValuation w v = w (v 3) := by
    apply le_antisymm
    · unfold maxCoordinateValuation
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using hL6.le
      · simpa [← hL2] using hL6.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ: w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have hL79: ∀ k: ℕ, (w (v 0) / w (v 3))^k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have hL54: Arithmetic.LevelSeven.pp D w v 0 1 = (w (v 0) / w (v 3))^2*w (subringIdentity D (v 0 / v 1))^7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, ← hL2]
    field_simp
  have hL38: Arithmetic.LevelSeven.pp D w v 1 3 = w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))^7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, ← hL2]
    field_simp
  have hL116: Arithmetic.LevelSeven.pp D w v 2 3 = w (subringIdentity D (v 2 / v 3))^7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have hL43: Arithmetic.LevelSeven.pp D w v 0 1 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have hL140: Arithmetic.LevelSeven.pp D w v 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hL31: Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have hL39: Arithmetic.LevelSeven.pp D w v 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_left _ _
  have hL259: Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have ne: Arithmetic.LevelSeven.pairedWronskianRatio D w v ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v := max_le hL43 hL31
  have hL9: (Arithmetic.LevelSeven.maxWronskianRatio D w v*Arithmetic.LevelSeven.pairedWronskianRatio D w v)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v ∧
      ((w (v 0) / w (v 3))^2*Arithmetic.LevelSeven.maxWronskianRatio D w v^2)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v := by
    unfold Arithmetic.LevelSeven.dEqAdd
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have hL129: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i v) = Arithmetic.LevelSeven.maxWronskianRatio D w v := w472640 D w v _
    have hL74: maxCoordinateValuation w (toFunInvFun i v) = w (v 3) := (w553824 w v _).trans hnA
    have hi: i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hL162: ((Arithmetic.LevelSeven.maxWronskianRatio D w v)^2)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) →
        (Arithmetic.LevelSeven.maxWronskianRatio D w v*Arithmetic.LevelSeven.pairedWronskianRatio D w v)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) ∧
        ((w (v 0) / w (v 3))^2*Arithmetic.LevelSeven.maxWronskianRatio D w v^2)^7 ≤
          Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (hL79 2)
    rcases hi with rfl | rfl | rfl
    · rw [w059514] at hs ⊢
      have hL147: w (v 0+v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← hL2, max_self])
      have h0: w (v 0+v 1) = w (v 0) := by
        refine le_antisymm hL147 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt hL147 hL6⟩)
        rwa [← hL2]
      have hL7: smallerPairValuationRatio w v = w (v 0) / w (v 3) := by
        unfold smallerPairValuationRatio
        rw [hnA, ← hL2, h23, max_self, max_self, min_eq_left hL6.le]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, hL7]
      field_simp
    · apply hL162
      have hs1: w (toFunInvFun 1 v 0+toFunInvFun 1 v 1) = w (v 3) := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ hL6), h23]
      have hL7: smallerPairValuationRatio w (toFunInvFun 1 v) = 1 := by
        unfold smallerPairValuationRatio
        rw [hL74]
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← hL2, h23]
        simp only [max_eq_right hL6.le, min_self, div_self hN]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hL74, hL7, hL129, div_self hN]
      simp
    · apply hL162
      have hs1: w (toFunInvFun 2 v 0+toFunInvFun 2 v 1) = w (v 3) := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ hL6]
      have hL7: smallerPairValuationRatio w (toFunInvFun 2 v) = 1 := by
        unfold smallerPairValuationRatio
        rw [hL74]
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1: Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← hL2, h23]
        simp only [max_eq_right hL6.le, max_eq_left hL6.le, min_self, div_self hN]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hL74, hL7, hL129, div_self hN]
      simp
  have hL76: ∀ x y: Γ, x ≤ y → y^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v →
      x^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply w309794
  ·
    refine hL76 _ _ ?_ hL9.1
    have e: (w (v 0) / w (v 3))^3*(w (subringIdentity D (v 1 / v 3))*w (subringIdentity D (v 0 / v 1)))^7 =
        Arithmetic.LevelSeven.pp D w v 1 3*Arithmetic.LevelSeven.pp D w v 0 1 := by
      rw [hL38, hL54]
      field_simp
    rw [e]
    exact mul_le_mul' hL140 hL39
  ·
    refine hL76 _ _ ?_ hL9.1
    have e: (w (v 0) / w (v 3))^3*(w (subringIdentity D (v 1 / v 3))*w (subringIdentity D (v 2 / v 3)))^7 =
        (w (v 0) / w (v 3))^2*(Arithmetic.LevelSeven.pp D w v 1 3*Arithmetic.LevelSeven.pp D w v 2 3) := by
      rw [hL38, hL116]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (hL79 2)).trans (mul_le_mul' hL140 hL259)
  ·
    rcases max_choice (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine hL76 _ _ ?_ hL9.1
      have e: (w (v 0) / w (v 3))^3*(w (v 0) / w (v 3)*w (subringIdentity D (v 0 / v 1))^2)^7 =
          (w (v 0) / w (v 3))^6*(Arithmetic.LevelSeven.pp D w v 0 1*Arithmetic.LevelSeven.pp D w v 0 1) := by
        rw [hL54]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (hL79 6)).trans (mul_le_mul' hL43 hL39)
    · refine hL76 _ _ ?_ hL9.2
      have e: (w (v 0) / w (v 3))^3*(w (v 0) / w (v 3)*w (subringIdentity D (v 1 / v 3))^2)^7 =
          (w (v 0) / w (v 3))^2*((w (v 0) / w (v 3))^6 *
            (Arithmetic.LevelSeven.pp D w v 1 3*Arithmetic.LevelSeven.pp D w v 1 3)) := by
        rw [hL38]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (hL79 6)).trans (by gcongr)
  ·
    rw [← w296583 w v w573381.ne hL2 h23]
    exact hL47
end w937597
theorem w937597 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: CondSuccCondition D (S.w d) (u ∘ σ)) (hL12: ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) (hL8: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ))))
    (hL4: S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (hL5: S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0*prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2) -
      (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hL23: SubMatrixRelEqCases D (u ∘ σ) := w937597.w332367 hu σ
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL2: S.finsuppStrictBound ((u ∘ σ) 0) = S.finsuppStrictBound ((u ∘ σ) 1) := w937597.w670899 S d _ hL23.ne h1
  have h23: S.finsuppStrictBound ((u ∘ σ) 2) = S.finsuppStrictBound ((u ∘ σ) 3) := h2'.trans hL5.symm
  have hL6: S.finsuppStrictBound ((u ∘ σ) 0) < S.finsuppStrictBound ((u ∘ σ) 3) := by rw [hL5]; exact hL4
  have hb1 := w937597.w385092 S.finsuppStrictBound (u ∘ σ) hL23.eq (hL23.ne 3) h23
  have hL251 := w937597.w887123 D S.δ0 q0 (u ∘ σ) hL23
  have hL188 := w937597.w701492 hA.2.1 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 hL2 h23 hL6
  have hL127 := w937597.w490011 hA.2.1 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 hL2 h23 hL6
  have hL234 := w937597.w357243 hA.2.1 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 hL2 h23 hL6
  have hL236 := w937597.w132165 hA D (u ∘ σ) hL23 S q0 q hB hL1 hq d hL2 h23 hL6
  have hL275 := w937597.w787293 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 h23
  have hc0: S.finsuppStrictBound ((u ∘ σ) 3*(w937597.w209888 D S.δ0 q0 (u ∘ σ) - gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.finsuppStrictBound 2*w937597.P D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    have e := congrArg S.finsuppStrictBound hL251
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ hL127.1 hL188) hL127.2) hL234
  have hdiff: S.finsuppStrictBound ((u ∘ σ) 3*(w937597.w209888 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.finsuppStrictBound 2*w937597.B D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
    have e: (u ∘ σ) 3*(w937597.w209888 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3*(w937597.w209888 D S.δ0 q0 (u ∘ σ) - gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3*(gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 hL236).trans (by gcongr)
  have hL46 := w937597.w982436 S.finsuppStrictBound (u ∘ σ) hL23.ne hL2 h23 _ _ hdiff
  have hL47: isUnitIffEval S.finsuppStrictBound (u ∘ σ) (w937597.w209888 D S.δ0 q0 (u ∘ σ)) ≤ dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2 _ (Or.inr ⟨hL8, Or.inr ⟨hL4, h2', hL5, rfl⟩⟩)).1
  have hL13: ((S.finsuppStrictBound ((u ∘ σ) 0) / S.finsuppStrictBound ((u ∘ σ) 3))^3*w937597.B D S.finsuppStrictBound S.δ0 q0 (u ∘ σ)^7)^7 ≤
      dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    by_cases hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ)
    · exact w937597.w717473 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 hL2 h23 hL6 hL12 hz hL47
    · exact w937597.w921987 D (u ∘ σ) hL23 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1 hL2 h23 hL6 hz hL47
  have hsym: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := (hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2.1 σ
  show isUnitIffEval S.finsuppStrictBound u (w937597.w209888 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← w937597.w663377 S.finsuppStrictBound u σ hσ, ← hsym]
  exact hL46.trans (by gcongr)
theorem w511851 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} (h: w (x+y) < w y) :
    w x = w y := by
  by_contra hL0
  rw [Valuation.map_add_of_distinct_val w hL0] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))
theorem w006463 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (x: Fin 4 → F) (a: Γ) (ha: a ≠ 0) (hx: ∀ k, w (x k) = a)
    (k l: Fin 4) :
    Arithmetic.LevelSeven.pp D w x k l = w (x l*D (x k) - x k*D (x l))^7 / (a*a)^6 / a^2 := by
  have hA: maxCoordinateValuation w x = a := by
    unfold maxCoordinateValuation
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk: x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl: x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e: x k*x l*subringIdentity D (x k / x l)^7 =
      (x l*D (x k) - x k*D (x l))^7 / (x k*x l)^6 := by
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold Arithmetic.LevelSeven.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]
theorem w452153 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (hL0: ∀ k, v k ≠ 0) (hsum: ∑ k, v k = 0) (i: Fin 3)
    (hi: i ≠ 0) (h: CondSuccCondition D w v) (h' : CondSuccCondition D w (toFunInvFun i v)): False := by
  have hL37: v 0+v 1+v 2+v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hL43: w (v 0) = w (v 1) := w511851 w h.2.1
  have hL31: w (v 2) = w (v 3) := by
    apply w511851 w
    have e: v 2+v 3 = -(v 0+v 1) := by linear_combination hL37
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P: Fin 4 → Fin 4 → F, P = fun k l => v l*D (v k) - v k*D (v l) :=
    ⟨_, rfl⟩
  have hPz: ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs: ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD: D (v 0)+D (v 1)+D (v 2)+D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hL37, map_zero]
  have hrel: ∀ l, P 0 l+P 1 l+P 2 l+P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l*hD - D (v l)*hL37
  have w881442: ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l+P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hL0 0)
  obtain ⟨f, hf⟩ : ∃ f: Γ → Γ, f = fun t => t^7 / (w (v 0)*w (v 0))^6 / w (v 0)^2 :=
    ⟨_, rfl⟩
  have hL134: Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have hL175: f 0 = 0 := by simp [hf]
  have hpp: ∀ x: Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      Arithmetic.LevelSeven.pp D w x k l = f (w (x l*D (x k) - x k*D (x l))) :=
    fun x hx k l => by rw [hf]; exact w006463 D w x _ ha hx k l
  have hep: ∀ x: Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l*D (x k) - x k*D (x l))) ≤ M) → Arithmetic.LevelSeven.maxWronskianRatio D w x ≤ M :=
    fun x hx M hb => by
      unfold Arithmetic.LevelSeven.maxWronskianRatio
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg: ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, hL175]; exact zero_le
  have hL17: ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up: ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l+P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (hL134 (w881442 k₁ k₂ k₃ l e)).trans (by rw [hL134.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t: w (v 0) = w (v 2) := w511851 w h'.2.1
    have hx0: ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hL43.symm
      · exact t.symm
      · exact hL31.symm.trans t.symm
    have hx1: ∀ k, w (toFunInvFun 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁: f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂: f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃: f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄: f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hL60: f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆: f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (hL17 M 2 3 b₂)
    have bound: ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hL60 | exact b₆
        | exact hL17 M _ _ b₁ | exact hL17 M _ _ b₂ | exact hL17 M _ _ b₃ | exact hL17 M _ _ b₄
        | exact hL17 M _ _ hL60 | exact hL17 M _ _ b₆
    have hn: Arithmetic.LevelSeven.pairedWronskianRatio D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he: Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have hL110: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1: Arithmetic.LevelSeven.pairedWronskianRatio D w v < Arithmetic.LevelSeven.maxWronskianRatio D w v := h.1
    have c2: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 v) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le hL110))
  · have t: w (v 0) = w (v 3) := w511851 w h'.2.1
    have hx0: ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hL43.symm
      · exact hL31.trans t.symm
      · exact t.symm
    have hx1: ∀ k, w (toFunInvFun 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁: f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂: f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃: f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄: f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hL60: f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (hL17 M 2 1 b₄) (hL17 M 2 3 b₂)
    have b₆: f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound: ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hL60 | exact b₆
        | exact hL17 M _ _ b₁ | exact hL17 M _ _ b₂ | exact hL17 M _ _ b₃ | exact hL17 M _ _ b₄
        | exact hL17 M _ _ hL60 | exact hL17 M _ _ b₆
    have hn: Arithmetic.LevelSeven.pairedWronskianRatio D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he: Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have hL110: Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1: Arithmetic.LevelSeven.pairedWronskianRatio D w v < Arithmetic.LevelSeven.maxWronskianRatio D w v := h.1
    have c2: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 v) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le hL110))
theorem w897173 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: CondSuccCondition D (S.w d) (u ∘ σ)) (hno: ¬ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ: Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      isUnitIffEval S.finsuppStrictBound u (E'' - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  exfalso
  have hL0: ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum: ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have hL78: ∃ i, CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) := by
    by_contra hL8
    push_neg at hL8
    apply hno
    have hle: S.finsuppStrictBound ((u ∘ σ) 0) ≤ maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨hL8, Or.inl ⟨heq, rfl⟩⟩⟩
    · have hL37: (u ∘ σ) 0+(u ∘ σ) 1+(u ∘ σ) 2+(u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have hL43: S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := w511851 (S.w d) h1.2.1
      have hL31: S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply w511851 (S.w d)
        have e: (u ∘ σ) 2+(u ∘ σ) 3 = -((u ∘ σ) 0+(u ∘ σ) 1) := by
          linear_combination hL37
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : maxCoordinateValuation (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top: S.w d ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (hL43.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, hL31.symm.trans hj'.symm⟩
        · exact Or.inr ⟨hL31.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, w823203⟩
      · exact absurd (w436979 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨hL8, Or.inr ⟨hlt, w436979 S d _ 2 t2,
          w436979 S d _ 3 w823203, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := hL78
  by_cases hL156: i = 0
  · subst hL156
    apply hno
    have e: toFunInvFun 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [toFunInvFun]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact w452153 D (S.w d) (u ∘ σ) hL0 hsum i hL156 h1 (w920509 S d _ hi)
end SymbolDirection
theorem w637542: w622630 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB hL1 hq d σ E E' hσ hE hL238
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL32 := hN K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1
  suffices key: ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ') E'' ∧
      isUnitIffEval S.finsuppStrictBound u (E'' - E') ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u by
    obtain ⟨σ', hσ', E'', hL51, hc⟩ := key
    have h1 := (hL32.2 E hE).2 σ' E'' hσ' hL51
    calc isUnitIffEval S.finsuppStrictBound u (E - E') = isUnitIffEval S.finsuppStrictBound u ((E - E'')+(E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (isUnitIffEval S.finsuppStrictBound u (E - E'')) (isUnitIffEval S.finsuppStrictBound u (E'' - E')) := SymbolDirection.w792865 _ _ _ _
      _ ≤ _ := max_le h1 hc
  have hL33: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ))) → ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) :=
    fun h i hn => h i (SymbolDirection.w920509 S d _ hn)
  have hle: S.finsuppStrictBound ((u ∘ σ) 0) ≤ maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases hL238 with ⟨hn, rfl⟩ | ⟨hL8, ⟨h0, rfl⟩ | ⟨hlt, h2t, w482674, rfl⟩⟩
  ·
    by_cases hL30: CondSuccCondition D S.finsuppStrictBound (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨hL30, rfl⟩,
        SymbolDirection.w036949 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hn hL30⟩
    by_cases hc: ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', hL51⟩ := hc
      rcases hL51 with ⟨h, _⟩ | ⟨hL91, ⟨h0, rfl⟩ | ⟨hL130, w739633, w687945, rfl⟩⟩
      · exact absurd h hL30
      · exact ⟨σ, hσ, _, Or.inr ⟨hL91, Or.inl ⟨h0, rfl⟩⟩,
          SymbolDirection.w287618 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hn hL30 hL91 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨hL91, Or.inr ⟨hL130, w739633, w687945, rfl⟩⟩,
          SymbolDirection.w937597 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hn hL30 hL91 hL130 w739633 w687945⟩
    · obtain ⟨τ, hτ, E'', hL51, hc'⟩ := SymbolDirection.w897173 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e: u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact hL51
  ·
    have hL4 := SymbolDirection.w436979 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨hL33 hL8, Or.inl ⟨hL4, rfl⟩⟩, ?_⟩
    by_cases hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
    · exact SymbolDirection.w359941 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 h0 (hL33 hL8) hL4 hz
    · exact SymbolDirection.w983845 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 h0 (hL33 hL8) hL4 hz
  ·
    have h2' := SymbolDirection.w436979 S d _ 2 h2t
    have hL5 := SymbolDirection.w436979 S d _ 3 w482674
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨hL33 hL8, Or.inr ⟨hlt', h2', hL5, rfl⟩⟩, ?_⟩
      by_cases hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
      · exact SymbolDirection.w453913 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 hlt h2t w482674 (hL33 hL8) hlt' h2' hL5 hz
      · exact SymbolDirection.w109051 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 hlt h2t w482674 (hL33 hL8) hlt' h2' hL5 hz
    · refine ⟨σ, hσ, _, Or.inr ⟨hL33 hL8, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
      · exact SymbolDirection.w812597 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 hlt h2t w482674 (hL33 hL8) heq' h2' hL5 hz
      · exact SymbolDirection.w064449 hA hS hN D u hu S q0 q hB hL1 hq d σ hσ hL8 hlt h2t w482674 (hL33 hL8) heq' h2' hL5 hz
end Arithmetic.LevelSeven
end
end
end
