import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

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
/- P.M16038 · DirectionalValuations.MaxUniv -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w902381
theorem w046069 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4): w (u i) ≤ maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w226919 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F): ∃ i, w (u i) = maxCoordinateValuation w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold maxCoordinateValuation; exact h.symm⟩
theorem w641135 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · unfold maxCoordinateValuation
    exact Finset.sup_le fun i _ => w046069 w u (σ i)
  · conv_lhs => unfold maxCoordinateValuation
    refine Finset.sup_le fun i _ => ?_
    have := w046069 w (u ∘ σ) (σ.symm i)
    simpa using this
theorem w596215 {F: Type} [Field F]
    (w: Valuation F Γ) (u: Fin 4 → F) (hsum: ∑ i, u i = 0) (k: Fin 4)
    (hk: w (u k) < maxCoordinateValuation w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = maxCoordinateValuation w u ∧ w (u b) = maxCoordinateValuation w u := by
  obtain ⟨a, ha⟩ := w226919 w u
  have hak: a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt: ∀ b ∈ Finset.univ.erase a, w (u b) < maxCoordinateValuation w u := by
    intro b hb
    refine lt_of_le_of_ne (w046069 w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun w051119 => ?_, ha, hb'⟩
    subst w051119
    exact absurd hb' (ne_of_lt hk)
  have hL0: maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w hL0 hlt
  have heq: u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs
theorem w581072: ∀ k a b: Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ: Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide
theorem w619678 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F)
    (hsum: ∑ i, u i = 0) (k: Fin 4) :
    ∃ (σ: Equiv.Perm (Fin 4)) (E: F), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E := by
  by_cases hN: ∃ σ: Equiv.Perm (Fin 4), σ 0 = k ∧ CondSuccCondition D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have hL241: ∀ σ: Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ hσ i
    have h0: ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk: w (u k) = maxCoordinateValuation w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨hL241 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [w641135, hk]
  · have hlt: w (u k) < maxCoordinateValuation w u := lt_of_le_of_ne (w046069 w u k) hk
    obtain ⟨a, b, hab, hak, w051119, ha, hb⟩ := w596215 w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := w581072 k a b hab hak w051119
    refine ⟨σ, _, h0, Or.inr ⟨hL241 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [w641135, h0, h2, h3, ha, hb, hlt]
theorem w452647 (h: w851393 → v652425 → Val fun D u w δ q => ∀ E, GamEquivCondition D w δ q u E →
    isUnitIffEval w u E ≤ dEqAdd D w δ u ∧ ∀ (σ: Equiv.Perm (Fin 4)) E', σ 0 = 0 → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2^49*dEqAdd D w δ u): w419456 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => w619678 D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩
theorem w274894 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w944059 {F: Type} (u: Fin 4 → F): toFunInvFun 0 u = u := by
  unfold toFunInvFun
  simp
theorem w210832 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w641135]
  rfl
theorem w847387 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  apply le_antisymm
  · unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    rw [w210832]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    have e: pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [w210832]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
theorem w852126 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (h: CondSuccCondition D w u): NonnegativeMaxNonnegativeCondition D w u :=
  ⟨0, by rw [w944059]; exact h.1⟩
theorem integralIdentityEq {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F): isUnitIffEval w u 0 = 0 := by
  simp [isUnitIffEval]
theorem w649737 (hS: v652425) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (i: Fin 3)
    (hi: pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u): dEqAdd D w δ u = maxNonnegative_2 D w δ (toFunInvFun i u) := by
  have w573381: SubMatrixRelEqCases D (toFunInvFun i u) := w274894 D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, w063764, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (toFunInvFun i u) w573381 w δ q h2 hap hfr
  rw [← w063764 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (w847387 D w u (Equiv.swap 1 i.succ)).symm)
theorem w523063 (a b c: Γ) (h: a ≤ c*b): a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h
theorem w792327 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w083579 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (x y: F) :
    jjImpl D δ (-x) (-y) = jjImpl D δ x y+(δ y+δ (-y)) / y / 2*subringIdentity D x -
      (δ x+δ (-x)) / x / 2*subringIdentity D y := by
  unfold jjImpl symbol subringIdentity
  rw [map_neg, map_neg]
  ring
theorem w878351 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (x: F): w ((δ x+δ (-x)) / x / 2) ≤ 1 := by
  have h0: δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he: w (δ x+δ (-x)) ≤ w 2*w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e: (0: F) - δ x - δ (-x) = -(δ x+δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine w523063 _ _ _ (w523063 _ _ _ ?_)
  rw [one_mul]
  exact he
theorem w279056 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (x y: F) :
    w (jjImpl D δ (-x) (-y)) ≤ size D w δ x y := by
  have hL9: w (jjImpl D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx: w (subringIdentity D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy: w (subringIdentity D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [w083579]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ hL9 ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1*size D w δ x y := mul_le_mul' (w878351 w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1*size D w δ x y := mul_le_mul' (w878351 w δ hap x) hy
      _ = _ := one_mul _
theorem w228888 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr: BoundMaxOfFnData w δ q) (u: Fin 4 → F) :
    w (prodMemF D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3)^2 := by
  have hL9 := w279056 D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx: w (subringIdentity D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy: w (subringIdentity D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq: ∀ g, w (q g / g^2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact w523063 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold prodMemF natDegreeIdentity
  rw [neg_div, neg_div, w792327, w792327]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hL9 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1*size D w δ (u 1 / u 3) (u 2 / u 3)^2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1*size D w δ (u 1 / u 3) (u 2 / u 3)^2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy
theorem w789433 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j k l: Fin 4)
    (hP: ∏ m, u m = u k*u l*(u i*u j)) (hN: maxCoordinateValuation w u ≠ 0) :
    w (∏ m, u m)*w (subringIdentity D (u i / u j))^7 ≤ maxWronskianRatio D w u*maxCoordinateValuation w u^4 := by
  have e: pp D w u i j*maxCoordinateValuation w u^2 = w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp: pp D w u i j ≤ maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m)*w (subringIdentity D (u i / u j))^7
        = (w (u k)*w (u l))*(w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ maxCoordinateValuation w u^2*(pp D w u i j*maxCoordinateValuation w u^2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (w046069 w u k) (w046069 w u l)) le_rfl
    _ ≤ maxCoordinateValuation w u^2*(maxWronskianRatio D w u*maxCoordinateValuation w u^2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = maxWronskianRatio D w u*maxCoordinateValuation w u^4 := by
          rw [show (4: ℕ) = 2+2 from rfl, pow_add]; ac_rfl
theorem w781968 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F)
    (hN: maxCoordinateValuation w u ≠ 0) :
    w (∏ m, u m)*size D w δ (u 1 / u 3) (u 2 / u 3)^7 ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)*maxCoordinateValuation w u^4 := by
  have hL9: w (∏ m, u m)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)*maxCoordinateValuation w u^4 := by
    have e: matrixIdentityEqToP D w δ u*maxCoordinateValuation w u^4 =
        w (∏ m, u m)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 := by
      unfold Arithmetic.LevelSeven.matrixIdentityEqToP
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (w789433 D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)) le_rfl)
  have hy := (w789433 D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)) le_rfl)
  unfold Arithmetic.LevelSeven.size
  rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact hL9
  · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy
theorem w051253: Val fun D u w δ q => w (u 0) = maxCoordinateValuation w u →
    isUnitIffEval w u (prodMemF D δ q u / u 0) ≤ max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)^14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN: maxCoordinateValuation w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := w781968 D w δ u hN
  have hH := w228888 D w δ q hap hfr u
  have inner: w ((∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0) ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)^2 := by
    rw [show (∏ i, u i)^2*(prodMemF D δ q u / u 0)^7 / u 0 =
        (∏ i, u i)^2*prodMemF D δ q u^7 / u 0^8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine w523063 _ _ _ ?_
    calc w (∏ i, u i)^2*w (prodMemF D δ q u)^7
          ≤ w (∏ i, u i)^2*(size D w δ (u 1 / u 3) (u 2 / u 3)^2)^7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i)*size D w δ (u 1 / u 3) (u 2 / u 3)^7)^2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)*maxCoordinateValuation w u^4)^2 := pow_le_pow_left' hS 2
      _ = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)^2*maxCoordinateValuation w u^8 := by
            rw [mul_pow, ← pow_mul]
  unfold Arithmetic.LevelSeven.isUnitIffEval
  calc _ ≤ (max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)^2)^7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]
theorem w596274 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g: F): w (δ (-g)+δ g) ≤ w (2: F)*w g := by
  have h0: δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e: δ (-g)+δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h
theorem w925883 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have e: jjImpl D δ (-x) (-y) = jjImpl D δ x y+(-((δ (-x)+δ x) / (2*x))*subringIdentity D y +
      (δ (-y)+δ y) / (2*y)*subringIdentity D x) := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  have w503105: w (2: F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k: ∀ z: F, z ≠ 0 → w ((δ (-z)+δ z) / (2*z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero w503105 ((Valuation.ne_zero_iff w).2 hz)))]
    exact w596274 w δ hap z
  have hR: w (-((δ (-x)+δ x) / (2*x))*subringIdentity D y+(δ (-y)+δ y) / (2*y)*subringIdentity D x) ≤
      max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)
theorem w018264 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q)
    (g h: F) (hg: g ≠ 0) (hL36: h ≠ 0) :
    w (natDegreeIdentity D δ q g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))^2 := by
  have hq: ∀ f: F, f ≠ 0 → w (q f / f^2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj: w (jjImpl D δ g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    le_max_left _ _
  have hL11: w (subringIdentity D g) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hL28: w (subringIdentity D h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' hL28 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h hL36)).trans (pow_le_pow_left' hL11 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' hL11 hL28
theorem w099630 {F: Type} [Field F] (w: Valuation F Γ) {X Y: F} (Z: F)
    (e: X = Y*Z) (hL5: w Z ≤ 1): w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' hL5
theorem w466036 {F: Type} [Field F] (w: Valuation F Γ) (c T1 w074002: F) (M: Γ)
    (h1: w (c*T1^7) ≤ M) (h2: w (c*w074002^7) ≤ M): w (c*(T1+w074002)^7) ≤ M := by
  rcases le_total (w T1) (w w074002) with h | h
  · have hs: w (T1+w074002) ≤ w w074002 := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs: w (T1+w074002) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
theorem w503374: Val fun D u w δ q => w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2))^14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' hL4
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hL3: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2: w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have hL229: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have hL26: w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hL229), hL4]
    exact w046069 w u 0
  have h13: w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hL229), hL4]
    exact w046069 w u 1
  have h32: w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', hL4]
  have hpp: ∀ i j, pp D w u i j = w (u i*u j*subringIdentity D (u i / u j)^7 / u 3^2) := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [Valuation.map_div, Valuation.map_pow, hL4]
  have hep: ∀ i j, w (u i*u j*subringIdentity D (u i / u j)^7 / u 3^2) ≤ maxWronskianRatio D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0: (Equiv.swap (0: Fin 4) 2) 0 = 2 := by decide
  have hs1: (Equiv.swap (0: Fin 4) 2) 1 = 1 := by decide
  have hL73: (Equiv.swap (0: Fin 4) 2) 2 = 0 := by decide
  have hL277: (Equiv.swap (0: Fin 4) 2) 3 = 3 := by decide
  have hjk: matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0*u 1*u 2*u 3*jjImpl D δ (u 1 / u 3) (u 0 / u 3)^7 / u 3^4) := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    rw [w641135, Valuation.map_div (x := u 0*u 1*u 2*u 3*_), Valuation.map_pow, hL4]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, hL73, hL277]
    ring_nf
  have hL109: prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [prodMemF, Function.comp_apply, hs1, hL73, hL277]
  have hL135: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hH: w (prodMemF D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3))))^2 := by
    rw [hL109]
    refine (w018264 D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, hL135, hL135]
    exact max_le (w925883 D w δ hap hL3 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold isUnitIffEval
  rw [show (14: ℕ) = 2*7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have hL347: ∀ E: F, (∏ i, u i)^2*E^7 / u 0 =
      u 0*u 1^2*u 2^2*u 3^2*E^7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [hL347]
  apply w466036
  ·
    have e1: u 0*u 1^2*u 2^2*u 3^2 *
        (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2)^7 =
        u 0*u 1^2*u 2^2*u 3^2*u 0^7 / u 2^14 *
        prodMemF D δ q (u ∘ Equiv.swap 0 2)^7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1: ∀ Z: F, w (u 0*u 1^2*u 2^2*u 3^2*u 0^7 / u 2^14*Z^14) ≤
        max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2))^2 →
        w (u 0*u 1^2*u 2^2*u 3^2*u 0^7 / u 2^14)*(w Z^2)^7 ≤
        max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2))^2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine w099630 w ((u 0 / u 3)^6*(u 3 / u 2)^14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' hL26 6) (pow_le_one' h32 14)
    · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine w099630 w ((u 0 / u 3)^8*(u 3 / u 2)^12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' hL26 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine w099630 w ((u 0 / u 3)^6*(u 1 / u 3)^2*(u 3 / u 2)^12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' hL26 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2: u 0*u 1^2*u 2^2*u 3^2*(subringIdentity D (u 1 / u 3)*gam D u / u 2)^7
        = u 0*u 1^2*u 2^2*u 3^2*subringIdentity D (u 1 / u 3)^7 / u 2^7*gam D u^7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG: w (gam D u) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      unfold gam
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2: ∀ (Z: F) (T: Γ), w (u 0*u 1^2*u 2^2*u 3^2 *
        subringIdentity D (u 1 / u 3)^7 / u 2^7*Z^7) ≤ T →
        w (u 0*u 1^2*u 2^2*u 3^2*subringIdentity D (u 1 / u 3)^7 / u 2^7)*w Z^7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine w099630 w ((u 3 / u 2)^5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine w099630 w (u 0 / u 3*(u 1 / u 3)*(u 3 / u 2)^6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' hL26 h13) (pow_le_one' h32 6)
theorem w071038: w775528 fun {_ F} _ _ _ D u => ∀ δ q: F → F,
    gam_3 D δ q u = (((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2 +
      q (-u 1 / u 3) / (-u 1 / u 3)^2*D ((u 0+u 1) / u 3)^2 +
      q ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)^2 +
      (u 0+u 1) / u 3*subringIdentity D (-u 1 / u 3)*D ((u 0+u 1) / u 3) +
      u 0 / u 3*subringIdentity D (-u 1 / u 3)*subringIdentity D (u 0 / u 1)) / (u 2 / u 3)^2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hL15: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb: 1+(u 0+u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold gam_3
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold natDegreeIdentity subringIdentity
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring
theorem w693140 {a b c d: Γ} (h1: a ≤ b) (h2: c ≤ d): a*c ≤ b*d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)
theorem w107031 {x y k: Γ} (hk: k ≠ 0) (h: x*k ≤ y*k): x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h
theorem w515663 {a c M s t: Γ} (hst: s ≤ t) (h: c^4*t^7 ≤ M*a^4) :
    c^4*s^7 ≤ M*a^4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h
theorem w016678 {a b c: Γ} (hba: b ≤ a) (hbc: b ≤ c) (i: ℕ) (hi: i ≤ 7) :
    b^7 ≤ a^i*c^(7 - i) := by
  have e: b^7 = b^i*b^(7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact w693140 (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)
theorem w759184 {a c N b e hL2 s Z: Γ} (hN: N = max a c) (hs: s*N = min a c)
    (hba: b ≤ a) (hbc: b ≤ c) (hL20: a*c*hL2^7 ≤ e*N^2)
    (hL5: Z*s^5*N^7 = b^7*e^2) :
    (a*c*hL2^7)^2*b^14 ≤ Z*a^4*(a^2*c^12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a*c*hL2^7)^2*b^14 ≤ (e*a^2)^2*b^14 :=
          mul_le_mul_left (pow_le_pow_left' hL20 2) _
      _ = Z*s^5*a^7*(a^4*b^7) := by
          rw [hL5]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z*a^4*((s*a)^5*(a^2*b^7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z*a^4*(c^5*(a^2*b^7)) := by rw [hs]
      _ ≤ Z*a^4*(c^5*(a^2*c^7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z*a^4*(a^2*c^12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have hL111 := w016678 hba hbc 1 (by norm_num)
    calc (a*c*hL2^7)^2*b^14 ≤ (e*c^2)^2*b^14 :=
          mul_le_mul_left (pow_le_pow_left' hL20 2) _
      _ = Z*s^5*c^7*(c^4*b^7) := by
          rw [hL5]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z*((s*c)^5*(c^6*b^7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z*(a^5*(c^6*b^7)) := by rw [hs]
      _ ≤ Z*(a^5*(c^6*(a^1*c^(7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hL111 _) _) _
      _ = Z*a^4*(a^2*c^12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
theorem w532692 {a c N b e hL2 s Z M t: Γ} (ha: a ≠ 0) (hc: c ≠ 0) (hN: N = max a c)
    (hs: s*N = min a c) (hba: b ≤ a) (hbc: b ≤ c) (hL20: a*c*hL2^7 ≤ e*N^2)
    (hL5: Z*s^5*N^7 = b^7*e^2) (hL42: Z ≤ M) (ht: c^2*t ≤ b^2*hL2^2) :
    c^4*t^7 ≤ M*a^4 := by
  apply w107031 (k := a^2*c^12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c^4*t^7*(a^2*c^12) = (c^2*t)^7*(a^2*c^2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b^2*hL2^2)^7*(a^2*c^2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a*c*hL2^7)^2*b^14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z*a^4*(a^2*c^12) := w759184 hN hs hba hbc hL20 hL5
    _ ≤ M*a^4*(a^2*c^12) := mul_le_mul_left (mul_le_mul_left hL42 _) _
theorem w290116 {a c N b e n hL22 hL2 hL6 s Z M t: Γ} (ha: a ≠ 0) (hc: c ≠ 0)
    (hN: N = max a c) (hs: s*N = min a c) (hba: b ≤ a) (hbc: b ≤ c) (hL0: n ≤ e)
    (hL53: a^2*hL22^7 ≤ n*N^2) (H23: c^2*hL6^7 ≤ n*N^2)
    (hL20: a*c*hL2^7 ≤ e*N^2) (hL94: c*hL6 ≤ max (b*hL2) (a*hL22))
    (hL5: Z*s^5*N^7 = b^7*e^2) (hM1: e*n ≤ M) (hL42: Z ≤ M)
    (ht: t ≤ hL6^2): c^4*t^7 ≤ M*a^4 := by
  refine w515663 ht ?_
  have hT := w759184 hN hs hba hbc hL20 hL5
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c^4*(hL6^2)^7 = (c^2*hL6^7)^2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n*a^2)^2 := pow_le_pow_left' H23 2
      _ = n*n*a^4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M*a^4 := mul_le_mul_left ((mul_le_mul_left hL0 _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 hL94 with h | h
    · apply w107031 (k := a^2*c^12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c^4*(hL6^2)^7*(a^2*c^12) = (c*hL6)^14*(a^2*c^2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b*hL2)^14*(a^2*c^2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a*c*hL2^7)^2*b^14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z*a^4*(a^2*c^12) := hT
        _ ≤ M*a^4*(a^2*c^12) := mul_le_mul_left (mul_le_mul_left hL42 _) _
    · apply w107031 (k := c^10) (pow_ne_zero _ hc)
      calc c^4*(hL6^2)^7*c^10 = (c*hL6)^14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a*hL22)^14 := pow_le_pow_left' h 14
        _ = (a^2*hL22^7)^2*a^10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n*c^2)^2*a^10 := mul_le_mul_left (pow_le_pow_left' hL53 2) _
        _ = n*(a^6*c^4)*(n*a^4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e*(c^6*c^4)*(n*a^4) :=
          mul_le_mul_left (w693140 hL0 (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e*n*a^4*c^10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M*a^4*c^10 := mul_le_mul_left (mul_le_mul_left hM1 _) _
theorem w441638 {a c N b e n hL2 hL6 M t: Γ} (ha: a ≠ 0) (hc: c ≠ 0)
    (hN: N = max a c) (hba: b ≤ a) (hbc: b ≤ c)
    (H23: c^2*hL6^7 ≤ n*N^2) (hL20: a*c*hL2^7 ≤ e*N^2) (hM1: e*n ≤ M)
    (ht: c*t ≤ b*hL2*hL6): c^4*t^7 ≤ M*a^4 := by
  apply w107031 (k := a*c^10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key: c^4*t^7*(a*c^10) ≤ a*c*hL2^7*(c^2*hL6^7)*(b^7*c^4) :=
    calc c^4*t^7*(a*c^10) = (c*t)^7*(a*c^7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b*hL2*hL6)^7*(a*c^7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a*c*hL2^7*(c^2*hL6^7)*(b^7*c^4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have hL111 := w016678 hba hbc 1 (by norm_num)
    calc a*c*hL2^7*(c^2*hL6^7)*(b^7*c^4)
        ≤ e*a^2*(n*a^2)*(a^1*c^(7 - 1)*c^4) :=
          w693140 (w693140 hL20 H23) (mul_le_mul_left hL111 _)
      _ = e*n*a^4*(a*c^10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have hL111 := w016678 hba hbc 5 (by norm_num)
    calc a*c*hL2^7*(c^2*hL6^7)*(b^7*c^4)
        ≤ e*c^2*(n*c^2)*(a^5*c^(7 - 5)*c^4) :=
          w693140 (w693140 hL20 H23) (mul_le_mul_left hL111 _)
      _ = e*n*a^4*(a*c^10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
theorem w879640 {a c N b e n hL22 hL2 hL6 s Z M t: Γ} (ha: a ≠ 0) (hc: c ≠ 0)
    (hN: N = max a c) (hs: s*N = min a c) (hL53: a^2*hL22^7 ≤ n*N^2)
    (H23: c^2*hL6^7 ≤ n*N^2) (hL20: a*c*hL2^7 ≤ e*N^2)
    (hL192: a*hL22 ≤ max (b*hL2) (c*hL6)) (hL5: Z*s^5*N^7 = b^7*e^2)
    (hM1: e*n ≤ M) (hL42: Z ≤ M) (ht: c*t ≤ a*hL2*hL22) :
    c^4*t^7 ≤ M*a^4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 hL192 with h | h
    · apply w107031 (k := a^2*c^9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c^4*t^7*(a^2*c^9) = (c*t)^7*(a^2*c^6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a*hL2*hL22)^7*(a^2*c^6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a*hL22)^7*(hL2^7*a^2*c^6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b*hL2)^7*(hL2^7*a^2*c^6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a*c*hL2^7)^2*(b^7*c^4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e*a^2)^2*(b^7*c^4) := mul_le_mul_left (pow_le_pow_left' hL20 2) _
        _ = Z*s^5*a^7*(a^4*c^4) := by
          rw [hL5]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z*a^4*((s*a)^5*(a^2*c^4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z*a^4*(c^5*(a^2*c^4)) := by rw [hs]
        _ = Z*a^4*(a^2*c^9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M*a^4*(a^2*c^9) := mul_le_mul_left (mul_le_mul_left hL42 _) _
    · apply w107031 (k := a*c^10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c^4*t^7*(a*c^10) = (c*t)^7*(a*c^7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a*hL2*hL22)^7*(a*c^7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a*hL22)^7*(hL2^7*a*c^7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c*hL6)^7*(hL2^7*a*c^7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a*c*hL2^7*(c^2*hL6^7)*(c*c^10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e*a^2*(n*a^2)*(a*c^10) :=
          w693140 (w693140 hL20 H23) (mul_le_mul_left hca _)
        _ = e*n*a^4*(a*c^10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M*a^4*(a*c^10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply w107031 (k := c^7) (pow_ne_zero _ hc)
    calc c^4*t^7*c^7 = (c*t)^7*c^4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a*hL2*hL22)^7*c^4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a*c*hL2^7*(a^2*hL22^7)*(a^4*c^3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e*c^2*(n*c^2)*(a^4*c^3) :=
          mul_le_mul_left (w693140 hL20 hL53) _
      _ = e*n*a^4*c^7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M*a^4*c^7 := mul_le_mul_left (mul_le_mul_left hM1 _) _
theorem w957758 {a c N b e n hL22 hL2 hL6 s Z M t j maxNonnegative: Γ} (ha: a ≠ 0) (hc: c ≠ 0)
    (hN: N = max a c) (hs: s*N = min a c) (hba: b ≤ a) (hbc: b ≤ c) (hL0: n ≤ e)
    (hL53: a^2*hL22^7 ≤ n*N^2) (H23: c^2*hL6^7 ≤ n*N^2)
    (hL20: a*c*hL2^7 ≤ e*N^2) (hL94: c*hL6 ≤ max (b*hL2) (a*hL22))
    (hL5: Z*s^5*N^7 = b^7*e^2) (hjs: maxNonnegative = a^2*c^2*j^7*N^3)
    (hM1: e*n ≤ M) (hL42: Z ≤ M) (hL393: maxNonnegative^2 ≤ M)
    (ht: t ≤ max (j*a) hL6^2): c^4*t^7 ≤ M*a^4 := by
  rcases max_choice (j*a) hL6 with h | h <;> rw [h] at ht
  · have haN: a ≤ N := hN ▸ le_max_left a c
    calc c^4*t^7 ≤ c^4*((j*a)^2)^7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c^4*j^14*a^8*a^6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c^4*j^14*a^8*N^6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = maxNonnegative^2*a^4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M*a^4 := mul_le_mul_left hL393 _
  · exact w290116 ha hc hN hs hba hbc hL0 hL53 H23 hL20 hL94 hL5 hM1 hL42 ht
theorem w043122 {a c t M: Γ} (ha: a ≠ 0) (h: c^4*t^7 ≤ M*a^4) :
    (a*a*c*c)^2*(t / a)^7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a*a*c*c)^2*t^7 = a^4*(c^4*t^7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a^4*(M*a^4) := mul_le_mul_right h _
    _ = M*a*a^7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
theorem w821955 {F: Type} [Field F] (w: Valuation F Γ) {a c M: Γ} {x y: F}
    (hx: c^4*w x^7 ≤ M*a^4) (hy: c^4*w y^7 ≤ M*a^4) :
    c^4*w (x+y)^7 ≤ M*a^4 := by
  rcases le_total (w x) (w y) with h | h
  · exact w515663 ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact w515663 ((w.map_add x y).trans (max_le le_rfl h)) hx
theorem w380664 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g / h) = D g / g - D h / h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w687363 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w915410 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g: F} (hg: g ≠ 0): D g = g*subringIdentity D g := by
  unfold subringIdentity
  rw [mul_div_cancel₀ _ hg]
theorem w304771 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) {x b: F} (hx: x ≠ 0) (hb: b ≠ 0) (h2: (2: F) ≠ 0) :
    jjImpl D δ (-x) b = jjImpl D δ x b - (δ (-x)+δ x) / 2*D b / x / b := by
  unfold jjImpl symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring
theorem w140516: w851393 → v652425 → Val fun D u w δ q => CondSuccCondition D w u →
    isUnitIffEval w u ((((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2 +
      q (-u 1 / u 3) / (-u 1 / u 3)^2*D ((u 0+u 1) / u 3)^2 +
      q ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)^2 +
      (u 0+u 1) / u 3*subringIdentity D (-u 1 / u 3)*D ((u 0+u 1) / u 3) +
      u 0 / u 3*subringIdentity D (-u 1 / u 3)*subringIdentity D (u 0 / u 1)) / (u 2 / u 3)^2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr w993545
  obtain ⟨-, hb1, w924906⟩ := id w993545
  have hL0 := hu.ne
  have hL127: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL3: (2: F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero: (2: K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1: w (u 1) = w (u 0) := by
    have e: u 0 = (u 0+u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0+u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have w503105: w (u 2) = w (u 3) := by
    have e: u 2 = -(u 0+u 1) + -u 3 := by linear_combination hL127
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0+u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0: w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 0)
  have hc0: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 3)
  have hL90: maxCoordinateValuation w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := w226919 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, w503105]
    · exact max_le (w046069 w u 0) (w046069 w u 3)
  have hL10: maxCoordinateValuation w u ≠ 0 := by
    rw [hL90]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp: ∀ i j, w (u i*u j*subringIdentity D (u i / u j)^7) = Arithmetic.LevelSeven.pp D w u i j*maxCoordinateValuation w u^2 :=
    fun i j => by
      unfold Arithmetic.LevelSeven.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hL10)).symm
  have hep: ∀ i j, Arithmetic.LevelSeven.pp D w u i j ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hL225: Arithmetic.LevelSeven.pairedWronskianRatio D w u ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    exact max_le (hep 0 1) (hep 2 3)
  have hL53: w (u 0)^2*w (subringIdentity D (u 0 / u 1))^7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u*maxCoordinateValuation w u^2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _) _
  have H23: w (u 3)^2*w (subringIdentity D (u 2 / u 3))^7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u*maxCoordinateValuation w u^2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, w503105] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_right _ _) _
  have hL20: w (u 0)*w (u 3)*w (subringIdentity D (u 1 / u 3))^7 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u*maxCoordinateValuation w u^2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have hL13: smallerPairValuationRatio w u*maxCoordinateValuation w u = min (w (u 0)) (w (u 3)) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hw1, w503105, max_self, max_self]
    exact div_mul_cancel₀ _ hL10
  have hL55: smallerPairValuationRatio w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hL13
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at hL13
    · exact ha0 hL13.symm
    · exact hc0 hL13.symm
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hL127, map_zero]
  have w759487: (u 0+u 1)*subringIdentity D (u 1 / u 3)+u 0*subringIdentity D (u 0 / u 1) +
      u 2*subringIdentity D (u 2 / u 3) = 0 := by
    have h0 := hL0 0
    have h1 := hL0 1
    have h2' := hL0 2
    have h3 := hL0 3
    rw [w380664 D h1 h3, w380664 D h0 h1, w380664 D h2' h3]
    calc (u 0+u 1)*(D (u 1) / u 1 - D (u 3) / u 3)+u 0*(D (u 0) / u 0 - D (u 1) / u 1) +
          u 2*(D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0)+D (u 1)+D (u 2) - (u 0+u 1+u 2)*(D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0)+D (u 1)+D (u 2)+u 3*(D (u 3) / u 3) := by
          rw [show u 0+u 1+u 2 = -u 3 by linear_combination hL127]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have hL192: w (u 0)*w (subringIdentity D (u 0 / u 1)) ≤
      max (w (u 0+u 1)*w (subringIdentity D (u 1 / u 3))) (w (u 3)*w (subringIdentity D (u 2 / u 3))) := by
    have e: u 0*subringIdentity D (u 0 / u 1) =
        -((u 0+u 1)*subringIdentity D (u 1 / u 3)+u 2*subringIdentity D (u 2 / u 3)) := by linear_combination w759487
    rw [← w503105, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hL94: w (u 3)*w (subringIdentity D (u 2 / u 3)) ≤
      max (w (u 0+u 1)*w (subringIdentity D (u 1 / u 3))) (w (u 0)*w (subringIdentity D (u 0 / u 1))) := by
    have e: u 2*subringIdentity D (u 2 / u 3) =
        -((u 0+u 1)*subringIdentity D (u 1 / u 3)+u 0*subringIdentity D (u 0 / u 1)) := by linear_combination w759487
    rw [← w503105, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u =
      w (u 0)^2*w (u 3)^2*w (nonnegativeMaxNonnegative D δ u)^7*maxCoordinateValuation w u^3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    simp only [w993545, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, w503105]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have hL5: (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5*smallerPairValuationRatio w u^5 *
      maxCoordinateValuation w u^7 = w (u 0+u 1)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 hL55), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 hL10)]
  have hL368: δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0: u 1 / u 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL426: (u 0+u 1) / u 3 ≠ 0 := div_ne_zero hbe (hL0 3)
  have hL78: w (u 2 / u 3) = 1 := by rw [map_div₀, w503105, div_self hc0]
  have hL197: D ((u 0+u 1) / u 3) = -D (u 2 / u 3) := by
    have e: (u 0+u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [hL0 3]
      linear_combination hL127
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hL174: w (D ((u 0+u 1) / u 3)) = w (subringIdentity D (u 2 / u 3)) := by
    rw [hL197, Valuation.map_neg, w915410 D (div_ne_zero (hL0 2) (hL0 3)), map_mul, hL78,
      one_mul]
  have hom: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, w687363]
  have hwb: w ((u 0+u 1) / u 3) = w (u 0+u 1) / w (u 3) := map_div₀ _ _ _
  have hL296: 0 < w (2: F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL3)
  have hL43: w ((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3)) ≤
      max (w (nonnegativeMaxNonnegative D δ u)*w (u 0)) (w (subringIdentity D (u 2 / u 3))) := by
    have e: (u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3) = nonnegativeMaxNonnegative D δ u*u 1 -
        (δ (-(u 1 / u 3))+δ (u 1 / u 3)) / 2*D ((u 0+u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, w304771 D δ hx0 hL426 hL3, mul_sub]
      unfold nonnegativeMaxNonnegative
      congr 1
      · field_simp [hL0 1, hL0 3]
      · field_simp [hL0 1, hL0 3, hbe]
    have hs: w (δ (-(u 1 / u 3))+δ (u 1 / u 3)) ≤ w 2*w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, hL368, Valuation.map_neg, max_self] at h
      have e' : (0: F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3))+δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have hL292: w ((δ (-(u 1 / u 3))+δ (u 1 / u 3)) / 2*D ((u 0+u 1) / u 3) / (u 1 / u 3)) ≤
        w (subringIdentity D (u 2 / u 3)) := by
      have hx: w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh: w ((δ (-(u 1 / u 3))+δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ hL296, mul_comm]
        exact hs
      rw [map_div₀, map_mul, hL174, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl hL292)
  have h1: w (u 3)^4 *
      w (((u 0+u 1) / u 3*jjImpl D δ (-u 1 / u 3) ((u 0+u 1) / u 3))^2)^7 ≤
      max (max (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u^2)*w (u 0)^4 := by
    rw [map_pow]
    exact w957758 ha0 hc0 hL90 hL13 (le_of_lt (hw1 ▸ hb1)) (le_of_lt w924906) hL225 hL53 H23 hL20 hL94
      hL5 hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' hL43 2)
  set M := max (max (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u^2) with hM
  have hM1: Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have hL42: (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba: w (u 0+u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc: w (u 0+u 1) ≤ w (u 3) := le_of_lt w924906
  have h2' : w (u 3)^4*w (q (-u 1 / u 3) / (-u 1 / u 3)^2*D ((u 0+u 1) / u 3)^2)^7 ≤
      M*w (u 0)^4 := by
    have hL61: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hL0 1)) (hL0 3)
    have hq: w (q (-u 1 / u 3) / (-u 1 / u 3)^2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 hL61)))]
      exact hfr.bound _
    refine w290116 ha0 hc0 hL90 hL13 hba hbc hL225 hL53 H23 hL20 hL94 hL5 hM1 hL42 ?_
    rw [map_mul, map_pow, hL174]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3: w (u 3)^4*w (q ((u 0+u 1) / u 3)*subringIdentity D (-u 1 / u 3)^2)^7 ≤
      M*w (u 0)^4 := by
    refine w532692 ha0 hc0 hL90 hL13 hba hbc hL20 hL5 hL42 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3)^2*w (q ((u 0+u 1) / u 3)) ≤ w (u 3)^2*w ((u 0+u 1) / u 3)^2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0+u 1)^2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4: w (u 3)^4*w ((u 0+u 1) / u 3*subringIdentity D (-u 1 / u 3)*D ((u 0+u 1) / u 3))^7 ≤
      M*w (u 0)^4 := by
    refine w441638 ha0 hc0 hL90 hba hbc H23 hL20 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, hL174, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5: w (u 3)^4*w (u 0 / u 3*subringIdentity D (-u 1 / u 3)*subringIdentity D (u 0 / u 1))^7 ≤
      M*w (u 0)^4 := by
    refine w879640 ha0 hc0 hL90 hL13 hL53 H23 hL20 hL192 hL5 hM1 hL42 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    w821955 w (w821955 w (w821955 w (w821955 w h1 h2') h3) h4) h5
  have hL395: M^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    rcases max_choice (max (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u^2) with h | h <;> rw [hM, h]
    · rcases max_choice (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, w503105, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (w043122 ha0 hX) 7) hL395
theorem w975641 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
theorem w379135 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h
theorem w236560 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, w975641 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (w379135 w δ hap)
theorem w298849 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (h2: (2: F) ≠ 0) (c z: F)
    (hc: c ≠ 0) (hz: z ≠ 0) (hL158: D c = 0) (hwc: w c = 1) (hδ: w (δ c) ≤ w 2) :
    w (jjImpl D δ c z) ≤ w (subringIdentity D z) := by
  have e: jjImpl D δ c z = δ c / (2*c)*subringIdentity D z := by
    unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol subringIdentity
    rw [hL158]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos: 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2*w (subringIdentity D z) ≤ 1*w (subringIdentity D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (subringIdentity D z) := one_mul _
theorem w322153 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (x y z: F) (hx: x ≠ 0) (hy: y ≠ 0) (hz: z ≠ 0) :
    w (jjImpl D δ (x*y) z - jjImpl D δ x z - jjImpl D δ y z) ≤ w (subringIdentity D z) := by
  have e: jjImpl D δ (x*y) z - jjImpl D δ x z - jjImpl D δ y z =
      (δ (x*y) - x*δ y - y*δ x) / (2*(x*y))*subringIdentity D z := by
    unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos: 0 < w (2*(x*y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1*w (subringIdentity D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (subringIdentity D z) := one_mul _
theorem w559101 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (x y: F): jjImpl D δ x y = -jjImpl D δ y x := by
  unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol
  rw [mul_comm y x]
  ring
theorem w803912 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (x: F): jjImpl D δ x x = 0 := by
  unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol
  simp
theorem w325509 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w090959 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w009067 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) (m: Γ)
    (h: w (x - y) ≤ m): w x ≤ max (w y) m := by
  have e: x = y+(x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)
theorem w507260 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (-1*g) (-1*h) - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have hn1: (-1: F) ≠ 0 := by norm_num
  have hY: -1*h ≠ 0 := mul_ne_zero hn1 hh
  have hD1: D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1: w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := w236560 w δ hap
  have ho: w (subringIdentity D (-1*h)) = w (subringIdentity D h) := by rw [neg_one_mul, w325509]
  have d1 := w322153 D w δ hap h2 (-1) g (-1*h) hn1 hg hY
  have c1 := w298849 D w δ h2 (-1) (-1*h) hn1 hY hD1 hw1 hδ1
  have d2 := w322153 D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := w298849 D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := w559101 D δ g (-1*h)
  have a2 := w559101 D δ h g
  rw [ho] at d1 c1
  have e: jjImpl D δ (-1*g) (-1*h) - jjImpl D δ g h =
      (jjImpl D δ (-1*g) (-1*h) - jjImpl D δ (-1) (-1*h) - jjImpl D δ g (-1*h)) +
        jjImpl D δ (-1) (-1*h) - (jjImpl D δ (-1*h) g - jjImpl D δ (-1) g - jjImpl D δ h g) -
        jjImpl D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)
theorem w383845 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (-1*g⁻¹) (h*g⁻¹)+jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have hn1: (-1: F) ≠ 0 := by norm_num
  have hgi: g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW: h*g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1: D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1: w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hL304: w (1: F) = 1 := map_one w
  have hL11: subringIdentity D g⁻¹ = -subringIdentity D g := by
    have := w090959 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0: subringIdentity D (1: F) = 0 := by unfold subringIdentity; simp
    linear_combination -this+h0
  have hL423: w (subringIdentity D g⁻¹) = w (subringIdentity D g) := by rw [hL11, Valuation.map_neg]
  have hL214: w (subringIdentity D (h*g⁻¹)) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
    rw [w090959 D h g⁻¹ hh hgi, hL11, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := w322153 D w δ hap h2 (-1) g⁻¹ (h*g⁻¹) hn1 hgi hW
  have hL154 := w298849 D w δ h2 (-1) (h*g⁻¹) hn1 hW hD1 hw1
    (w236560 w δ hap)
  have A2 := w322153 D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have hL195 := w322153 D w δ hap h2 g⁻¹ g h hgi hg hh
  have hL299 := w298849 D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) hL304
    (w379135 w δ hap)
  have s1 := w559101 D δ g⁻¹ (h*g⁻¹)
  have s2 := w559101 D δ h g⁻¹
  have hL63 := w803912 D δ g⁻¹
  have hL117: jjImpl D δ (g⁻¹*g) h = jjImpl D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [hL423] at A2
  have e: jjImpl D δ (-1*g⁻¹) (h*g⁻¹)+jjImpl D δ g h =
      (jjImpl D δ (-1*g⁻¹) (h*g⁻¹) - jjImpl D δ (-1) (h*g⁻¹) - jjImpl D δ g⁻¹ (h*g⁻¹)) +
        jjImpl D δ (-1) (h*g⁻¹) - (jjImpl D δ (h*g⁻¹) g⁻¹ - jjImpl D δ h g⁻¹ - jjImpl D δ g⁻¹ g⁻¹) +
        jjImpl D δ 1 h - (jjImpl D δ (g⁻¹*g) h - jjImpl D δ g⁻¹ h - jjImpl D δ g h) := by
    linear_combination s1 - s2 - hL63+hL117
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans hL214
  · exact hL154.trans hL214
  · exact A2.trans (le_max_left _ _)
  · exact hL299.trans (le_max_right _ _)
  · exact hL195.trans (le_max_right _ _)
theorem w979810 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hfr: BoundMaxOfFnData w δ q) (g h: F)
    (hg: g ≠ 0) (hh: h ≠ 0) (m: Γ) (hj: w (jjImpl D δ g h) ≤ m) (hgm: w (subringIdentity D g) ≤ m)
    (hL273: w (subringIdentity D h) ≤ m): w (natDegreeIdentity D δ q g h) ≤ m^2 := by
  have hq: ∀ x: F, x ≠ 0 → w (q x / x^2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq: ∀ x: F, w x ≤ m → w (x^2) ≤ m^2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ hL273)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm hL273
theorem w939055 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hsum: ∑ i, v i = 0) (h0: w (v 0) = maxCoordinateValuation w v)
    (hn: ¬ (w (v 0+v 1) < w (v 1) ∧ w (v 0+v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0+v 1) := by
  have hle: ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ w046069 w v k
  have e: v 0+v 1 = -(v 2+v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb: w (v 0+v 1) < w (v 1)
    · have h3: w (v 3) ≤ w (v 0+v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0+v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))
theorem w406117 (p c e n: Γ) (hpe: p ≤ e) (hpn: p ≤ n) (hc: c ≤ 1) :
    p^2*c^2 ≤ e*n := by
  calc p^2*c^2 ≤ p^2*1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p*p := by rw [mul_one, sq]
    _ ≤ e*n := mul_le_mul' hpe hpn
theorem w169595 (p c e s b: Γ) (hs: s ≠ 0) (hp: p ≤ e) (hc: c ≤ s) (hb: s ≤ b) :
    p^2*c^2 ≤ b^7*e^2 / s^5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p^2*c^2*s^5 ≤ e^2*s^2*s^5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s^7*e^2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b^7*e^2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl
theorem w941681 (X A B C J: Γ) (h: X ≤ max (max A B) (J^2)) :
    X^7 ≤ max (max (A^7) (B^7)) (max C (J^14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J^14 = (J^2)^7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7
theorem w755314: w851393 → v652425 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) = maxCoordinateValuation w u →
    isUnitIffEval w u (prodMemF D δ q u / u 0) ≤ maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have hL3: (2: F) ≠ 0 := by
    have e: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, map_ne_zero]
    exact two_ne_zero
  have hL0 := hu.ne
  have hL264: u 0 ≠ 0 := hL0 0
  have hL15: u 1 ≠ 0 := hL0 1
  have hL26: u 3 ≠ 0 := hL0 3
  have hg: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hL0 1)) (hL0 3)
  have hL122: -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hL0 2)) (hL0 3)
  have hom1: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, w325509]
  have hom2: subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by rw [neg_div, w325509]
  have hpp: ∀ a b, pp D w u a b = w (u a*u b*subringIdentity D (u a / u b)^7 / u 0^2) := by
    intro a b
    unfold Arithmetic.LevelSeven.pp
    rw [← h0, map_div₀, map_pow]
  have hL86: ∀ a b, pp D w u a b ≤ maxWronskianRatio D w u := by
    intro a b
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b): Fin 4 × Fin 4))
  have hL253: ∏ k, u k = u 0*u 1*u 2*u 3 := Fin.prod_univ_four u
  have hsplit: ∀ (x: F) (a b c: Fin 4), ∏ k, u k = u 0*u a*u b*u c →
      w ((∏ k, u k)^2*(x^2 / u 0)^7 / u 0) =
        w (u a*u b*x^7 / u 0^2)^2*w (u c / u 0)^2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1: ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 hL264))).2 (w046069 w u c)
  have hX: ∀ y: F, w (prodMemF D δ q u) ≤ w y →
      w ((∏ k, u k)^2*(prodMemF D δ q u / u 0)^7 / u 0) ≤
        w ((∏ k, u k)^2*(y / u 0)^7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have hL33: toFunInvFun i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hL177: SubMatrixRelEqCases D (toFunInvFun i u) := w274894 D u hu (Equiv.swap 1 i.succ)
  have hL31: maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := w641135 w u (Equiv.swap 1 i.succ)
  have hL69: maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := w847387 D w u (Equiv.swap 1 i.succ)
  have hL303: ∏ k, toFunInvFun i u k = ∏ k, u k := by
    simp only [toFunInvFun, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs: maxNonnegative D w δ (toFunInvFun i u) = matrixIdentityEqToP D w δ (toFunInvFun i u) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg (hnn i), if_pos (by rw [hL33, hL31, h0])]
  have hbe := w939055 w (toFunInvFun i u) hL177.eq (by rw [hL33, hL31, h0])
    (fun hb => hnn i ⟨hi.trans_eq hL69.symm, hb⟩)
  have hsne: smallerPairValuationRatio w (toFunInvFun i u) ≠ 0 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL177.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL177.ne 2)))
    · rw [hL31, ← h0]
      exact (Valuation.ne_zero_iff w).2 hL264
  have hL148: smallerPairValuationRatio w (toFunInvFun i u) ≤ w (toFunInvFun i u 0+toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs: ∀ c: Fin 4, w (u c) ≤ max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3)) →
      w (u c / u 0) ≤ smallerPairValuationRatio w (toFunInvFun i u) := by
    intro c hc
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [map_div₀, h0, ← hL31]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [hL33]
    exact le_max_of_le_left ((w046069 w u c).trans h0.symm.le)
  have hjk: matrixIdentityEqToP D w δ (toFunInvFun i u)^2 = w ((∏ k, u k)^2 *
      (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3)^2 / u 0)^7 / u 0) := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    rw [hL303, hL31, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have hL419: w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3)))
          (max (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3)))) ∧
      w ((∏ k, u k)^2*(subringIdentity D (-u 1 / u 3)^2 / u 0)^7 / u 0) ≤
        max (maxWronskianRatio D w u*pairedWronskianRatio D w (toFunInvFun i u))
          ((w (toFunInvFun i u 0+toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u))^7*maxWronskianRatio D w u^2 /
            smallerPairValuationRatio w (toFunInvFun i u)^5) ∧
      w ((∏ k, u k)^2*(subringIdentity D (-u 2 / u 3)^2 / u 0)^7 / u 0) ≤
        max (maxWronskianRatio D w u*pairedWronskianRatio D w (toFunInvFun i u))
          ((w (toFunInvFun i u 0+toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u))^7*maxWronskianRatio D w u^2 /
            smallerPairValuationRatio w (toFunInvFun i u)^5) := by
    have hL93 := hsplit (subringIdentity D (-u 1 / u 3)) 1 3 2 (by rw [hL253]; ring)
    have hL79 := hsplit (subringIdentity D (-u 2 / u 3)) 2 3 1 (by rw [hL253]; ring)
    have hL298: w (u 1*u 3*subringIdentity D (-u 1 / u 3)^7 / u 0^2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have hL354: w (u 2*u 3*subringIdentity D (-u 2 / u 3)^7 / u 0^2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [hL298] at hL93
    rw [hL354] at hL79
    rw [hL93, hL79]
    rcases (by fin_cases i <;> simp: i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1: toFunInvFun 0 u 1 = u 1 := rfl
      have c2: toFunInvFun 0 u 2 = u 2 := rfl
      have hL40: toFunInvFun 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, hL40, show u 1 / u 3 = -1*(-u 1 / u 3) by ring,
          show u 2 / u 3 = -1*(-u 2 / u 3) by ring]
        apply w009067
        rw [Valuation.map_sub_swap]
        exact w507260 D w δ hap hL3 _ _ hg hL122
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (hL86 1 3) (hcs 2 ?_) hL148)
        rw [c2, hL40]
        exact le_max_left _ _
      · refine le_max_of_le_left (w406117 _ _ _ _ (hL86 2 3) ?_ (hc1 1))
        unfold Arithmetic.LevelSeven.pairedWronskianRatio
        rw [w944059]
        exact le_max_right _ _
    · have c1: toFunInvFun 1 u 1 = u 2 := rfl
      have c2: toFunInvFun 1 u 2 = u 1 := rfl
      have hL40: toFunInvFun 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, hL40, show u 1 / u 3 = -1*(-u 1 / u 3) by ring,
          show u 2 / u 3 = -1*(-u 2 / u 3) by ring,
          w559101 D δ (-1*(-u 2 / u 3)), Valuation.map_neg]
        apply w009067
        rw [Valuation.map_sub_swap]
        exact w507260 D w δ hap hL3 _ _ hg hL122
      · refine le_max_of_le_left (w406117 _ _ _ _ (hL86 1 3) ?_ (hc1 2))
        unfold Arithmetic.LevelSeven.pairedWronskianRatio
        exact le_max_of_le_right (le_of_eq (w210832 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (hL86 2 3) (hcs 1 ?_) hL148)
        rw [c2, hL40]
        exact le_max_left _ _
    · have c1: toFunInvFun 2 u 1 = u 3 := rfl
      have c2: toFunInvFun 2 u 2 = u 2 := rfl
      have hL40: toFunInvFun 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, hL40, show u 3 / u 1 = -1*(-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3)*(-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (jjImpl D δ (-1*(-u 1 / u 3)⁻¹) _)]
        apply w009067
        rw [sub_neg_eq_add, add_comm]
        exact w383845 D w δ hap hL3 _ _ hg hL122
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (hL86 1 3) (hcs 2 ?_) hL148)
        rw [c2, hL40]
        exact le_max_left _ _
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (hL86 2 3) (hcs 1 ?_) hL148)
        rw [c2, hL40]
        exact le_max_right _ _
  obtain ⟨hL186, hL93, hL79⟩ := hL419
  have hm := w979810 D w δ q hfr _ _ hg hL122 _ hL186
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have hL109: prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← hL109] at hm
  have hL402: w ((∏ k, u k)^2*(prodMemF D δ q u / u 0)^7 / u 0) ≤
      max (max (maxWronskianRatio D w u*pairedWronskianRatio D w (toFunInvFun i u))
        ((w (toFunInvFun i u 0+toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u))^7*maxWronskianRatio D w u^2 /
          smallerPairValuationRatio w (toFunInvFun i u)^5)) (matrixIdentityEqToP D w δ (toFunInvFun i u)^2) := by
    rcases max_choice (w (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3)))
      (max (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans hL93)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans hL79)
  unfold Arithmetic.LevelSeven.isUnitIffEval Arithmetic.LevelSeven.maxNonnegative_2
  rw [hL69, hjs]
  exact w941681 _ _ _ _ _ hL402
theorem w824258 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w924491 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w095433 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hsum: ∑ i, u i = 0) (hL0: ∀ i, u i ≠ 0) :
    u 0*subringIdentity D (u 0 / u 3)+u 1*subringIdentity D (u 1 / u 3)+u 2*subringIdentity D (u 2 / u 3) = 0 := by
  have h4: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := hL0 3
  have e: ∀ k, u k*subringIdentity D (u k / u 3) = D (u k) - u k*D (u 3) / u 3 := by
    intro k
    have hk := hL0 k
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3*hD - D (u 3)*h4
theorem w111040 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    jjImpl D δ g h = δ g / (2*g)*subringIdentity D h - δ h / (2*h)*subringIdentity D g := by
  unfold jjImpl symbol subringIdentity
  field_simp
theorem w472794 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
theorem w243694 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ (g*h) / (2*(g*h)) - δ g / (2*g) - δ h / (2*h)) ≤ 1 := by
  have e: δ (g*h) / (2*(g*h)) - δ g / (2*g) - δ h / (2*h) =
      (δ (g*h) - g*δ h - h*δ g) / (2*g*h) := by
    field_simp
    ring
  have hp: 0 < w (2*g*h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h
theorem w901767 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g: F} (hg: g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2*g)) ≤ 1 := by
  have e: δ (-g) / (2 * -g) - δ g / (2*g) = (δ (g + -g) - δ g - δ (-g)) / (2*g) := by
    rw [add_neg_cancel, w472794 w δ hap]
    field_simp
    ring
  have hp: 0 < w (2*g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)
theorem w692641 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0): w (δ 1 / (2*1)) ≤ 1 := by
  have e: δ 1 / (2*1) = -(δ (1*1) - 1*δ 1 - 1*δ 1) / 2 := by
    field_simp
    ring
  have hp: 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1
theorem w835183 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {g: F} (hg: g ≠ 0) :
    w (δ g⁻¹ / (2*g⁻¹)+δ g / (2*g)) ≤ 1 := by
  have h1 := w243694 w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e: δ g⁻¹ / (2*g⁻¹)+δ g / (2*g) =
      δ 1 / (2*1) - (δ 1 / (2*1) - δ g / (2*g) - δ g⁻¹ / (2*g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (w692641 w δ hap h2) h1
theorem w925892 {F: Type} [Field F] (w: Valuation F Γ) {e x: F} (he: w e ≤ 1) :
    w (e*x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he
theorem w465974 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (-g) (-h) - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  rw [w111040 D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), w111040 D δ hg hh,
    w924491, w924491]
  have e: δ (-g) / (2 * -g)*subringIdentity D h - δ (-h) / (2 * -h)*subringIdentity D g -
      (δ g / (2*g)*subringIdentity D h - δ h / (2*h)*subringIdentity D g) =
      (δ (-g) / (2 * -g) - δ g / (2*g))*subringIdentity D h -
        (δ (-h) / (2 * -h) - δ h / (2*h))*subringIdentity D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((w925892 w (w901767 w δ hap h2 hg)).trans (le_max_left _ _))
    ((w925892 w (w901767 w δ hap h2 hh)).trans (le_max_right _ _))
theorem w333320 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ g⁻¹ (h / g)+jjImpl D δ g h) ≤ max (w (subringIdentity D (h / g))) (w (subringIdentity D g)) := by
  have hL126: subringIdentity D g⁻¹ = -subringIdentity D g := by
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have hL392: subringIdentity D (h / g) = subringIdentity D h - subringIdentity D g := by
    rw [div_eq_mul_inv, w824258 D hh (inv_ne_zero hg), hL126]
    ring
  have key: jjImpl D δ g⁻¹ (h / g)+jjImpl D δ g h =
      (δ g⁻¹ / (2*g⁻¹)+δ g / (2*g))*subringIdentity D (h / g) +
        ((δ (h*g⁻¹) / (2*(h*g⁻¹)) - δ h / (2*h) - δ g⁻¹ / (2*g⁻¹)) +
          (δ g⁻¹ / (2*g⁻¹)+δ g / (2*g)))*subringIdentity D g := by
    rw [w111040 D δ (inv_ne_zero hg) (div_ne_zero hh hg), w111040 D δ hg hh,
      hL126, hL392, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := w835183 w δ hap h2 hg
  exact Valuation.map_add_le w
    ((w925892 w hi).trans (le_max_left _ _))
    ((w925892 w (Valuation.map_add_le w
      (w243694 w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))
theorem w325787 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (h3: w (u 3) = maxCoordinateValuation w u) (i j: Fin 4) :
    pp D w u i j = w (u i / u 3*(u j / u 3)*subringIdentity D (u i / u j)^7) := by
  unfold Arithmetic.LevelSeven.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := hL0 3
  field_simp
theorem w200857 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j ≤ maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem w686251 {F: Type} [Field F] (w: Valuation F Γ) (c x y: F) (M: Γ)
    (hx: w (c*x^7) ≤ M) (hy: w (c*y^7) ≤ M): w (c*(x+y)^7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx
theorem w496680 {F: Type} [Field F] (w: Valuation F Γ) (c x y: F) (M: Γ)
    (h: w x ≤ w y) (hy: w (c*y^7) ≤ M): w (c*x^7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy
theorem w207180 {F: Type} [Field F] (w: Valuation F Γ) (k a b x y: F) (s e M: Γ)
    (hk: w k ≤ 1) (ha: w a ≤ s) (hb: w b ≤ s) (hx: w x ≤ e) (hy: w y ≤ e)
    (hM: (s*e)^2 ≤ M): w (k*(a*x)*(b*y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k*(w a*w x)*(w b*w y) ≤ 1*(s*e)*(s*e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s*e*(s*e) := by rw [one_mul]
theorem w127325 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hfr: BoundMaxOfFnData w δ q) (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) (s M: Γ)
    (hs0: w (u 0 / u 3) ≤ s) (hs1: w (u 1 / u 3) ≤ s) (hM: (s*maxWronskianRatio D w u)^2 ≤ M)
    (h5: pp D w u 1 3*pp D w u 0 1 ≤ M) (hL119: pp D w u 1 3*pp D w u 2 3 ≤ M)
    (hL9: w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
      (u 0 / u 3*jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)^2)^7) ≤ M) :
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤
      M^7 := by
  have hL0 := hu.ne
  have n0 := hL0 0
  have n1 := hL0 1
  have w570428 := hL0 2
  have hL7 := hL0 3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hY: w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle: ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)), h3]
    exact w046069 w u k
  have hpp := w325787 D w u hL0 h3
  have hep := w200857 D w u
  have hL109: prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hL126: subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, w924491]
  have hL302: subringIdentity D (-u 0 / u 3) = subringIdentity D (u 0 / u 3) := by rw [neg_div, w924491]
  have hq: ∀ g: F, g ≠ 0 → w (q g / g^2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1: -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) hL7
  have hg0: -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) hL7
  have hE: u 3*(u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2 +
      subringIdentity D (u 1 / u 3)*gam D u / u 2) =
      u 0 / u 3*jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)^2*(u 3 / u 2)^2 +
      u 0 / u 3*(q (-u 1 / u 3) / (-u 1 / u 3)^2*subringIdentity D (u 0 / u 3)^2)*(u 3 / u 2)^2 +
      u 0 / u 3*(q (-u 0 / u 3) / (-u 0 / u 3)^2*subringIdentity D (u 1 / u 3)^2)*(u 3 / u 2)^2 +
      u 0 / u 3*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 3))*(u 3 / u 2)^2 +
      subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1)*(u 3 / u 2) +
      subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)*(u 3 / u 2) := by
    rw [hL109]
    unfold natDegreeIdentity gam
    rw [hL126, hL302]
    field_simp
    ring
  have hc: (∏ i, u i)^2*(u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2 +
      subringIdentity D (u 1 / u 3)*gam D u / u 2)^7 / u 0 =
      u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 3*(u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) /
        u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2))^7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold isUnitIffEval
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have hL87: w ((u 0 / u 3)^6*(u 3 / u 2)^12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp: ∀ i j, w (u i / u 3*(u j / u 3)*subringIdentity D (u i / u j)^7) ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine w686251 w _ _ _ M (w686251 w _ _ _ M
    (w686251 w _ _ _ M (w686251 w _ _ _ M
    (w686251 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine w496680 w _ _ _ M (le_of_eq ?_) hL9
    rw [Valuation.map_mul w (u 0 / u 3*jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)^2) ((u 3 / u 2)^2),
      map_pow, hY, one_pow, mul_one]
  · have e1: u 0 / u 3*(q (-u 1 / u 3) / (-u 1 / u 3)^2*subringIdentity D (u 0 / u 3)^2) *
        (u 3 / u 2)^2 = q (-u 1 / u 3) / (-u 1 / u 3)^2 *
          (u 0 / u 3*subringIdentity D (u 0 / u 3)^2*(u 3 / u 2)^2) := by ring
    refine w496680 w _ _ (u 0 / u 3*subringIdentity D (u 0 / u 3)^2*(u 3 / u 2)^2) M
      (by rw [e1]; exact w925892 w (hq _ hg1)) ?_
    have e2: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
        (u 0 / u 3*subringIdentity D (u 0 / u 3)^2*(u 3 / u 2)^2)^7 =
        (u 0 / u 3)^6*(u 3 / u 2)^12 *
          (u 1 / u 3*(u 0 / u 3*(u 3 / u 3)*subringIdentity D (u 0 / u 3)^7)) *
          (u 1 / u 3*(u 0 / u 3*(u 3 / u 3)*subringIdentity D (u 0 / u 3)^7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M hL87 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1: u 0 / u 3*(q (-u 0 / u 3) / (-u 0 / u 3)^2*subringIdentity D (u 1 / u 3)^2) *
        (u 3 / u 2)^2 = q (-u 0 / u 3) / (-u 0 / u 3)^2 *
          (u 0 / u 3*subringIdentity D (u 1 / u 3)^2*(u 3 / u 2)^2) := by ring
    refine w496680 w _ _ (u 0 / u 3*subringIdentity D (u 1 / u 3)^2*(u 3 / u 2)^2) M
      (by rw [e1]; exact w925892 w (hq _ hg0)) ?_
    have e2: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
        (u 0 / u 3*subringIdentity D (u 1 / u 3)^2*(u 3 / u 2)^2)^7 =
        (u 0 / u 3)^6*(u 3 / u 2)^12 *
          (u 0 / u 3*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7)) *
          (u 0 / u 3*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M hL87 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
        (u 0 / u 3*(subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 3))*(u 3 / u 2)^2)^7 =
        (u 0 / u 3)^6*(u 3 / u 2)^12 *
          (u 1 / u 3*(u 0 / u 3*(u 3 / u 3)*subringIdentity D (u 0 / u 3)^7)) *
          (u 0 / u 3*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M hL87 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
        (subringIdentity D (u 1 / u 3)*subringIdentity D (u 0 / u 1)*(u 3 / u 2))^7 =
        (u 3 / u 2)^5*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7) *
          (u 0 / u 3*(u 1 / u 3)*subringIdentity D (u 0 / u 1)^7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
        (subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3)*(u 3 / u 2))^7 =
        u 0 / u 3*(u 1 / u 3)*(u 3 / u 2)^6 *
          ((u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7) *
          (u 2 / u 3*(u 3 / u 3)*subringIdentity D (u 2 / u 3)^7)) := by
      field_simp
    have hk: w (u 0 / u 3*(u 1 / u 3)*(u 3 / u 2)^6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (w925892 w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact hL119
theorem w230260 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg: g = 0
  · simp [hg, subringIdentity]
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w449492 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) :
    pp D w u 0 1 = w (u 0 / u 3)*w (u 1 / u 3)*w (subringIdentity D (u 0 / u 1))^7 ∧
    pp D w u 0 2 = w (u 0 / u 3)*w (subringIdentity D (u 0 / u 2))^7 ∧
    pp D w u 0 3 = w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3))^7 ∧
    pp D w u 1 2 = w (u 1 / u 3)*w (subringIdentity D (u 1 / u 2))^7 ∧
    pp D w u 1 3 = w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))^7 ∧
    pp D w u 2 3 = w (subringIdentity D (u 2 / u 3))^7 := by
  have hpp := w325787 D w u hL0 h3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hL0 3)
  have hL165: w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hL144: w (u 3 / u 3) = 1 := by rw [div_self (hL0 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [hL165, hL144, mul_one, one_mul]
theorem w326479 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w230260,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]
theorem w380503 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (i: Fin 4) :
    pp D w u i i = 0 := by
  unfold Arithmetic.LevelSeven.pp
  rw [div_self (hL0 i)]
  simp [subringIdentity]
theorem w629782 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) :
    pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
  rw [w210832, w210832]
  simp [Equiv.swap_apply_of_ne_of_ne]
theorem w506670 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) (h0: w (u 0) < maxCoordinateValuation w u)
    (hi: pairedWronskianRatio D w (toFunInvFun 1 u) < maxWronskianRatio D w u): w (u 1) = maxCoordinateValuation w u := by
  have hL0 := hu.ne
  have hL7 := hL0 3
  have w570428 := hL0 2
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hL236: 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)
  have hα: w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ hL236, h3]; exact h0
  by_contra hb
  have hβ: w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ hL236, h3]
    exact lt_of_le_of_ne (w046069 w u 1) hb
  have hL105: 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨hL44, w308836, w061671, w967918, hL101, hL49⟩ := w449492 D w u hL0 h2 h3
  have hep := w200857 D w u
  rw [w629782] at hi
  have hL51: pp D w u 0 2 < maxWronskianRatio D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13: pp D w u 1 3 < maxWronskianRatio D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm: ∀ {x y: F}, x ≠ 0 → y ≠ 0 → subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, w824258 D hx (inv_ne_zero hy), w230260]
    ring
  have hX: ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hL0 k) hL7
  have hL15: pp D w u 0 1 < maxWronskianRatio D w u := by
    have e: u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho: w (subringIdentity D (u 0 / u 1)) ≤ max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [hL44]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3)*w (u 1 / u 3)*w (subringIdentity D (u 0 / u 1))^7
          ≤ w (u 1 / u 3)*(w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3))^7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3)*maxWronskianRatio D w u := by rw [← w061671]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hL105 hβ
    · calc w (u 0 / u 3)*w (u 1 / u 3)*w (subringIdentity D (u 0 / u 1))^7
          ≤ w (u 0 / u 3)*(w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))^7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3)*maxWronskianRatio D w u := by rw [← hL101]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hL105 hα
  have h23: pp D w u 2 3 < maxWronskianRatio D w u := by
    have hs := w095433 D u hu.eq hL0
    have hL165: w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e: u 2 / u 3*subringIdentity D (u 2 / u 3) =
        -(u 0 / u 3*subringIdentity D (u 0 / u 3)+u 1 / u 3*subringIdentity D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho: w (subringIdentity D (u 2 / u 3)) ≤
        max (w (u 0 / u 3*subringIdentity D (u 0 / u 3))) (w (u 1 / u 3*subringIdentity D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, hL165, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [hL49]
    rcases le_max_iff.1 ho with h | h
    · calc w (subringIdentity D (u 2 / u 3))^7
          ≤ w (u 0 / u 3)^6*(w (u 0 / u 3)*w (subringIdentity D (u 0 / u 3))^7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3)^6*maxWronskianRatio D w u := by rw [← w061671]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hL105 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (subringIdentity D (u 2 / u 3))^7
          ≤ w (u 1 / u 3)^6*(w (u 1 / u 3)*w (subringIdentity D (u 1 / u 3))^7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3)^6*maxWronskianRatio D w u := by rw [← hL101]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hL105 (pow_lt_one₀ zero_le hβ (by norm_num))
  have hL26: pp D w u 0 3 < maxWronskianRatio D w u := by
    have e: u 0 / u 3 = u 0 / u 2*(u 2 / u 3) := by field_simp
    have ho: w (subringIdentity D (u 0 / u 3)) ≤ max (w (subringIdentity D (u 0 / u 2))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [e, w824258 D (div_ne_zero (hL0 0) (hL0 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [w061671]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [w308836]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) hL51
    · refine lt_of_le_of_lt ?_ h23
      rw [hL49]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12: pp D w u 1 2 < maxWronskianRatio D w u := by
    have e: u 1 / u 2 = u 1 / u 3*(u 2 / u 3)⁻¹ := by field_simp
    have ho: w (subringIdentity D (u 1 / u 2)) ≤ max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [e, w824258 D (hX 1) (inv_ne_zero (hX 2)), w230260, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [w967918]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [hL101]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [hL49]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have hL168: ∀ a b, pp D w u a b < maxWronskianRatio D w u := by
    have hs := w326479 D w u
    have hd := w380503 D w u hL0
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact hL105)
      | exact hL15 | exact hL51 | exact hL26 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact hL15 | exact hL51 | exact hL26 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := hL168 c.1 c.2
  unfold Arithmetic.LevelSeven.maxWronskianRatio at this
  rw [hc] at this
  exact lt_irrefl _ this
theorem w639733 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) (s M: Γ)
    (hs0: w (u 0 / u 3) ≤ s) (hs1: w (u 1 / u 3) ≤ s) (hM: (s*maxWronskianRatio D w u)^2 ≤ M) :
    w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*subringIdentity D (u 0 / u 3)^2)^7) ≤ M ∧
    w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*subringIdentity D (u 1 / u 3)^2)^7) ≤ M ∧
    w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*subringIdentity D (u 0 / u 2)^2)^7) ≤ M ∧
    w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*subringIdentity D (u 2 / u 3)^2)^7)
      ≤ M := by
  have w570428 := hL0 2
  have hL7 := hL0 3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hY: w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle: w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)), h3]
    exact w046069 w u 0
  have hpp := w325787 D w u hL0 h3
  have hp: ∀ i j, w (u i / u 3*(u j / u 3)*subringIdentity D (u i / u j)^7) ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact w200857 D w u i j
  have hL87: w ((u 0 / u 3)^6*(u 2 / u 3)^2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
                 (u 0 / u 3*subringIdentity D (u 0 / u 3)^2)^7 =
        (u 0 / u 3)^6*(u 2 / u 3)^2 *
          (u 1 / u 3*(u 0 / u 3*(u 3 / u 3)*subringIdentity D (u 0 / u 3)^7)) *
          (u 1 / u 3*(u 0 / u 3*(u 3 / u 3)*subringIdentity D (u 0 / u 3)^7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M hL87 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
                 (u 0 / u 3*subringIdentity D (u 1 / u 3)^2)^7 =
        (u 0 / u 3)^6*(u 2 / u 3)^2 *
          (u 0 / u 3*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7)) *
          (u 0 / u 3*(u 1 / u 3*(u 3 / u 3)*subringIdentity D (u 1 / u 3)^7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M hL87 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
                 (u 0 / u 3*subringIdentity D (u 0 / u 2)^2)^7 =
        (u 0 / u 3)^6 *
          (u 1 / u 3*(u 0 / u 3*(u 2 / u 3)*subringIdentity D (u 0 / u 2)^7)) *
          (u 1 / u 3*(u 0 / u 3*(u 2 / u 3)*subringIdentity D (u 0 / u 2)^7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
                 (u 0 / u 3*subringIdentity D (u 2 / u 3)^2)^7 =
        (u 0 / u 3)^8 *
          (u 1 / u 3*(u 2 / u 3*(u 3 / u 3)*subringIdentity D (u 2 / u 3)^7)) *
          (u 1 / u 3*(u 2 / u 3*(u 3 / u 3)*subringIdentity D (u 2 / u 3)^7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM
theorem w315806 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL0: ∀ i, u i ≠ 0) (z: F) (j M: Γ) (hle: w (u 0 / u 3) ≤ 1)
    (hz: w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3)*z^7) ≤ j) (hM: j^2 ≤ M) :
    w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*z^2)^7) ≤ M := by
  have hL7 := hL0 3
  have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2*(u 0 / u 3*z^2)^7 =
      (u 0 / u 3)^6*(u 0 / u 3*(u 1 / u 3)*(u 2 / u 3)*z^7)^2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3)^6*w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3)*z^7)^2
      ≤ 1*j^2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM
theorem w172738 {F: Type} [Field F] (w: Valuation F Γ) (c a z w617143 w020316: F) (M: Γ)
    (h: w z ≤ max (w w617143) (w w020316)) (h1: w (c*(a*w617143^2)^7) ≤ M)
    (h2: w (c*(a*w020316^2)^7) ≤ M): w (c*(a*z^2)^7) ≤ M := by
  have hm: ∀ y, w z ≤ w y → w (c*(a*y^2)^7) ≤ M → w (c*(a*z^2)^7) ≤ M := by
    intro y hy hy'
    refine w496680 w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm w617143 h' h1
  · exact hm w020316 h' h2
theorem w104180 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (h3: w (u 3) = maxCoordinateValuation w u) (σ: Equiv.Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) = w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3) *
      jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))^7) := by
  have hL7 := hL0 3
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  rw [w641135, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp
theorem w519954 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (x: Γ)
    (hx: x ≤ max (max (maxWronskianRatio D w v*pairedWronskianRatio D w v)
      ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)) (maxNonnegative D w δ v^2)) :
    x^7 ≤ maxNonnegative_2 D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rcases le_total (max (maxWronskianRatio D w v*pairedWronskianRatio D w v)
      ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)) (maxNonnegative D w δ v^2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (maxWronskianRatio D w v*pairedWronskianRatio D w v)
        ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)
theorem w250228 {s e: Γ} (hs: s ≠ 0): s^7*e^2 / s^5 = (s*e)^2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s^2), ← pow_add]
theorem w875486 {F: Type} [Field F] (w: Valuation F Γ) (c a z w617143 w020316 w209388: F) (M: Γ)
    (h: w z ≤ max (w w617143) (max (w w020316) (w w209388))) (h1: w (c*(a*w617143^2)^7) ≤ M)
    (h2: w (c*(a*w020316^2)^7) ≤ M) (h3: w (c*(a*w209388^2)^7) ≤ M) :
    w (c*(a*z^2)^7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact w172738 w c a z w617143 w617143 M (le_max_of_le_left h') h1 h1
  · exact w172738 w c a z w020316 w209388 M h' h2 h3
end w902381
end Arithmetic.LevelSeven
end
end

/- P.M16038 · DirectionalValuations.MaxUniv -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w902381
theorem w990190 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) :
    w (jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3)))) := by
  have hn := w465974 D w δ hap h2 (div_ne_zero (hL0 1) (hL0 3))
    (div_ne_zero (hL0 0) (hL0 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)) (jjImpl D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)
theorem w712989 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL3: (2: F) ≠ 0)
    (hi: pairedWronskianRatio D w u < maxWronskianRatio D w u) (hnn: ¬ CondSuccCondition D w u) (h0: w (u 0) < maxCoordinateValuation w u)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) :
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤
      maxNonnegative_2 D w δ u := by
  have hL0 := hu.ne
  have n0 := hL0 0
  have n1 := hL0 1
  have hL7 := hL0 3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hle: ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)), h3]
    exact w046069 w u k
  have hX: ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hL0 k) hL7
  have hep := w200857 D w u
  have hpp := w325787 D w u hL0 h3
  have hL284: max (w (u 0)) (w (u 1)) ≤ maxCoordinateValuation w u := max_le (w046069 w u 0) (w046069 w u 1)
  have hbe: w (u 0+u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0+u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold CondSuccCondition at hnn
    push Not at hnn
    by_cases h31: w (u 0+u 1) < w (u 1)
    · exact le_antisymm hle' (hL284.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have hL254: smallerPairValuationRatio w u = max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [h2, h3, max_self, min_eq_left hL284]
  have hL13: w (u 0+u 1) / maxCoordinateValuation w u = smallerPairValuationRatio w u := by rw [hL254, hbe]
  have hL55: smallerPairValuationRatio w u ≠ 0 := by
    rw [← hL13]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs: ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ smallerPairValuationRatio w u := by
    intro k hk
    rw [map_div₀, h3, hL254]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs: maxNonnegative D w δ u = matrixIdentityEqToP D w δ (existsFrameFlat u) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have hL110: existsFrameFlat u = u ∘ ((Equiv.swap (0: Fin 4) 2).trans (Equiv.swap (1: Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]
  have hjk: maxNonnegative D w δ u = w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3) *
      jjImpl D δ (u 3 / u 1) (u 0 / u 1)^7) := by
    rw [hjs, hL110, w104180 D w δ u hL0 h3]
    rfl
  set M := max (max (maxWronskianRatio D w u*pairedWronskianRatio D w u)
    ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)) (maxNonnegative D w δ u^2) with w357003
  have hM: (smallerPairValuationRatio w u*maxWronskianRatio D w u)^2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hL13, w250228 hL55]
  have hL175: ∀ a b, a ≤ maxWronskianRatio D w u → b ≤ pairedWronskianRatio D w u → a*b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have hL123: pp D w u 0 1 ≤ pairedWronskianRatio D w u := by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _
  have hL320: pp D w u 2 3 ≤ pairedWronskianRatio D w u := by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_right _ _
  have hY: w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨hL88, w909425, -, -⟩ := w639733 D w u hL0 h2 h3 (smallerPairValuationRatio w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := w315806 w u hL0 (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) (maxNonnegative D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have hL336: w (u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
      (u 0 / u 3*subringIdentity D (u 0 / u 1)^2)^7) ≤ M := by
    have e: u 0 / u 3*(u 1 / u 3)^2*(u 2 / u 3)^2 *
                 (u 0 / u 3*subringIdentity D (u 0 / u 1)^2)^7 =
        (u 0 / u 3)^6*(u 2 / u 3)^2*(u 0 / u 3*(u 1 / u 3)*subringIdentity D (u 0 / u 1)^7) *
          (u 0 / u 3*(u 1 / u 3)*subringIdentity D (u 0 / u 1)^7) := by
      field_simp
    have hk: w ((u 0 / u 3)^6*(u 2 / u 3)^2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3)^6*(u 2 / u 3)^2)*pp D w u 0 1*pp D w u 0 1
        ≤ 1*pp D w u 0 1*pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact hL175 _ _ (hep 0 1) hL123
  have hinv := w333320 D w δ hap hL3 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ hL7] at hinv
  have hJ2: w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) (jjImpl D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have hL171 := w875486 w _ _ _ _ _ _ M hJ2 gj hL336 w909425
  have hL108 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap hL3 u hL0)
    hL171 w909425 hL88
  exact (w127325 D u hu w δ q hfr h2 h3 (smallerPairValuationRatio w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (hL175 _ _ (hep 1 3) hL123) (hL175 _ _ (hep 1 3) hL320) hL108).trans
    (w519954 D w δ u M le_rfl)
theorem w475493 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL3: (2: F) ≠ 0)
    (hnn: ¬ CondSuccCondition D w (toFunInvFun 2 u)) (h0: w (u 0) < maxCoordinateValuation w u)
    (h2: w (u 2) = maxCoordinateValuation w u) (h3: w (u 3) = maxCoordinateValuation w u) :
    isUnitIffEval w u (u 0*prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2^2+subringIdentity D (u 1 / u 3)*gam D u / u 2) ≤
      maxNonnegative_2 D w δ (toFunInvFun 2 u) := by
  have hL0 := hu.ne
  have hL7 := hL0 3
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 hL7
  have hle: ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL7)), h3]
    exact w046069 w u k
  have hep := w200857 D w u
  have w573381: toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hL31: maxCoordinateValuation w (toFunInvFun 2 u) = maxCoordinateValuation w u := by rw [w573381, w641135]
  have hL69: maxWronskianRatio D w (toFunInvFun 2 u) = maxWronskianRatio D w u := by rw [w573381, w847387]
  have hL33: toFunInvFun 2 u 0 = u 0 := rfl
  have hv1: toFunInvFun 2 u 1 = u 3 := rfl
  have hL170: toFunInvFun 2 u 2 = u 2 := rfl
  have hL65: toFunInvFun 2 u 3 = u 1 := rfl
  have hsum: w (toFunInvFun 2 u 0+toFunInvFun 2 u 1) = maxCoordinateValuation w u := by
    rw [hL33, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv: smallerPairValuationRatio w (toFunInvFun 2 u) = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hL31, hL33, hv1, hL170, hL65, h3, h2, max_eq_right h0.le, max_eq_left (w046069 w u 1),
      min_self, div_self hN]
  have hL13: w (toFunInvFun 2 u 0+toFunInvFun 2 u 1) / maxCoordinateValuation w (toFunInvFun 2 u) = smallerPairValuationRatio w (toFunInvFun 2 u) := by
    rw [hscv, hsum, hL31, div_self hN]
  have hL55: smallerPairValuationRatio w (toFunInvFun 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs: maxNonnegative D w δ (toFunInvFun 2 u) = w (u 0 / u 3*(u 1 / u 3)*(u 2 / u 3) *
      jjImpl D δ (u 1 / u 3) (u 0 / u 3)^7) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (by rw [hL33, hL31]; exact ne_of_lt h0)]
    have hL110: existsFrameFlat (toFunInvFun 2 u) = u ∘ Equiv.swap (0: Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [hL110, w104180 D w δ u hL0 h3]
    rfl
  set M := max (max (maxWronskianRatio D w (toFunInvFun 2 u)*pairedWronskianRatio D w (toFunInvFun 2 u))
    ((w (toFunInvFun 2 u 0+toFunInvFun 2 u 1) / maxCoordinateValuation w (toFunInvFun 2 u))^7*maxWronskianRatio D w (toFunInvFun 2 u)^2 /
      smallerPairValuationRatio w (toFunInvFun 2 u)^5)) (maxNonnegative D w δ (toFunInvFun 2 u)^2) with w357003
  have hM: (1*maxWronskianRatio D w u)^2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hL13, w250228 hL55, hscv, hL69]
  have hL113: ∀ i j k l, pp D w u i j*pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hL88, w909425, -, -⟩ := w639733 D w u hL0 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := w315806 w u hL0 (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) (maxNonnegative D w δ (toFunInvFun 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hL108 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap hL3 u hL0)
    gj w909425 hL88
  exact (w127325 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hL113 _ _ _ _) (hL113 _ _ _ _)
    hL108).trans (w519954 D w δ (toFunInvFun 2 u) M le_rfl)
end w902381
end Arithmetic.LevelSeven
end
end
end
