import Conjectures.Goldbach.AlreadFourTerm.Geometry.WronskianOrders1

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
namespace WronskianDirection
namespace w599711
theorem w908301 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w840938 {a b: Γ} (ha: a ≠ 0) (hab: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w908301, w908301]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)
theorem w246328 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w908301, w908301, w908301]
  rfl
theorem w843618 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, w908301]
    rfl
  | succ n ih =>
    rw [pow_succ, w246328 (pow_ne_zero n ha) ha, ih]
    push_cast; ring
theorem w368717 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) :
    maxNonnegative_2 D w δ v ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v)^14 := by
  set e := maxWronskianRatio D w v
  set j := maxNonnegative D w δ v
  set M := max e j
  have hA: maxCoordinateValuation w v ≠ 0 := by
    have h0: w (v 0) ≠ 0 := (map_ne_zero w).mpr (w573381.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle: ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1: smallerPairValuationRatio w v ≤ 1 := by
    unfold smallerPairValuationRatio
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs: w (v 0+v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have hL100: e ≤ M := le_max_left _ _
  have hL137: j ≤ M := le_max_right _ _
  have hL228: pairedWronskianRatio D w v ≤ M := le_trans hN.1.le hL100
  have hL25: smallerPairValuationRatio w v*e ≤ M := le_trans (mul_le_of_le_one_left' hs1) hL100
  have hL56: M^14 = (M^2)^7 := by rw [← pow_mul]
  have h2: (w (v 0+v 1) / maxCoordinateValuation w v)^7*e^2 / smallerPairValuationRatio w v^5 ≤ M^2 := by
    by_cases hs0: smallerPairValuationRatio w v = 0
    · simp [hs0]
    · calc (w (v 0+v 1) / maxCoordinateValuation w v)^7*e^2 / smallerPairValuationRatio w v^5
            ≤ smallerPairValuationRatio w v^7*e^2 / smallerPairValuationRatio w v^5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (smallerPairValuationRatio w v^7*e^2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (smallerPairValuationRatio w v*e)^2 := by
              rw [div_eq_mul_inv, show smallerPairValuationRatio w v^7 = smallerPairValuationRatio w v^2*smallerPairValuationRatio w v^5 by rw [← pow_add],
                mul_pow]
              calc smallerPairValuationRatio w v^2*smallerPairValuationRatio w v^5*e^2*(smallerPairValuationRatio w v^5)⁻¹
                  = smallerPairValuationRatio w v^2*e^2*(smallerPairValuationRatio w v^5*(smallerPairValuationRatio w v^5)⁻¹) := by ac_rfl
                _ = smallerPairValuationRatio w v^2*e^2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M^2 := pow_le_pow_left' hL25 2
  unfold maxNonnegative_2
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [hL56]; exact pow_le_pow_left' ((mul_le_mul' hL100 hL228).trans_eq (pow_two M).symm) 7
  · rw [hL56]; exact pow_le_pow_left' h2 7
  · calc (smallerPairValuationRatio w v*e)^6*j^8 ≤ M^6*M^8 :=
          mul_le_mul' (pow_le_pow_left' hL25 6) (pow_le_pow_left' hL137 8)
      _ = M^14 := by rw [← pow_add]
  · exact pow_le_pow_left' hL137 14
theorem w207516 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v)
    (hn: pairedWronskianRatio D w v ≠ 0) (hl: logLeNatAbs (pairedWronskianRatio D w v) = logLeNatAbs (maxWronskianRatio D w v)) :
    logLeNatAbs (maxNonnegative_2 D w δ v) = logLeNatAbs (max (maxWronskianRatio D w v) (maxNonnegative D w δ v)^14) := by
  have he: maxWronskianRatio D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1: (maxWronskianRatio D w v*pairedWronskianRatio D w v)^7 ≤ maxNonnegative_2 D w δ v := by
    unfold maxNonnegative_2; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4: maxNonnegative D w δ v^14 ≤ maxNonnegative_2 D w δ v := by
    unfold maxNonnegative_2; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hL114: (maxWronskianRatio D w v*pairedWronskianRatio D w v)^7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz: maxNonnegative_2 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hL114) h1)
  apply le_antisymm (w840938 hz (w368717 D w δ v w573381 hN))
  rcases le_total (maxNonnegative D w δ v) (maxWronskianRatio D w v) with w862095 | w977828
  · rw [max_eq_left w862095]
    calc logLeNatAbs (maxWronskianRatio D w v^14) = logLeNatAbs ((maxWronskianRatio D w v*pairedWronskianRatio D w v)^7) := by
          rw [w843618 he, w843618 (mul_ne_zero he hn),
            w246328 he hn, hl]
          push_cast; ring
      _ ≤ logLeNatAbs (maxNonnegative_2 D w δ v) := w840938 hL114 h1
  · rw [max_eq_right w977828]
    have hj: maxNonnegative D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) w977828)
    exact w840938 (pow_ne_zero 14 hj) h4
theorem w601671: ∃ ρ: Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y: Γ, ρ x = ρ y → logLeNatAbs x = logLeNatAbs y) ∧
    (∀ x y: Γ, (x = 0 ↔ y = 0) → logLeNatAbs x = logLeNatAbs y → ρ x = ρ y) := by
  let f: Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf: Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg: ∀ a: Multiplicative (ℝ ×ₗ ℤ),
      logLeNatAbs (a: Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold logLeNatAbs
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]
theorem w872651 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (ρ: Γ →*₀ WithZero (Multiplicative ℝ)) (hm: Monotone ρ)
    (w w' : Valuation F Γ) (hw: ∀ g, ρ (w g) = ρ (w' g)) (v: Fin 4 → F) :
    ρ (maxWronskianRatio D w v) = ρ (maxWronskianRatio D w' v) ∧ ρ (pairedWronskianRatio D w v) = ρ (pairedWronskianRatio D w' v) := by
  have hsup: ∀ {ι: Type} (s: Finset ι) (f: ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn: ρ (maxCoordinateValuation w v) = ρ (maxCoordinateValuation w' v) := by
    unfold maxCoordinateValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp: ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold maxWronskianRatio; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold pairedWronskianRatio; rw [hm.map_max, hm.map_max, hp, hp]
theorem w790499 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) :
    pairedWronskianRatio D w v ≤ maxWronskianRatio D w v ∧ maxWronskianRatio D w v ≠ 0 := by
  have hpe: ∀ a b, pp D w v a b ≤ maxWronskianRatio D w v := fun a b =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := w573381.atTopAlgebraMap
  have hx: v a / v b ≠ 0 := div_ne_zero (w573381.ne a) (w573381.ne b)
  have hom: subringIdentity D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA: maxCoordinateValuation w v ≠ 0 := by
    have h1: w (v 0) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2: w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp: pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (w573381.ne a) (w573381.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))
theorem w038977 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i: Fin 3)
    (h0: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    pairedWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 ∧ logLeNatAbs (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = logLeNatAbs (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := w601671
  have hw: ∀ g, ρ (S.w d g) = ρ (S.finsuppStrictBound g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := w499819 hu (Equiv.swap 1 i.succ)
  obtain ⟨hL219, w183632⟩ := w790499 D S.finsuppStrictBound (toFunInvFun i u) w573381
  have hep: maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound u := w627610 D S.finsuppStrictBound u (Equiv.swap 1 i.succ)
  have hL165: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
    refine le_antisymm hL219 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := w872651 D ρ hm (S.w d) S.finsuppStrictBound hw (toFunInvFun i u)
  have hL180: ρ (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = ρ (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
    rw [hn, hL165, he]
  refine ⟨?_, hlg _ _ hL180⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, hL165]
  exact (map_ne_zero ρ).2 w183632
theorem w622937 :
    ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i: Fin 3,
      ((((a = (Equiv.swap (1: Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1: Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1: Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1: Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1: Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1: Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1: Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1: Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1: Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1: Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1: Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1: Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1: Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1: Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1: Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1: Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac w437290 hbc hL59 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl w437290
    | exact absurd rfl hbc | exact absurd rfl hL59 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
theorem w134206 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx: x = 0
  · subst hx; simp [subringIdentity]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w211419 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), w134206, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]
theorem w197449 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (ρ: Perm (Fin 4)) :
    pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp: ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [w877134]; rfl
  unfold pairedWronskianRatio; rw [hp, hp]
theorem w302868 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (h0: ¬ NonnegativeMaxNonnegativeCondition D w u) (π: Perm (Fin 4)) :
    ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT: toFunInvFun i (u ∘ π) = u ∘ ⇑(π*Equiv.swap (1: Fin 4) i.succ) := by
    unfold toFunInvFun; rfl
  rw [hT, w197449, w627610] at hi
  set σ := π*Equiv.swap (1: Fin 4) i.succ
  have hL0: ∀ x y: Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := w622937 (σ 0) (σ 1) (σ 2) (σ 3) (hL0 _ _ (by decide))
    (hL0 _ _ (by decide)) (hL0 _ _ (by decide)) (hL0 _ _ (by decide)) (hL0 _ _ (by decide))
    (hL0 _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : toFunInvFun j u = u ∘ ⇑(Equiv.swap (1: Fin 4) j.succ) := rfl
  rw [hT', w197449]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1: Fin 4) j.succ
  have hL73 := w211419 D w u (τ 1) (τ 0)
  have hL70 := w211419 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [hL70]
  · rw [hL73]
  · rw [hL73, hL70]
  · rw [max_comm]
  · rw [hL73, max_comm]
  · rw [hL70, max_comm]
  · rw [hL73, hL70, max_comm]
theorem w497498 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = maxCoordinateValuation w v ∨ w (v 1) = maxCoordinateValuation w v) ∧
      CondSuccCondition D w (v ∘ ⇑(Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4))) ∧
      pairedWronskianRatio D w (v ∘ ⇑(Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4))) = pairedWronskianRatio D w v := by
  have hs: v 0+v 1+(v 2+v 3) = 0 := by
    have := w573381.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0: w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have hL81: w (-(v 0+v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2: w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w hL81
    have hL54: -(v 0+v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [hL54] at this
  have hA: maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0: (Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4)) 0 = 2 := by decide
  have s1: (Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4)) 1 = 3 := by decide
  have s2: (Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4)) 2 = 0 := by decide
  have hL30: (Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4)) 3 = 1 := by decide
  have hp: ∀ (σ: Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [w877134]; rfl
  have hn: pairedWronskianRatio D w (v ∘ ⇑(Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4))) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [hp, hp, s0, s1, s2, hL30, max_comm]
  have hb: v 2+v 3 = -(v 0+v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, w627610]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, hL30]
    rw [hb, Valuation.map_neg]; exact h1
theorem w670582 {a b: Γ} (ha: a ≠ 0) (hab: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1: x ≤ y := WithZero.coe_le_coe.mp hab
  have h2: toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le
theorem w415968 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold logLeNatAbs
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl
theorem w696367 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (x: Fin 4 → F) (hx: Arithmetic.LevelSeven.SubMatrixRelEqCases D x): maxWronskianRatio D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.atTopAlgebraMap
  have hn: maxCoordinateValuation w x ≠ 0 := by
    intro h
    have h0: w (x 0) ≤ maxCoordinateValuation w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp: pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold subringIdentity
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))
theorem w018965 (e0 e1: Γ) (hL85 f1: Fin 4 → Γ) (he: e1 ≠ 0)
    (h: ∀ k, logLeNatAbs (max e0 (hL85 k)) = logLeNatAbs (max e1 (f1 k))) :
    logLeNatAbs (max e0 (Finset.univ.sup hL85)) ≤ logLeNatAbs (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty hL85
  rw [hk, h k]
  refine w670582 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')
theorem w778963 (K F: Type) [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (x: Fin 4 → F) (hx: Arithmetic.LevelSeven.SubMatrixRelEqCases D x) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) x) (Finset.univ.sup fun k => matrixIdentityEqToP D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))^14) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound x) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (x ∘ Equiv.swap 0 k))^14) := by
  have hC: ∀ k, logLeNatAbs (max (maxWronskianRatio D (S.w d) x) (matrixIdentityEqToP D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound x) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := w675388 K F D S d (x ∘ Equiv.swap 0 k)
    rwa [w627610, w627610] at this
  have hd := w696367 D (S.w d) x hx
  have h0 := w696367 D S.finsuppStrictBound x hx
  have hM: ∀ (e: Γ) (f: Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [w415968 (hM _ _ hd), w415968 (hM _ _ h0)]
  congr 1
  exact le_antisymm (w018965 _ _ _ _ h0 hC)
    (w018965 _ _ _ _ hd fun k => (hC k).symm)
theorem w669155 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (v: Fin 4 → F)
    (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (hN: CondSuccCondition D w v) (h3: w (v 3) = maxCoordinateValuation w v) :
    max (maxWronskianRatio D w v) (maxNonnegative D w δ v) =
      max (maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := w886578 D w δ hδ h2 v w573381 hN h3
  have hL29 := w571201 D w δ hδ h2 v w573381 hN h3
  have hL130 := w129354 D w δ hδ h2 v w573381 hN h3
  have hF := w220930 D w δ hδ h2 v w573381
  have hL142: matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 2) ≤ max (maxWronskianRatio D w v) (maxNonnegative D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show matrixIdentityEqToP D w δ (v ∘ ⇑(Equiv.swap (0: Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact hL29
    · exact hL130
    · exact hL142
    · exact hF.trans (max_le (le_max_left _ _) (max_le hL29 (max_le hL130 hL142)))
end w599711
theorem w599711 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (i: Fin 3) (hi: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN: CondSuccCondition D (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  obtain ⟨hL45, hL46, -⟩ := w925295 K F D S d
  have h2: (2: F) ≠ 0 := by
    intro h
    apply (two_ne_zero: (2: K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 hL46 S.subgroupEquivIdentity hL3
  have key: ∀ (x: Fin 4 → F) (π: Perm (Fin 4)), x = u ∘ π → Arithmetic.LevelSeven.SubMatrixRelEqCases D x →
      CondSuccCondition D (S.w d) x → S.w d (x 3) = maxCoordinateValuation (S.w d) x → pairedWronskianRatio D (S.w d) x ≠ 0 →
      logLeNatAbs (pairedWronskianRatio D (S.w d) x) = logLeNatAbs (maxWronskianRatio D (S.w d) x) →
      logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) x) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
    intro x π w952928 hx w374197 h3 hn hl
    rw [w599711.w207516 D (S.w d) (S.δ d) x hx w374197 hn hl,
      w599711.w669155 D (S.w d) (S.δ d) (S.ap d) h2 x hx w374197 h3,
      w599711.w778963 K F D S d x hx, ← hS0.2.1 π, ← w952928, dEqAdd, dif_neg]
    rw [w952928]
    exact w599711.w302868 D S.finsuppStrictBound u h0 π
  have w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := w599711.w499819 hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := w599711.w038977 K F D S d u hu i h0
  obtain ⟨-, -, h31, w654005, w554236⟩ := w599711.w497498 D (S.w d) (toFunInvFun i u) w573381 hN
  rcases h31 with h3 | h1
  · exact key (toFunInvFun i u) (Equiv.swap 1 i.succ) rfl w573381 hN h3 hn hl
  · have hL126 := w599711.w499819 w573381 (Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4))
    have hL164 := hS K F D _ w573381 (S.w d) (S.δ d) (q d) hL45 (S.ap d) (hq d)
    have hL204 := hS K F D _ hL126 (S.w d) (S.δ d) (q d) hL45 (S.ap d) (hq d)
    have hL192: maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u ∘ ⇑(Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4))) =
        maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
      rw [← hL204.2.2 w654005.1, hL164.2.1, hL164.2.2 hN.1]
    rw [← hL192]
    refine key _ ((Equiv.swap 0 2*Equiv.swap 1 3: Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl hL126 w654005 ?_
      (by rwa [w554236]) (by rw [w554236, w599711.w627610]; exact hl)
    rw [w599711.w877134]
    have hL220: (Equiv.swap (0: Fin 4) 2*Equiv.swap 1 3: Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (toFunInvFun i u ((Equiv.swap (0: Fin 4) 2*Equiv.swap 1 3: Perm (Fin 4)) 3)) = _
    rw [hL220]
    exact h1
end WronskianDirection
end Arithmetic.LevelSeven
end
end

/- P.M93768 · DirectionalValuations.MapMax -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace WronskianDirection
theorem w511723 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w726346 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w511723, w511723, w511723]
  rfl
theorem w883313 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [w511723, w511723]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le
theorem w419123 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hL135: primrecSucc a = 0) (hL82: primrecSucc b = 0)
    (h: logLeNatAbs a ≤ logLeNatAbs b): a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hL135 hL82
  rw [w511723, w511723] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hL135, hL82]⟩
theorem w394707: logLeNatAbs (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w511723]
  rfl
theorem w029258 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [w394707]
  | succ n ih =>
    rw [pow_succ, w726346 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring
theorem w583276 {a: Γ} (ha: a ≠ 0): logLeNatAbs a⁻¹ = - logLeNatAbs a := by
  have h := w726346 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := w394707
  linarith
theorem w323428 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w883313 ha h)]
  · rw [max_eq_left h, max_eq_left (w883313 hb h)]
theorem w019191 {a b a' b' : Γ} (h: (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (a*b = 0 ↔ a' * b' = 0) ∧ logLeNatAbs (a*b) = logLeNatAbs (a' * b') := by
  by_cases ha: a = 0
  · have: a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb: b = 0
  · have: b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [w726346 ha hb, w726346 ha' hb', h.2, h'.2]
theorem w093120 {a a' : Γ} (h: (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ logLeNatAbs a⁻¹ = logLeNatAbs a'⁻¹ := by
  by_cases ha: a = 0
  · have: a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [w583276 ha, w583276 ha', h.2]
theorem w508962 {a a' : Γ} (h: (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a') (n: ℕ) :
    (a^n = 0 ↔ a' ^ n = 0) ∧ logLeNatAbs (a^n) = logLeNatAbs (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact w019191 ih h
theorem w683397 {a b a' b' : Γ} (h: (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ logLeNatAbs (max a b) = logLeNatAbs (max a' b') := by
  by_cases ha: a = 0
  · have: a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb: b = 0
  · have: b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm: max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [w323428 ha hb, w323428 ha' hb', h.2, h'.2]
theorem w868589 {ι: Type} (s: Finset ι) (f f' : ι → Γ)
    (h: ∀ i, (f i = 0 ↔ f' i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w683397 (h a) ih
def w718375 {F: Type} [Field F] (δ: F → F) (g: F): F := δ g / (2*g)
def w174095 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x y c: F): F :=
  (w718375 δ x - w718375 δ c)*(subringIdentity D y - subringIdentity D c) -
    (w718375 δ y - w718375 δ c)*(subringIdentity D x - subringIdentity D c)
def w372128 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (γ: Γ): Γ :=
  w (∏ i, u i)*γ^7 / maxCoordinateValuation w u^4
theorem w299542 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    Monotone (w372128 w u) := by
  intro a b h
  unfold w372128
  gcongr
  exact zero_le
theorem w843787 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    jjImpl D δ g h = w718375 δ g*subringIdentity D h - w718375 δ h*subringIdentity D g := by
  unfold jjImpl symbol subringIdentity w718375
  field_simp
theorem w330549 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x c: F} (hx: x ≠ 0) (hc: c ≠ 0): subringIdentity D (x / c) = subringIdentity D x - subringIdentity D c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w025512 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (w718375 δ (g*h) - w718375 δ g - w718375 δ h) ≤ 1 := by
  have e: w718375 δ (g*h) - w718375 δ g - w718375 δ h =
      (δ (g*h) - g*δ h - h*δ g) / (2*(g*h)) := by
    unfold w718375
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos: w 2*(w g*w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm
theorem w497450 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0): w (w718375 δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e: δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold w718375
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm
theorem w732480 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: (2: F) ≠ 0) {x c: F} (hx: x ≠ 0) (hc: c ≠ 0) :
    w (w718375 δ (x / c) - (w718375 δ x - w718375 δ c)) ≤ 1 := by
  have h1 := w025512 w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := w025512 w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := w497450 w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e: w718375 δ (x / c) - (w718375 δ x - w718375 δ c) =
      (w718375 δ (x*c⁻¹) - w718375 δ x - w718375 δ c⁻¹) -
        (w718375 δ 1 - w718375 δ c - w718375 δ c⁻¹)+w718375 δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4
theorem w934811 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y c: F}
    (hx: x ≠ 0) (hy: y ≠ 0) (hc: c ≠ 0) :
    w (jjImpl D δ (x / c) (y / c) - w174095 D δ x y c) ≤
      max (w (subringIdentity D (x / c))) (w (subringIdentity D (y / c))) := by
  have e: jjImpl D δ (x / c) (y / c) - w174095 D δ x y c =
      (w718375 δ (x / c) - (w718375 δ x - w718375 δ c))*subringIdentity D (y / c) -
        (w718375 δ (y / c) - (w718375 δ y - w718375 δ c))*subringIdentity D (x / c) := by
    rw [w843787 D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), w174095,
      w330549 D hx hc, w330549 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1*w (subringIdentity D (y / c)) := mul_le_mul_left (w732480 w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1*w (subringIdentity D (x / c)) := mul_le_mul_left (w732480 w δ hδ h2 hy hc) _
      _ = _ := one_mul _
theorem w630932 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w885001 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w839911 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w885001]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
theorem w093649 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w054494 {a b c e: Γ} (h1: a ≤ max b e) (h2: b ≤ max c e): a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))
theorem w274679 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) {γ α m e: Γ}
    (h: γ ≤ max α m) (hm: w372128 w u m ≤ e) :
    w372128 w u γ ≤ max (w372128 w u α) e := by
  refine (w299542 w u h).trans ?_
  rw [(w299542 w u).map_max]
  exact max_le_max le_rfl hm
theorem w377452 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) {x y: Fin 4} (hxy: x ≠ y) :
    w372128 w u (w (subringIdentity D (u x / u y))) ≤ maxWronskianRatio D w u := by
  have hN: maxCoordinateValuation w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ w093649 w u 0) zero_le))
  have hy: y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have hL182: w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ maxCoordinateValuation w u^2 := by
    rw [map_prod]
    have hc: ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => w093649 w u i
  have hL16: ∏ i, u i = u x*(u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4: maxCoordinateValuation w u^4 = maxCoordinateValuation w u^2*maxCoordinateValuation w u^2 := by rw [← pow_add]
  calc w372128 w u (w (subringIdentity D (u x / u y)))
      ≤ w (u x)*w (u y)*w (subringIdentity D (u x / u y))^7*maxCoordinateValuation w u^2 / (maxCoordinateValuation w u^2*maxCoordinateValuation w u^2) := by
        unfold w372128
        rw [hL16, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x)*(w (u y)*w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (subringIdentity D (u x / u y))^7
            ≤ w (u x)*(w (u y)*maxCoordinateValuation w u^2)*w (subringIdentity D (u x / u y))^7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hL182 _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w u :=
        Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
theorem w362620 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) =
      w372128 w u (w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold matrixIdentityEqToP w372128
  rw [w885001, map_mul, map_pow]
  have hp: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl
theorem w183117 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) {x y c: Fin 4} (hxc: x ≠ c) (hyc: y ≠ c) :
    w372128 w u (w (jjImpl D δ (u x / u c) (u y / u c))) ≤
        max (w372128 w u (w (w174095 D δ (u x) (u y) (u c)))) (maxWronskianRatio D w u) ∧
      w372128 w u (w (w174095 D δ (u x) (u y) (u c))) ≤
        max (w372128 w u (w (jjImpl D δ (u x / u c) (u y / u c)))) (maxWronskianRatio D w u) := by
  have h := w934811 D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm: w372128 w u (max (w (subringIdentity D (u x / u c))) (w (subringIdentity D (u y / u c)))) ≤ maxWronskianRatio D w u := by
    rw [(w299542 w u).map_max]
    exact max_le (w377452 D w u hu hxc) (w377452 D w u hu hyc)
  constructor
  · refine w274679 w u ?_ hm
    have e: jjImpl D δ (u x / u c) (u y / u c) = w174095 D δ (u x) (u y) (u c) +
        (jjImpl D δ (u x / u c) (u y / u c) - w174095 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine w274679 w u ?_ hm
    have e: w174095 D δ (u x) (u y) (u c) = jjImpl D δ (u x / u c) (u y / u c) -
        (jjImpl D δ (u x / u c) (u y / u c) - w174095 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)
theorem w813033 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK: v870906) (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (hL15: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (h2: (2: F) ≠ 0) (σ: Perm (Fin 4)) {a e c: Fin 4} (ha: σ 0 = a) (h1: σ 1 = 0)
    (he: σ 2 = e) (hc: σ 3 = c) (hu0: w (u 0) = maxCoordinateValuation w u) (huc: w (u c) = maxCoordinateValuation w u) :
    w372128 w u (w (w174095 D δ (u 0) (u e) (u c))) ≤
      max (w372128 w u (w (w174095 D δ (u a) (u e) (u c)))) (maxWronskianRatio D w u) := by
  have hc3: w ((u ∘ σ) 3) = maxCoordinateValuation w (u ∘ σ) := by
    rw [w885001]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (w630932 hu σ) w δ q hL15 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have hL0 := hu.ne
  have hac: a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have hL224: e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have hL209: (0: Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := w934811 D w δ hδ h2 (hL0 0) (hL0 e) (hL0 c)
  have hB := w934811 D w δ hδ h2 (hL0 a) (hL0 e) (hL0 c)
  have e1: u 0*w174095 D δ (u 0) (u e) (u c) =
      (u 0*jjImpl D δ (u 0 / u c) (u e / u c)+u a*jjImpl D δ (u a / u c) (u e / u c)) -
        u a*w174095 D δ (u a) (u e) (u c) -
        u a*(jjImpl D δ (u a / u c) (u e / u c) - w174095 D δ (u a) (u e) (u c)) -
        u 0*(jjImpl D δ (u 0 / u c) (u e / u c) - w174095 D δ (u 0) (u e) (u c)) := by ring
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (hL0 0)
  have hL162: w (u a) ≤ maxCoordinateValuation w u := w093649 w u a
  have key: maxCoordinateValuation w u*w (w174095 D δ (u 0) (u e) (u c)) ≤
      maxCoordinateValuation w u*max (w (w174095 D δ (u a) (u e) (u c)))
        (max (max (w (subringIdentity D (u 0 / u c))) (w (subringIdentity D (u e / u c)))) (w (subringIdentity D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left hL162 _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left hL162 _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have hL200 := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine w274679 w u hL200 ?_
  rw [(w299542 w u).map_max, (w299542 w u).map_max]
  exact max_le (max_le (w377452 D w u hL0 hL209) (w377452 D w u hL0 hL224))
    (w377452 D w u hL0 hac)
theorem w431802 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (x y c: F): w174095 D δ y c x = w174095 D δ x y c := by
  unfold w174095; ring
theorem w856939 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hu0: w (u 0) = maxCoordinateValuation w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = maxCoordinateValuation w u := by
  by_contra hcon
  push_neg at hcon
  have hlt: ∀ c, c ≠ 0 → w (u c) < maxCoordinateValuation w u :=
    fun c hc => lt_of_le_of_ne (w093649 w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e: u 0 = -(u 1+u 2+u 3) := by linear_combination hs
  have h' : w (u 0) < maxCoordinateValuation w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0
theorem w786825 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) {e: Γ}
    {P X Y Z: F} (h: P = X+Y+Z) (hP: w372128 w u (w P) ≤ e)
    (hX: w372128 w u (w X) ≤ e) (hY: w372128 w u (w Y) ≤ e) :
    w372128 w u (w Z) ≤ e := by
  have hL195: Z = P - X - Y := by rw [h]; ring
  have hw: w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [hL195]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (w299542 w u hw).trans ?_
  rw [(w299542 w u).map_max, (w299542 w u).map_max]
  exact max_le (max_le hP hX) hY
theorem w965728 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK: v870906) (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (hL15: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (h2: (2: F) ≠ 0) (hu0: w (u 0) = maxCoordinateValuation w u) :
    w372128 w u (w (w174095 D δ (u 0) (u 2) (u 3))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) ∧
      w372128 w u (w (w174095 D δ (u 1) (u 0) (u 3))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) ∧
      w372128 w u (w (w174095 D δ (u 1) (u 2) (u 0))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) := by
  have hsum: w174095 D δ (u 1) (u 2) (u 3) = w174095 D δ (u 0) (u 2) (u 3) +
      w174095 D δ (u 1) (u 0) (u 3)+w174095 D δ (u 1) (u 2) (u 0) := by
    unfold w174095; ring
  have hP: w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3))) ≤
      max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (maxWronskianRatio D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := w856939 w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have w475049 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have w303567 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1: w174095 D δ (u 0) (u 3) (u 1) = w174095 D δ (u 1) (u 0) (u 3) := by
      unfold w174095; ring
    have e2: w174095 D δ (u 2) (u 3) (u 1) = w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    have w694113: w174095 D δ (u 0) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 0) := by
      unfold w174095; ring
    have hL21: w174095 D δ (u 3) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w475049
    rw [w694113, hL21] at w303567
    simp only [Valuation.map_neg] at w303567
    exact ⟨w786825 w u (by linear_combination hsum) hP w475049 w303567, w475049, w303567⟩
  · have w456038 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have w303567 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1: w174095 D δ (u 0) (u 3) (u 2) = - w174095 D δ (u 0) (u 2) (u 3) := by
      unfold w174095; ring
    have e2: w174095 D δ (u 1) (u 3) (u 2) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    have w694113: w174095 D δ (u 0) (u 1) (u 2) = w174095 D δ (u 1) (u 2) (u 0) := by
      unfold w174095; ring
    have hL21: w174095 D δ (u 3) (u 1) (u 2) = w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w456038
    rw [w694113, hL21] at w303567
    simp only [Valuation.map_neg] at w456038
    exact ⟨w456038, w786825 w u (by linear_combination hsum) hP w456038 w303567, w303567⟩
  · have w456038 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have w475049 := w813033 hK D u hu w δ q hL15 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1: w174095 D δ (u 0) (u 1) (u 3) = - w174095 D δ (u 1) (u 0) (u 3) := by
      unfold w174095; ring
    have e2: w174095 D δ (u 2) (u 1) (u 3) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w475049
    simp only [Valuation.map_neg] at w475049
    exact ⟨w456038, w475049, w786825 w u (by linear_combination hsum) hP w456038 w475049⟩
theorem w499066 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK: v870906) (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (w: Valuation F Γ) (δ q: F → F) (hL15: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (h2: (2: F) ≠ 0) (hu0: w (u 0) = maxCoordinateValuation w u) (i: Fin 3) :
    max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (toFunInvFun i u)) := by
  obtain ⟨p1, p2, w042049⟩ := w965728 hK D u hu w δ q hL15 hδ hq h2 hu0
  have hL0 := hu.ne
  set B := w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3))) with w332491
  set E := maxWronskianRatio D w u
  have hL6: matrixIdentityEqToP D w δ (toFunInvFun i u) ≤ max B E ∧ B ≤ max (matrixIdentityEqToP D w δ (toFunInvFun i u)) E := by
    have ht: toFunInvFun i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, w362620]
    fin_cases i
    · have e1: (Equiv.swap (1: Fin 4) 1) 1 = 1 := rfl
      have e2: (Equiv.swap (1: Fin 4) 1) 2 = 2 := rfl
      have w694113: (Equiv.swap (1: Fin 4) 1) 3 = 3 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (1: Fin 4) 1) 1) /
          u ((Equiv.swap (1: Fin 4) 1) 3))
        (u ((Equiv.swap (1: Fin 4) 1) 2) / u ((Equiv.swap (1: Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u hL0 (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1: (Equiv.swap (1: Fin 4) 2) 1 = 2 := rfl
      have e2: (Equiv.swap (1: Fin 4) 2) 2 = 1 := rfl
      have w694113: (Equiv.swap (1: Fin 4) 2) 3 = 3 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (1: Fin 4) 2) 1) /
          u ((Equiv.swap (1: Fin 4) 2) 3))
        (u ((Equiv.swap (1: Fin 4) 2) 2) / u ((Equiv.swap (1: Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u hL0 (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e: w174095 D δ (u 2) (u 1) (u 3) = - w174095 D δ (u 1) (u 2) (u 3) := by
        unfold w174095; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1: (Equiv.swap (1: Fin 4) 3) 1 = 3 := rfl
      have e2: (Equiv.swap (1: Fin 4) 3) 2 = 2 := rfl
      have w694113: (Equiv.swap (1: Fin 4) 3) 3 = 1 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (1: Fin 4) 3) 1) /
          u ((Equiv.swap (1: Fin 4) 3) 3))
        (u ((Equiv.swap (1: Fin 4) 3) 2) / u ((Equiv.swap (1: Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u hL0 (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e: w174095 D δ (u 3) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 3) := by
        unfold w174095; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [w362620]
    fin_cases k
    · have e1: (Equiv.swap (0: Fin 4) 0) 1 = 1 := rfl
      have e2: (Equiv.swap (0: Fin 4) 0) 2 = 2 := rfl
      have w694113: (Equiv.swap (0: Fin 4) 0) 3 = 3 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (0: Fin 4) 0) 1) /
          u ((Equiv.swap (0: Fin 4) 0) 3))
        (u ((Equiv.swap (0: Fin 4) 0) 2) / u ((Equiv.swap (0: Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact (w183117 D w δ hδ h2 u hL0 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1: (Equiv.swap (0: Fin 4) 1) 1 = 0 := rfl
      have e2: (Equiv.swap (0: Fin 4) 1) 2 = 2 := rfl
      have w694113: (Equiv.swap (0: Fin 4) 1) 3 = 3 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (0: Fin 4) 1) 1) /
          u ((Equiv.swap (0: Fin 4) 1) 3))
        (u ((Equiv.swap (0: Fin 4) 1) 2) / u ((Equiv.swap (0: Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u hL0 (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1: (Equiv.swap (0: Fin 4) 2) 1 = 1 := rfl
      have e2: (Equiv.swap (0: Fin 4) 2) 2 = 0 := rfl
      have w694113: (Equiv.swap (0: Fin 4) 2) 3 = 3 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (0: Fin 4) 2) 1) /
          u ((Equiv.swap (0: Fin 4) 2) 3))
        (u ((Equiv.swap (0: Fin 4) 2) 2) / u ((Equiv.swap (0: Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u hL0 (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1: (Equiv.swap (0: Fin 4) 3) 1 = 1 := rfl
      have e2: (Equiv.swap (0: Fin 4) 3) 2 = 2 := rfl
      have w694113: (Equiv.swap (0: Fin 4) 3) 3 = 0 := rfl
      show w372128 w u (w (jjImpl D δ (u ((Equiv.swap (0: Fin 4) 3) 1) /
          u ((Equiv.swap (0: Fin 4) 3) 3))
        (u ((Equiv.swap (0: Fin 4) 3) 2) / u ((Equiv.swap (0: Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u hL0 (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 w042049
  have hL199: B ≤ max (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [w362620]
    have e1: (Equiv.swap (0: Fin 4) 0) 1 = 1 := rfl
    have e2: (Equiv.swap (0: Fin 4) 0) 2 = 2 := rfl
    have w694113: (Equiv.swap (0: Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (w372128 w u (w (jjImpl D δ (u ((Equiv.swap (0: Fin 4) 0) 1) /
        u ((Equiv.swap (0: Fin 4) 0) 3))
      (u ((Equiv.swap (0: Fin 4) 0) 2) / u ((Equiv.swap (0: Fin 4) 0) 3))))) E
    rw [e1, e2, w694113]
    exact (w183117 D w δ hδ h2 u hL0 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact w054494 (hT k) hL6.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := w054494 hL6.1 hL199
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))
theorem w653054 {a b a' b' : Γ} (h: (a = 0 ↔ a' = 0) ∧ logLeNatAbs a = logLeNatAbs a')
    (h' : (b = 0 ↔ b' = 0) ∧ logLeNatAbs b = logLeNatAbs b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ logLeNatAbs (a / b) = logLeNatAbs (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w019191 h (w093120 h')
theorem w673150 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F) :
    (S.w d g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩
theorem w060873 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) :
    ((maxWronskianRatio D (S.w d) u = 0 ↔ maxWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d) u) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound u)) ∧
      ((pairedWronskianRatio D (S.w d) u = 0 ↔ pairedWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (pairedWronskianRatio D (S.w d) u) = logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound u)) := by
  have hA: (maxCoordinateValuation (S.w d) u = 0 ↔ maxCoordinateValuation S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxCoordinateValuation (S.w d) u) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) :=
    w868589 _ _ _ fun i => w673150 S d (u i)
  have hp: ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.finsuppStrictBound u i j = 0) ∧
      logLeNatAbs (pp D (S.w d) u i j) = logLeNatAbs (pp D S.finsuppStrictBound u i j) := by
    intro i j
    unfold pp
    exact w653054 (w673150 S d _) (w508962 hA 2)
  unfold maxWronskianRatio pairedWronskianRatio
  exact ⟨w868589 _ _ _ fun c => hp c.1 c.2, w683397 (hp 0 1) (hp 2 3)⟩
theorem w323367 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F): pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := by
  unfold pairedWronskianRatio
  exact max_le
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))
theorem w470846 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u): maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.atTopAlgebraMap
  have hL0 := hu.ne
  have hN: maxCoordinateValuation w u ≠ 0 := fun h => hL0 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ w093649 w u 0) zero_le))
  intro h
  have hle: pp D w u a b ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0: pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom: subringIdentity D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (hL0 a) (hL0 b))
    exact mul_ne_zero (mul_ne_zero (hL0 a) (hL0 b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1
theorem w612635 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (i: Fin 3) (hi: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN: ¬ CondSuccCondition D (S.w d) (toFunInvFun i u))
    (hd: S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  classical
  haveI: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2: (2: F) ≠ 0 := two_ne_zero
  have hK: v870906 := hA.2.2.1
  have hL0 := hu.ne
  have hL233: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL68: toFunInvFun i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hL156: ∀ w: Valuation F Γ, maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u :=
    fun w => w839911 D w u _
  have hL144: ∀ w: Valuation F Γ, maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := fun w => w885001 w u _
  have hd' : S.w d (u 0) = maxCoordinateValuation (S.w d) u := by rw [← hL144, ← hd, hL68]
  have hu0: S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := by
    apply le_antisymm (w093649 _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj: S.w d (u j) ≤ S.w d (u 0) := (w093649 _ u j).trans hd'.ge
    have hl := w883313 ((map_ne_zero _).mpr (hL0 j)) hj
    rw [S.size, S.size] at hl
    exact w419123 ((map_ne_zero _).mpr (hL0 j))
      ((map_ne_zero _).mpr (hL0 0))
      (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _) hl
  have hP := w499066 hK D u hu S.finsuppStrictBound S.δ0 q0 hL233 S.subgroupEquivIdentity hL3 h2 hu0 i
  have hL90: dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u)) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (toFunInvFun i u))^14 := by
    unfold dEqAdd
    rw [dif_neg h0, hP, hL156]
  have hL5: Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun i u) := w630932 hu _
  have hL29: maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) ≠ 0 := w470846 D S.finsuppStrictBound _ hL5
  have hL121: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) = maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
    refine le_antisymm (w323367 D _ _) ?_
    rw [hL156]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨hL154, hNe⟩ := w060873 D S d (toFunInvFun i u)
  have hL76: maxWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 := fun h => hL29 (hL154.1.mp h)
  have hL2: pairedWronskianRatio D (S.w d) (toFunInvFun i u) ≠ 0 := fun h => hL29 (hL121 ▸ hNe.1.mp h)
  have hL173: logLeNatAbs (pairedWronskianRatio D (S.w d) (toFunInvFun i u)) = logLeNatAbs (maxWronskianRatio D (S.w d) (toFunInvFun i u)) := by
    rw [hNe.2, hL154.2, hL121]
  have hC := w675388 K F D S d (toFunInvFun i u)
  have hjs: maxNonnegative D (S.w d) (S.δ d) (toFunInvFun i u) = matrixIdentityEqToP D (S.w d) (S.δ d) (toFunInvFun i u) := by
    unfold maxNonnegative
    rw [if_neg hN, if_pos hd]
  set v := toFunInvFun i u with w826706
  set E := maxWronskianRatio D (S.w d) v with w730890
  set J := matrixIdentityEqToP D (S.w d) (S.δ d) v with w094489
  set M := max E J with w357003
  set s := smallerPairValuationRatio (S.w d) v with w039754
  have hL58: maxCoordinateValuation (S.w d) v ≠ 0 := by
    rw [hL144, ← hd']; exact (map_ne_zero _).mpr (hL0 0)
  have hs1: s ≤ 1 := by
    rw [w039754, smallerPairValuationRatio, div_le_one₀ (zero_lt_iff.mpr hL58)]
    exact min_le_left _ _ |>.trans (max_le (w093649 _ v 0) (w093649 _ v 1))
  have hs0: s ≠ 0 := by
    rw [w039754, smallerPairValuationRatio]
    refine div_ne_zero ?_ hL58
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((map_ne_zero _).mpr (hL5.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((map_ne_zero _).mpr (hL5.ne 2)))
  have hx: S.w d (v 0+v 1) / maxCoordinateValuation (S.w d) v ≤ s := by
    rw [w039754, smallerPairValuationRatio]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := hL5.eq
    rw [Fin.sum_univ_four] at hs
    have e: v 0+v 1 = -(v 2+v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have hL63: E ≤ M := le_max_left _ _
  have hL116: J ≤ M := le_max_right _ _
  have hL246: maxNonnegative_2 D (S.w d) (S.δ d) v ≤ M^14 := by
    unfold maxNonnegative_2
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (maxWronskianRatio D (S.w d) v*pairedWronskianRatio D (S.w d) v)^7 ≤ (M*M)^7 :=
            pow_le_pow_left' (mul_le_mul' hL63 ((w323367 D _ v).trans hL63)) 7
        _ = M^14 := by rw [← pow_two, ← pow_mul]
    · have h1: (S.w d (v 0+v 1) / maxCoordinateValuation (S.w d) v)^7 ≤ s^5 := by
        calc (S.w d (v 0+v 1) / maxCoordinateValuation (S.w d) v)^7 ≤ s^7 := pow_le_pow_left' hx 7
          _ = s^5*s^2 := by rw [← pow_add]
          _ ≤ s^5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0+v 1) / maxCoordinateValuation (S.w d) v)^7*E^2 / s^5 ≤ M^2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M^2)]
        exact mul_le_mul' h1 (pow_le_pow_left' hL63 2)
      calc ((S.w d (v 0+v 1) / maxCoordinateValuation (S.w d) v)^7*maxWronskianRatio D (S.w d) v^2 / s^5)^7
          ≤ (M^2)^7 := pow_le_pow_left' h2' 7
        _ = M^14 := by rw [← pow_mul]
    · calc (s*maxWronskianRatio D (S.w d) v)^6*J^8 ≤ M^6*M^8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans hL63) 6)
              (pow_le_pow_left' hL116 8)
        _ = M^14 := by rw [← pow_add]
    · exact pow_le_pow_left' hL116 14
  have hL157: (E*pairedWronskianRatio D (S.w d) v)^7 ≤ maxNonnegative_2 D (S.w d) (S.δ d) v := by
    unfold maxNonnegative_2
    exact le_max_of_le_left (le_max_left _ _)
  have hL230: J^14 ≤ maxNonnegative_2 D (S.w d) (S.δ d) v := by
    unfold maxNonnegative_2
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have hL102: E*pairedWronskianRatio D (S.w d) v ≠ 0 := mul_ne_zero hL76 hL2
  have hL1: maxNonnegative_2 D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 hL102 (le_antisymm (h ▸ hL157) zero_le)
  have hL104: M ≠ 0 := fun h => hL76 (le_antisymm (h ▸ hL63) zero_le)
  have hL226: logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) v) = 14*logLeNatAbs M := by
    have hu1 := w883313 hL1 hL246
    have hL124 := w883313 (pow_ne_zero 7 hL102) hL157
    rw [w029258 hL104] at hu1
    rw [w029258 hL102, w726346 hL76 hL2, hL173] at hL124
    push_cast at hu1 hL124
    by_cases hL6: J = 0
    · have hL215: M = E := by rw [w357003, hL6]; exact max_eq_left zero_le
      rw [hL215] at hu1 ⊢
      linarith
    · have hL150 := w883313 (pow_ne_zero 14 hL6) hL230
      rw [w029258 hL6] at hL150
      push_cast at hL150
      rw [w357003, w323428 hL76 hL6] at hu1 ⊢
      rcases le_total (logLeNatAbs E) (logLeNatAbs J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have hL236: max (maxWronskianRatio D S.finsuppStrictBound v) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v) ≠ 0 := fun h =>
    hL29 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [hL226, hL90, w029258 hL236, ← hC]
  push_cast
  ring
def w173431 (r: ℝ): Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ)
def w222218 (γ: Γ): Γ := if γ = 0 then 0 else w173431 (logLeNatAbs γ)
theorem w467109 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x: Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]
theorem w297294 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]
theorem w750486 (r: ℝ): logLeNatAbs (w173431 r) = r := by
  simp [w173431, w467109]
theorem w806137 (r: ℝ): w173431 r ≠ 0 := by
  simp [w173431]
theorem w586961 (r s: ℝ) :
    w173431 (r+s) = w173431 r*w173431 s := by
  simp only [w173431, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
theorem w993402 {r s: ℝ} (h: r ≤ s): w173431 r ≤ w173431 s := by
  simp only [w173431, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl
theorem w092325 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [w467109, toAdd_mul]
  rfl
theorem w232452 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w467109]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le
theorem w358526 {a: Γ} (ha: a ≠ 0) (h0: primrecSucc a = 0): a = w173431 (logLeNatAbs a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [w297294] at h0
  simp only [w173431, w467109, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega
theorem w873114: w222218 0 = 0 := by simp [w222218]
theorem w007092 {a: Γ} (ha: a ≠ 0): w222218 a = w173431 (logLeNatAbs a) := by
  simp [w222218, ha]
theorem w472546 (a: Γ): logLeNatAbs (w222218 a) = logLeNatAbs a := by
  by_cases ha: a = 0
  · simp [ha, w873114]
  · rw [w007092 ha, w750486]
theorem w059338 {a: Γ} (h0: primrecSucc a = 0): w222218 a = a := by
  by_cases ha: a = 0
  · simp [ha, w873114]
  · rw [w007092 ha, ← w358526 ha h0]
def w881929: Γ →*₀ Γ where
  toFun := w222218
  map_zero' := w873114
  map_one' := by
    rw [w007092 one_ne_zero]
    have: logLeNatAbs (1: Γ) = 0 := by
      have h := w092325 (one_ne_zero: (1: Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha: a = 0
    · simp [ha, w873114]
    by_cases hb: b = 0
    · simp [hb, w873114]
    rw [w007092 ha, w007092 hb, w007092 (mul_ne_zero ha hb),
      w092325 ha hb, w586961]
theorem w650223 (a: Γ): w881929 a = w222218 a := rfl
theorem w366540: Monotone w222218 := by
  intro a b h
  by_cases ha: a = 0
  · simp [ha, w873114]
  have hb: b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [w007092 ha, w007092 hb]
  exact w993402 (w232452 ha h)
theorem w434205 (a b: Γ) :
    w222218 (max a b) = max (w222218 a) (w222218 b) :=
  w366540.map_max
theorem w848389 (a b: Γ) :
    w222218 (min a b) = min (w222218 a) (w222218 b) :=
  w366540.map_min
theorem w990553 (a b: Γ) :
    w222218 (a / b) = w222218 a / w222218 b :=
  map_div₀ w881929 a b
theorem w268812 (a b: Γ) :
    w222218 (a*b) = w222218 a*w222218 b :=
  map_mul w881929 a b
theorem w224945 (a: Γ) (n: ℕ): w222218 (a^n) = w222218 a^n :=
  map_pow w881929 a n
theorem w627511 {ι: Type} (s: Finset ι) (f: ι → Γ) :
    w222218 (s.sup f) = s.sup fun i => w222218 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ w366540 (by
    show w222218 ⊥ = ⊥
    exact w873114)
theorem w429192 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a = logLeNatAbs b) :
    w222218 a = w222218 b := by
  rw [w007092 ha, w007092 hb, h]
theorem w706171 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) (g: F): w222218 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg: g = 0
  · simp [hg, w873114]
  have h1: S.w d g ≠ 0 := by simpa using hg
  have h2: S.finsuppStrictBound g ≠ 0 := by simpa using hg
  rw [w007092 h1, S.size d g, ← w358526 h2 (S.hPrimrecSuccEqZero g)]
theorem w332896 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (g: F): w222218 (S.finsuppStrictBound g) = S.finsuppStrictBound g :=
  w059338 (S.hPrimrecSuccEqZero g)
theorem w650051 {F: Type} [Field F] {w' w: Valuation F Γ}
    (hw: ∀ g, w222218 (w' g) = w g) (v: Fin 4 → F): w222218 (maxCoordinateValuation w' v) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation; rw [w627511]; simp only [hw]
theorem w192700 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w' w: Valuation F Γ} (hw: ∀ g, w222218 (w' g) = w g) (v: Fin 4 → F) (i j: Fin 4) :
    w222218 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [w990553, w224945, hw, w650051 hw]
theorem w152579 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w' w: Valuation F Γ} (hw: ∀ g, w222218 (w' g) = w g) (v: Fin 4 → F) :
    w222218 (maxWronskianRatio D w' v) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio; rw [w627511]; simp only [w192700 D hw]
theorem w965631 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w' w: Valuation F Γ} (hw: ∀ g, w222218 (w' g) = w g) (v: Fin 4 → F) :
    w222218 (pairedWronskianRatio D w' v) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio; rw [w434205, w192700 D hw, w192700 D hw]
theorem w968393 {F: Type} [Field F] {w' w: Valuation F Γ}
    (hw: ∀ g, w222218 (w' g) = w g) (v: Fin 4 → F): w222218 (smallerPairValuationRatio w' v) = smallerPairValuationRatio w v := by
  unfold smallerPairValuationRatio
  rw [w990553, w848389, w434205, w434205,
    w650051 hw]
  simp only [hw]
theorem w221424 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w' w: Valuation F Γ} (hw: ∀ g, w222218 (w' g) = w g) (δ: F → F) (v: Fin 4 → F) :
    w222218 (matrixIdentityEqToP D w' δ v) = matrixIdentityEqToP D w δ v := by
  unfold matrixIdentityEqToP; rw [w990553, w224945, hw, w650051 hw]
theorem w557873 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w' w: Valuation F Γ} (hw: ∀ g, w222218 (w' g) = w g) (δ: F → F) (v: Fin 4 → F) :
    w222218 (maxNonnegative_2 D w' δ v) = max (max ((maxWronskianRatio D w v*pairedWronskianRatio D w v)^7)
      (((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7))
      (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^6*w222218 (maxNonnegative D w' δ v)^8)
        (w222218 (maxNonnegative D w' δ v)^14)) := by
  unfold maxNonnegative_2
  simp only [w434205, w224945, w268812, w990553,
    w152579 D hw, w965631 D hw, w968393 hw, w650051 hw, hw]
theorem w051533 {a b c: Γ} (h: b ≤ c): a*b ≤ a*c := by gcongr
theorem w733292 {a b c: Γ} (h: b ≤ c): b*a ≤ c*a := by gcongr
theorem w731411 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
def w165347 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (x y: F): F := δ x / x*(D y / y) - δ y / y*(D x / x)
def w832277 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (δ: F → F)
    (x y z: F): F :=
  (w165347 D δ x y+w165347 D δ y z+w165347 D δ z x) / 2
theorem w743082 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (ha: IsHomogeneousSubalgebraCondition 2 w δ) {x z: F} (hz: z ≠ 0) :
    w (δ x - x / z*δ z - z*δ (x / z)) ≤ w 2*w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h
theorem w218915 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ha: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {x y z: F}
    (hx: x ≠ 0) (hy: y ≠ 0) (hz: z ≠ 0) :
    w (jjImpl D δ (x / z) (y / z) - w832277 D δ x y z) ≤
      max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z))) := by
  set ex := δ x - x / z*δ z - z*δ (x / z) with hex
  set hL97 := δ y - y / z*δ z - z*δ (y / z) with w681325
  have key: jjImpl D δ (x / z) (y / z) - w832277 D δ x y z =
      (hL97 / y*subringIdentity D (x / z) - ex / x*subringIdentity D (y / z)) / 2 := by
    rw [w731411 D hx hz, w731411 D hy hz, hex, w681325]
    unfold jjImpl symbol w832277 w165347 subringIdentity
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have w503105: w 2 ≠ 0 := by simpa using h2
  have hL188: w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact w743082 ha hz
  have hL229: w (hL97 / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact w743082 ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (hL97 / y)*w (subringIdentity D (x / z)) ≤ w 2*w (subringIdentity D (x / z)) := w733292 hL229
      _ ≤ max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z)))*w 2 := by
        rw [mul_comm]; exact w733292 (le_max_left _ _)
  · calc w (ex / x)*w (subringIdentity D (y / z)) ≤ w 2*w (subringIdentity D (y / z)) := w733292 hL188
      _ ≤ max (w (subringIdentity D (x / z))) (w (subringIdentity D (y / z)))*w 2 := by
        rw [mul_comm]; exact w733292 (le_max_right _ _)
theorem w753421 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (ha: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h
theorem w089740 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (ha: IsHomogeneousSubalgebraCondition 2 w δ) (a0 a1 a2 a3: F) (hs: a0+a1+a2+a3 = 0) (N: Γ)
    (h0: w a0 ≤ N) (h1: w a1 ≤ N) (h2: w a2 ≤ N) (h3: w a3 ≤ N) :
    w (δ a0+δ a1+δ a2+δ a3) ≤ w 2*N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0+a1) a2
  have w694113 := ha.add (a0+a1+a2) a3
  rw [hs, w753421 ha] at w694113
  have s1: w (a0+a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2: w (a0+a1+a2) ≤ N := Valuation.map_add_le _ s1 h2
  have w747348: w (δ (a0+a1) - δ a0 - δ a1) ≤ w 2*N := e1.trans (w051533 (max_le h0 h1))
  have hL213: w (δ (a0+a1+a2) - δ (a0+a1) - δ a2) ≤ w 2*N :=
    e2.trans (w051533 (max_le s1 h2))
  have hL206: w (0 - δ (a0+a1+a2) - δ a3) ≤ w 2*N := w694113.trans (w051533 (max_le s2 h3))
  have: δ a0+δ a1+δ a2+δ a3 = -((0 - δ (a0+a1+a2) - δ a3) +
      (δ (a0+a1+a2) - δ (a0+a1) - δ a2)+(δ (a0+a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ hL206 hL213) w747348
def w945943 {F: Type} [Field F] (e o: Fin 4 → F) (p q r: Fin 4): F :=
  ((e p*o q - e q*o p)+(e q*o r - e r*o q)+(e r*o p - e p*o r)) / 2
theorem w284859 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (a: Fin 4 → F) (p q r: Fin 4) :
    w832277 D δ (a p) (a q) (a r) =
      w945943 (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl
theorem w797043 {F: Type} [Field F] (a e o: Fin 4 → F)
    (hS: a 0+a 1+a 2+a 3 = 0) (hO: a 0*o 0+a 1*o 1+a 2*o 2+a 3*o 3 = 0) :
    let s := a 0*e 0+a 1*e 1+a 2*e 2+a 3*e 3
    let T := w945943 e o
    a 0*T 0 2 3+a 1*T 1 2 3 = s*(o 2 - o 3) / 2 ∧
    a 0*T 1 0 3+a 2*T 1 2 3 = s*(o 3 - o 1) / 2 ∧
    a 2*T 0 2 3 - a 1*T 1 0 3 = s*(o 3 - o 0) / 2 ∧
    a 3*T 0 2 3 - a 1*T 1 2 0 = s*(o 0 - o 2) / 2 ∧
    a 3*T 1 0 3 - a 2*T 1 2 0 = s*(o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, w945943]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2*o 3 - e 3*o 2) / 2*hS - (e 2 - e 3) / 2*hO
  · linear_combination (e 3*o 1 - e 1*o 3) / 2*hS - (e 3 - e 1) / 2*hO
  · linear_combination (e 3*o 0 - e 0*o 3) / 2*hS - (e 3 - e 0) / 2*hO
  · linear_combination (e 0*o 2 - e 2*o 0) / 2*hS - (e 0 - e 2) / 2*hO
  · linear_combination (e 1*o 0 - e 0*o 1) / 2*hS - (e 1 - e 0) / 2*hO
theorem w791223 {F: Type} [Field F] {w: Valuation F Γ} (h2: (2: F) ≠ 0)
    {am b hL13 w193074 s c: F} {N Ω: Γ} (hN: N ≠ 0) (hm: w am = N) (hb: w b ≤ N)
    (hs: w s ≤ w 2*N) (hc: w c ≤ Ω) (h: am*hL13 = b*w193074+s*c / 2) :
    w hL13 ≤ max (w w193074) Ω := by
  have w503105: w 2 ≠ 0 := by simpa using h2
  have e1: w (s*c / 2) ≤ N*Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 w503105)]
    calc w s*w c ≤ (w 2*N)*Ω := by gcongr
      _ = N*Ω*w 2 := by rw [mul_assoc, mul_comm]
  have e2: N*w hL13 ≤ N*max (w w193074) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (w733292 hb).trans (w051533 (le_max_left _ _))
    · exact e1.trans (w051533 (le_max_right _ _))
  calc w hL13 = N⁻¹*(N*w hL13) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹*(N*max (w w193074) Ω) := w051533 e2
    _ = max (w w193074) Ω := by rw [inv_mul_cancel_left₀ hN]
theorem w514113 {P N E Ω x y: Γ} (hL49: P*Ω^7 / N ≤ E) (h: x ≤ max y Ω) :
    P*x^7 / N ≤ max (P*y^7 / N) E := by
  have hm: Monotone fun t: Γ => P*t^7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P*x^7 / N ≤ P*(max y Ω)^7 / N := hm h
    _ = max (P*y^7 / N) (P*Ω^7 / N) := hm.map_max
    _ ≤ max (P*y^7 / N) E := max_le_max le_rfl hL49
theorem w573862 {P N E Ω w721339: Γ} (j: Fin 4 → Γ) (hL49: P*Ω^7 / N ≤ E)
    (h1: ∀ k, j k ≤ max w721339 Ω) (h2: ∃ m, w721339 ≤ max (j m) Ω) :
    max E (P*w721339^7 / N) = max E (Finset.univ.sup fun k => P*j k^7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (w514113 hL49 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P*j k^7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (w514113 hL49 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))
theorem w642353 {a b c Ω: Γ} (h1: a ≤ max b Ω) (h2: b ≤ max c Ω): a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))
theorem w557103 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w783173 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) = w (∏ i, u i)*w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))^7 /
      maxCoordinateValuation w u^4 := by
  unfold matrixIdentityEqToP
  rw [w557103, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]
theorem w310078 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hL0: ∀ i, u i ≠ 0): maxCoordinateValuation w u ≠ 0 := by
  have h: w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using hL0 0: w (u 0) ≠ 0) (le_antisymm h (by simp))
theorem w670439 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w803956 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) :
    w (∏ i, u i)*(Finset.univ.sup fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))^7 /
      maxCoordinateValuation w u^4 ≤ maxWronskianRatio D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy: x = y
  · subst hxy
    simp [subringIdentity, div_self (hL0 x)]
  have hN := w310078 w u hL0
  have hpp: pp D w u x y ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have hL16: w (∏ i, u i) ≤ w (u x)*w (u y)*maxCoordinateValuation w u^2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine w051533 ?_
    rw [map_prod]
    have hc: ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => w670439 w u i
  have hN2: maxCoordinateValuation w u^2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i)*w (subringIdentity D (u x / u y))^7*maxCoordinateValuation w u^2
      ≤ w (u x)*w (u y)*maxCoordinateValuation w u^2*w (subringIdentity D (u x / u y))^7*maxCoordinateValuation w u^2 := by
        gcongr
    _ = w (u x)*w (u y)*w (subringIdentity D (u x / u y))^7*maxCoordinateValuation w u^4 := by
        rw [show maxCoordinateValuation w u^4 = maxCoordinateValuation w u^2*maxCoordinateValuation w u^2 by rw [← pow_add]]
        ac_rfl
theorem w412401 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (ha: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (u: Fin 4 → F)
    (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i: Fin 3) (hm: w (toFunInvFun i u 2) = maxCoordinateValuation w u) :
    max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun i u))) =
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) := by
  have hL0 := hu.ne
  have hN := w310078 w u hL0
  set Ω := Finset.univ.sup fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)) with hL49
  have hL74 := w803956 D w u hL0
  rw [← hL49] at hL74
  have hS: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e: Fin 4 → F := fun i => δ (u i) / u i with he
  set o: Fin 4 → F := fun i => D (u i) / u i with ho
  have hO: u 0*o 0+u 1*o 1+u 2*o 2+u 3*o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (hL0 _)]; exact hDs
  have hs: w (u 0*e 0+u 1*e 1+u 2*e 2+u 3*e 3) ≤ w 2*maxCoordinateValuation w u := by
    simp only [he, mul_div_cancel₀ _ (hL0 _)]
    exact w089740 ha _ _ _ _ hS _ (w670439 w u 0) (w670439 w u 1)
      (w670439 w u 2) (w670439 w u 3)
  have hc := w797043 u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, hL67, w905775, w383179⟩ := hc
  have hL27: ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [w731411 D (hL0 p) (hL0 q)] at this
    exact this
  have key: ∀ p q r, w (jjImpl D δ (u p / u r) (u q / u r)) ≤ max (w (w945943 e o p q r)) Ω ∧
      w (w945943 e o p q r) ≤ max (w (jjImpl D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb: w (jjImpl D δ (u p / u r) (u q / u r) - w945943 e o p q r) ≤ Ω :=
      (w218915 D ha h2 (hL0 p) (hL0 q) (hL0 r)).trans (max_le
        (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (jjImpl D δ (u p / u r) (u q / u r))
          = w (w945943 e o p q r +
              (jjImpl D δ (u p / u r) (u q / u r) - w945943 e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (w945943 e o p q r)
          = w (jjImpl D δ (u p / u r) (u q / u r) -
              (jjImpl D δ (u p / u r) (u q / u r) - w945943 e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl: ∀ k, w (u k) ≤ maxCoordinateValuation w u := w670439 w u
  have hln: ∀ k, w (-u k) ≤ maxCoordinateValuation w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j: Fin 4 → Γ := fun k => w (jjImpl D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup: (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i)*j k^7 / maxCoordinateValuation w u^4 := by
    congr 1; funext k; rw [w783173]
  rw [hsup]
  have hL4: j 0 = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have hL44: j 1 = w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have hL37: j 2 = w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have hL50: j 3 = w (jjImpl D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have w899202: w945943 e o 3 0 1 = -w945943 e o 1 0 3 := by
    unfold w945943; ring
  have hL225: w945943 e o 3 0 2 = w945943 e o 0 2 3 := by
    unfold w945943; ring
  obtain rfl | rfl | rfl: i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = maxCoordinateValuation w u := by simpa [toFunInvFun] using hm
    have hA: existsFrameFlat (toFunInvFun 0 u) =
        u ∘ ⇑((Equiv.swap (0: Fin 4) 2     * Equiv.swap (1: Fin 4) 3: Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hL64: matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 0 u)) =
        w (∏ i, u i)*w (jjImpl D δ (u 3 / u 1) (u 0 / u 1))^7 / maxCoordinateValuation w u^4 := by
      rw [hA, w783173]; rfl
    rw [hL64]
    have t0 := w791223 (hL13 := w945943  e o 1 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hln 0) hs (hL27 3 1) (by linear_combination c2)
    have t1 := w791223 (hL13 := w945943  e o 0 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 1) hs (hL27 3 0) (by linear_combination hL67)
    have w823203 := w791223 (hL13 := w945943 e o 1 2 0) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 3) hs (hL27 0 1) (by linear_combination -w383179)
    have hL9 := key 3 0 1
    rw [w899202, Valuation.map_neg] at hL9
    have h1: ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [hL4]; exact w642353 (w642353 (key 1 2 3).1 t0) hL9.2
      · rw [hL44]; exact w642353 (w642353 (key 0 2 3).1 t1) hL9.2
      · rw [hL37]; exact w642353 (key 1 0 3).1 hL9.2
      · rw [hL50]; exact w642353 (w642353 (key 1 2 0).1 w823203) hL9.2
    refine w573862 j hL74 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [hL37]; exact w642353 hL9.1 (key 1 0 3).2
  · have hm' : w (u 1) = maxCoordinateValuation w u := by simpa [toFunInvFun] using hm
    have hA: existsFrameFlat (toFunInvFun 1 u) = u ∘ ⇑((Equiv.swap (0: Fin 4) 1*Equiv.swap (1: Fin 4) 3 *
        Equiv.swap (3: Fin 4) 2: Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hL64: matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 1 u)) =
        w (∏ i, u i)*w (jjImpl D δ (u 3 / u 2) (u 0 / u 2))^7 / maxCoordinateValuation w u^4 := by
      rw [hA, w783173]; rfl
    rw [hL64]
    have t0 := w791223 (hL13 := w945943  e o 1 2 3) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hln 0) hs (hL27 2 3) (by linear_combination c1)
    have t2 := w791223 (hL13 := w945943  e o 1 0 3) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hl 2) hs (hL27 0 3) (by linear_combination -hL67)
    have w823203 := w791223 (hL13 := w945943 e o 1 2 0) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hl 3) hs (hL27 2 0) (by linear_combination -w905775)
    have hL9 := key 3 0 2
    rw [hL225] at hL9
    have h1: ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [hL4]; exact w642353 (w642353 (key 1 2 3).1 t0) hL9.2
      · rw [hL44]; exact w642353 (key 0 2 3).1 hL9.2
      · rw [hL37]; exact w642353 (w642353 (key 1 0 3).1 t2) hL9.2
      · rw [hL50]; exact w642353 (w642353 (key 1 2 0).1 w823203) hL9.2
    refine w573862 j hL74 (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [hL44]; exact w642353 hL9.1 (key 0 2 3).2
  · have hm' : w (u 2) = maxCoordinateValuation w u := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA: existsFrameFlat (toFunInvFun 2 u) = u ∘ ⇑(Equiv.swap (0: Fin 4) 2) := by
      funext x; fin_cases x <;> simp [existsFrameFlat, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hL64: matrixIdentityEqToP D w δ (existsFrameFlat (toFunInvFun 2 u)) =
        w (∏ i, u i)*w (jjImpl D δ (u 1 / u 3) (u 0 / u 3))^7 / maxCoordinateValuation w u^4 := by
      rw [hA, w783173]; rfl
    rw [hL64]
    have t0 := w791223 (hL13 := w945943  e o 1 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hln 0) hs (hL27 3 1) (by linear_combination c2)
    have t1 := w791223 (hL13 := w945943  e o 0 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 1) hs (hL27 3 0) (by linear_combination hL67)
    have w823203 := w791223 (hL13 := w945943 e o 1 2 0) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 3) hs (hL27 0 1) (by linear_combination -w383179)
    have hL9 := key 1 0 3
    have h1: ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [hL4]; exact w642353 (w642353 (key 1 2 3).1 t0) hL9.2
      · rw [hL44]; exact w642353 (w642353 (key 0 2 3).1 t1) hL9.2
      · rw [hL37]; exact le_max_left _ _
      · rw [hL50]; exact w642353 (w642353 (key 1 2 0).1 w823203) hL9.2
    refine w573862 j hL74 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [hL37]; exact le_max_left _ _
theorem w417779 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    w (y*x*subringIdentity D (y / x)^7) = w (x*y*subringIdentity D (x / y)^7) := by
  rw [w731411 D hy hx, w731411 D hx hy,
    show subringIdentity D y - subringIdentity D x = -(subringIdentity D x - subringIdentity D y) by ring, mul_comm y x, neg_pow,
    show (-1: F)^7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]
theorem w305396 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (x0 x1 w838305 w862646: F) (h0: x0 ≠ 0) (h1: x1 ≠ 0) (h2: w838305 ≠ 0) (h3: w862646 ≠ 0)
    (hs: x0+x1+w838305+w862646 = 0) (hD: D x0+D x1+D w838305+D w862646 = 0) (N: Γ) (hN: N ≠ 0)
    (hb: w (x0+x1) = N) (l1: w x1 ≤ N) (l2Impl: w w838305 ≤ N) (expLeNorm: w w862646 ≤ N) :
    w (x0*w838305*subringIdentity D (x0 / w838305)^7) ≤
      max (w (x0*x1*subringIdentity D (x0 / x1)^7)) (w (w838305*w862646*subringIdentity D (w838305 / w862646)^7)) := by
  rw [w731411 D h0 h2, w731411 D h0 h1, w731411 D h2 h3]
  have key: (x0+x1)*(subringIdentity D x0 - subringIdentity D w838305) =
      x1*(subringIdentity D x0 - subringIdentity D x1)+w862646*(subringIdentity D w838305 - subringIdentity D w862646) := by
    unfold subringIdentity
    have w694113: w862646 = -(x0+x1+w838305) := by linear_combination hs
    have hL89: D w862646 = -(D x0+D x1+D w838305) := by linear_combination hD
    rw [hL89]
    field_simp
    rw [w694113]
    ring
  set A := w x1*w (subringIdentity D x0 - subringIdentity D x1)
  set B := w w862646*w (subringIdentity D w838305 - subringIdentity D w862646)
  have hk: N*w (subringIdentity D x0 - subringIdentity D w838305) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have hL172: N^7*w (subringIdentity D x0 - subringIdentity D w838305)^7 ≤ max (A^7) (B^7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA: w x0*w w838305*A^7 ≤ N^7*(w x0*w x1*w (subringIdentity D x0 - subringIdentity D x1)^7) := by
    have: w w838305*w x1^6 ≤ N^7 := by
      calc w w838305*w x1^6 ≤ N*N^6 := by gcongr
        _ = N^7 := by rw [← pow_succ']
    calc w x0*w w838305*A^7 = (w w838305*w x1^6)*(w x0*w x1*w (subringIdentity D x0 - subringIdentity D x1)^7) := by
          simp only [A, mul_pow]; rw [show w x1^7 = w x1^6*w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB: w x0*w w838305*B^7 ≤ N^7*(w w838305*w w862646*w (subringIdentity D w838305 - subringIdentity D w862646)^7) := by
    have: w x0*w w862646^6 ≤ N^7 := by
      have hL253: w x0 ≤ N := by
        have: x0 = (x0+x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0*w w862646^6 ≤ N*N^6 := by gcongr
        _ = N^7 := by rw [← pow_succ']
    calc w x0*w w838305*B^7 = (w x0*w w862646^6)*(w w838305*w w862646*w (subringIdentity D w838305 - subringIdentity D w862646)^7) := by
          simp only [B, mul_pow]; rw [show w w862646^7 = w w862646^6*w w862646 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hL153: N^7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main: N^7*(w x0*w w838305*w (subringIdentity D x0 - subringIdentity D w838305)^7) ≤
      N^7*max (w x0*w x1*w (subringIdentity D x0 - subringIdentity D x1)^7)
        (w w838305*w w862646*w (subringIdentity D w838305 - subringIdentity D w862646)^7) := by
    calc N^7*(w x0*w w838305*w (subringIdentity D x0 - subringIdentity D w838305)^7)
        = w x0*w w838305*(N^7*w (subringIdentity D x0 - subringIdentity D w838305)^7) := by ac_rfl
      _ ≤ w x0*w w838305*max (A^7) (B^7) := w051533 hL172
      _ = max (w x0*w w838305*A^7) (w x0*w w838305*B^7) :=
          (show Monotone fun t: Γ => w x0*w w838305*t from fun a b h => w051533 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t: Γ => N^7*t from fun a b h => w051533 h).map_max]
        exact max_le_max hA hB
  calc _ = (N^7)⁻¹*(N^7*(w x0*w w838305*w (subringIdentity D x0 - subringIdentity D w838305)^7)) := by
        rw [inv_mul_cancel_left₀ hL153]
    _ ≤ (N^7)⁻¹*(N^7*max (w x0*w x1*w (subringIdentity D x0 - subringIdentity D x1)^7)
          (w w838305*w w862646*w (subringIdentity D w838305 - subringIdentity D w862646)^7)) := w051533 main
    _ = _ := by rw [inv_mul_cancel_left₀ hL153]
theorem w275087 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (h: pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    w (v 0+v 1) < maxCoordinateValuation w v := by
  by_contra hc
  rw [not_lt] at hc
  have hL0 := w573381.ne
  have hN := w310078 w v hL0
  have hb: w (v 0+v 1) = maxCoordinateValuation w v :=
    le_antisymm (Valuation.map_add_le _ (w670439 w v 0) (w670439 w v 1)) hc
  have hS: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hDs: D (v 0)+D (v 1)+D (v 2)+D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := w670439 w v
  set W: Fin 4 → Fin 4 → Γ := fun i j => w (v i*v j*subringIdentity D (v i / v j)^7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have hL22: ∀ i j, W j i = W i j := fun i j => w417779 D w (hL0 i) (hL0 j)
  have hd: ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (hL0 i), subringIdentity]
  have hL26: W 0 1 ≤ M := le_max_left _ _
  have hL23: W 2 3 ≤ M := le_max_right _ _
  have hL113: W 0 2 ≤ M :=
    w305396 D w _ _ _ _ (hL0 0) (hL0 1) (hL0 2) (hL0 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have hL120: W 0 3 ≤ M := by
    have := w305396 D w _ _ _ _ (hL0 0) (hL0 1) (hL0 3) (hL0 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3*v 2*subringIdentity D (v 3 / v 2)^7) = W 2 3 from hL22 2 3] at this
  have hb' : w (v 1+v 0) = maxCoordinateValuation w v := by rw [add_comm]; exact hb
  have hL160: W 1 2 ≤ M := by
    have := w305396 D w _ _ _ _ (hL0 1) (hL0 0) (hL0 2) (hL0 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1*v 0*subringIdentity D (v 1 / v 0)^7) = W 0 1 from hL22 0 1] at this
  have hL122: W 1 3 ≤ M := by
    have := w305396 D w _ _ _ _ (hL0 1) (hL0 0) (hL0 3) (hL0 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1*v 0*subringIdentity D (v 1 / v 0)^7) = W 0 1 from hL22 0 1,
      show w (v 3*v 2*subringIdentity D (v 3 / v 2)^7) = W 2 3 from hL22 2 3] at this
  have all: ∀ i j, W i j ≤ M := by
    intro i j
    have w850245: ∀ k: Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := w850245 i
    all_goals obtain rfl | rfl | rfl | rfl := w850245 j
    exacts [hd 0, hL26, hL113, hL120, (hL22 0 1).symm ▸ hL26, hd 1, hL160, hL122, (hL22 0 2) ▸ hL113,
      (hL22 1 2) ▸ hL160, hd 2, hL23, (hL22 0 3) ▸ hL120, (hL22 1 3) ▸ hL122, (hL22 2 3).symm ▸ hL23, hd 3]
  have hep: maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := by
    unfold maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    unfold pairedWronskianRatio pp
    have hmono: Monotone fun t: Γ => t / maxCoordinateValuation w v^2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)
theorem w983885 {N m x a c: Γ} (hN: N ≠ 0) (hmN: m ≤ N) (hx: x ≤ m)
    (hc: N*c ≤ x*a): N*(N*N*c^7) ≤ m*(x*N*a^7) := by
  have e1: N*(N*N*c^7) = N^3*c^7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2: (N*c)^7 = N^4*(N^3*c^7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have w694113: (x*a)^7 = x^6*(x*a^7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have hL21: N^5*m*(x*a^7) = N^4*(m*(x*N*a^7)) := by
    rw [show N^5 = N^4*N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hL110: x^6 ≤ N^5*m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact w733292 (pow_le_pow_left' hmN 5)
  have key: N^4*(N^3*c^7) ≤ N^4*(m*(x*N*a^7)) := by
    rw [← e2, ← hL21]
    exact (pow_le_pow_left' hc 7).trans (w694113.le.trans (w733292 hL110))
  have hL65: N^4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N^3*c^7 = (N^4)⁻¹*(N^4*(N^3*c^7)) := by rw [inv_mul_cancel_left₀ hL65]
    _ ≤ (N^4)⁻¹*(N^4*(m*(x*N*a^7))) := w051533      key
    _ = m*(x*N*a^7) := by rw [inv_mul_cancel_left₀ hL65]
theorem w186498 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (h2: w (v 2) = maxCoordinateValuation w v)
    (h3: w (v 3) = maxCoordinateValuation w v) (hep: maxWronskianRatio D w v ≠ 0) (hz: ¬ pairedWronskianRatio D w v < maxWronskianRatio D w v): smallerPairValuationRatio w v = 1 := by
  have hL0 := w573381.ne
  have hN := w310078 w v hL0
  set N := maxCoordinateValuation w v with w902749
  have hl := w670439 w v
  have hS: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hDs: D (v 0)+D (v 1)+D (v 2)+D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hL18: max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with w358442
    have hL111: m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0: w (v 0) ≤ m := le_max_left _ _
    have m1: w (v 1) ≤ m := le_max_right _ _
    set a := w (subringIdentity D (v 0) - subringIdentity D (v 3))
    set b := w (subringIdentity D (v 1) - subringIdentity D (v 3))
    set c := w (subringIdentity D (v 2) - subringIdentity D (v 3))
    have hL202: w (v 0*v 1*subringIdentity D (v 0 / v 1)^7) ≤ w (v 0)*w (v 1)*max a b^7 := by
      rw [w731411 D (hL0 0) (hL0 1), map_mul, map_mul, map_pow,
        show subringIdentity D (v 0) - subringIdentity D (v 1) = (subringIdentity D (v 0) - subringIdentity D (v 3)) - (subringIdentity D (v 1) - subringIdentity D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have hL166: w (v 0*v 3*subringIdentity D (v 0 / v 3)^7) = w (v 0)*N*a^7 := by
      rw [w731411 D (hL0 0) (hL0 3), map_mul, map_mul, map_pow, h3]
    have hL131: w (v 1*v 3*subringIdentity D (v 1 / v 3)^7) = w (v 1)*N*b^7 := by
      rw [w731411 D (hL0 1) (hL0 3), map_mul, map_mul, map_pow, h3]
    have hL196: w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) = N*N*c^7 := by
      rw [w731411 D (hL0 2) (hL0 3), map_mul, map_mul, map_pow, h2, h3]
    have hL201: v 2*(subringIdentity D (v 2) - subringIdentity D (v 3)) =
        -(v 0*(subringIdentity D (v 0) - subringIdentity D (v 3))) - v 1*(subringIdentity D (v 1) - subringIdentity D (v 3)) := by
      unfold subringIdentity
      have hL212: v 3*(D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (hL0 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (hL0 2), mul_div_cancel₀ _ (hL0 0),
        mul_div_cancel₀ _ (hL0 1)]
      linear_combination hDs - (D (v 3) / v 3)*hS+hL212
    have hc: N*c ≤ max (w (v 0)*a) (w (v 1)*b) := by
      rw [← h2, ← map_mul, hL201]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0*v 3*subringIdentity D (v 0 / v 3)^7)) (w (v 1*v 3*subringIdentity D (v 1 / v 3)^7))
    have A: N*w (v 0*v 1*subringIdentity D (v 0 / v 1)^7) ≤ m*X := by
      refine (w051533 hL202).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t: Γ => w (v 0)*w (v 1)*t from
        fun x y h => w051533 h).map_max,
        (show Monotone fun t: Γ => N*t from fun x y h => w051533 h).map_max,
        (show Monotone fun t: Γ => m*t from fun x y h => w051533 h).map_max, hL166, hL131]
      refine max_le_max ?_ ?_
      · calc N*(w (v 0)*w (v 1)*a^7) = w (v 1)*(w (v 0)*N*a^7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m*(w (v 0)*N*a^7) := w733292 m1
      · calc N*(w (v 0)*w (v 1)*b^7) = w (v 0)*(w (v 1)*N*b^7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m*(w (v 1)*N*b^7) := w733292 m0
    have B: N*w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) ≤ m*X := by
      rw [hL196]
      rcases le_max_iff.1 hc with h | h
      · refine (w983885 hN hL111.le m0 h).trans (w051533 ?_)
        rw [← hL166]; exact le_max_left _ _
      · refine (w983885 hN hL111.le m1 h).trans (w051533 ?_)
        rw [← hL131]; exact le_max_right _ _
    have hX: X ≤ maxWronskianRatio D w v*N^2 := by
      have hL112: pp D w v 0 3 ≤ maxWronskianRatio D w v :=
        Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have hL98: pp D w v 1 3 ≤ maxWronskianRatio D w v :=
        Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at hL112 hL98
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at hL112 hL98
      exact max_le hL112 hL98
    have hnn: N*(pairedWronskianRatio D w v*N^2) ≤ m*(maxWronskianRatio D w v*N^2) := by
      unfold pairedWronskianRatio pp
      rw [show max (w (v 0*v 1*subringIdentity D (v 0 / v 1)^7) / maxCoordinateValuation w v^2)
          (w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) / maxCoordinateValuation w v^2)*N^2 =
          max (w (v 0*v 1*subringIdentity D (v 0 / v 1)^7)) (w (v 2*v 3*subringIdentity D (v 2 / v 3)^7)) by
        rw [(show Monotone fun t: Γ => t*N^2 from fun x y h => w733292 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t: Γ => N*t from fun x y h => w051533 h).map_max]
      exact (max_le A B).trans (w051533 hX)
    have hle: maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := not_lt.1 hz
    have hL123: maxWronskianRatio D w v*N^2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have: N*(maxWronskianRatio D w v*N^2) ≤ m*(maxWronskianRatio D w v*N^2) :=
      (w051533 (w733292 hle)).trans hnn
    have hL179: N ≤ m := by
      calc N = N*(maxWronskianRatio D w v*N^2)*(maxWronskianRatio D w v*N^2)⁻¹ := by rw [mul_inv_cancel_right₀ hL123]
        _ ≤ m*(maxWronskianRatio D w v*N^2)*(maxWronskianRatio D w v*N^2)⁻¹ := w733292 this
        _ = m := by rw [mul_inv_cancel_right₀ hL123]
    exact absurd hL111 (not_lt.2 hL179)
  unfold smallerPairValuationRatio
  rw [hL18, h2, h3, max_self, min_self, div_self hN]
theorem w914040 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w688646 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w557103]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
theorem w685643 {F: Type} (x: Fin 4 → F) :
    existsFrameFlat x = x ∘ ⇑((Equiv.swap (0: Fin 4) 2*Equiv.swap (1: Fin 4) 3: Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]
theorem w598461 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u): maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hL0 := hu.ne
  have hp: pp D w u i j ≠ 0 := by
    unfold pp
    have hom: subringIdentity D (u i / u j) ≠ 0 := by
      unfold subringIdentity; exact div_ne_zero h (div_ne_zero (hL0 i) (hL0 j))
    have: w (u i*u j*subringIdentity D (u i / u j)^7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hL0 i) (hL0 j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (w310078 w u hL0))
  have hle: pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))
theorem w284060 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    ∃ k, w (v k) = maxCoordinateValuation w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩
theorem w302975 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {N: Γ}
    (hx: w x = N) (hy: w y ≤ N) (hs: w (x+y) < N): w y = N := by
  by_contra h
  have hlt: w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs
theorem w243784 (a: Γ): w222218 (w222218 a) = w222218 a := by
  by_cases ha: a = 0
  · simp [ha, w873114]
  rw [w007092 ha, w007092 (w806137 _), w750486]
theorem w125995 (E X B A: Γ) (hBA: B / A ≤ 1) :
    max (max ((E*E)^7) (((B / A)^7*E^2 / 1^5)^7))
      (max ((1*E)^6*X^8) (X^14)) =
      max E X^14 := by
  have hm: max E X^14 = max (E^14) (X^14) := (pow_left_mono 14).map_max
  have e1: (E*E)^7 = E^14 := by rw [← pow_two, ← pow_mul]
  have t1: ((B / A)^7*E^2 / 1^5)^7 ≤ E^14 := by
    rw [one_pow, div_one, show E^14 = (E^2)^7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A)^7*E^2 ≤ 1*E^2 := w733292 (pow_le_one' hBA 7)
      _ = E^2 := one_mul _
  have t2: (1*E)^6*X^8 ≤ max E X^14 := by
    rw [one_mul, show max E X^14 = max E X^6*max E X^8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
theorem w537393 (hA: w851393) (hS: v652425) (K F: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D)
    (q0: F → F) (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL3: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d: S.Dir)
    (i: Fin 3) (hi: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) (h0: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (hN: ¬ CondSuccCondition D (S.w d) (toFunInvFun i u))
    (hd: S.w d (toFunInvFun i u 0) ≠ maxCoordinateValuation (S.w d) (toFunInvFun i u)) :
    logLeNatAbs (maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u)) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  set v := toFunInvFun i u with w826706
  have hσ: v = u ∘ ⇑(Equiv.swap (1: Fin 4) i.succ) := rfl
  have hL5: Arithmetic.LevelSeven.SubMatrixRelEqCases D v := w914040 hu _
  have hL189: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have hL32 := w706171 S d
  have hw0 := w332896 S
  have hL66: ∀ w: Valuation F Γ, maxWronskianRatio D w v = maxWronskianRatio D w u := fun w => by
    rw [hσ, w688646]
  have hL169: ∀ w: Valuation F Γ, maxCoordinateValuation w v = maxCoordinateValuation w u := fun w => by
    rw [hσ, w557103]
  have hE: maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := w598461 D S.finsuppStrictBound u hu
  have hjs: maxNonnegative D (S.w d) (S.δ d) v = matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v) := by
    unfold maxNonnegative; simp only [hN, hd, ite_false]
  have hL1: ¬ pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v := by
    rw [hL66]; exact fun h => h0 ⟨i, h⟩
  have hL8: pairedWronskianRatio D (S.w d) v < maxWronskianRatio D (S.w d) v := by rw [hL66]; exact hi
  have hL193: pairedWronskianRatio D S.finsuppStrictBound v ≤ maxWronskianRatio D S.finsuppStrictBound v := by
    rw [← w965631 D hL32, ← w152579 D hL32]
    exact w366540 hL8.le
  have hL247: pairedWronskianRatio D S.finsuppStrictBound v = maxWronskianRatio D S.finsuppStrictBound v := le_antisymm hL193 (not_lt.1 hL1)
  have hb := w275087 D (S.w d) v hL5 hL8
  have hl := w670439 (S.w d) v
  have hL68: S.w d (v 0) < maxCoordinateValuation (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1: S.w d (v 1) < maxCoordinateValuation (S.w d) v := by
    rw [show v 1 = (v 0+v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hL68)
  have hS: v 0+v 1+v 2+v 3 = 0 := by
    have := hL5.eq; rwa [Fin.sum_univ_four] at this
  have h23: S.w d (v 2+v 3) < maxCoordinateValuation (S.w d) v := by
    rw [show v 2+v 3 = -(v 0+v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have hL129: S.w d (v 2) = maxCoordinateValuation (S.w d) v ∧ S.w d (v 3) = maxCoordinateValuation (S.w d) v := by
    obtain ⟨k, hk⟩ := w284060 (S.w d) v
    obtain rfl | rfl | rfl | rfl: k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt hL68)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, w302975 _ hk (hl 3) h23⟩
    · exact ⟨w302975 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have hL54: S.finsuppStrictBound (v 2) = maxCoordinateValuation S.finsuppStrictBound v := by rw [← hL32, hL129.1, w650051 hL32]
  have hL78: S.finsuppStrictBound (v 3) = maxCoordinateValuation S.finsuppStrictBound v := by rw [← hL32, hL129.2, w650051 hL32]
  have hL17: smallerPairValuationRatio S.finsuppStrictBound v = 1 :=
    w186498 D S.finsuppStrictBound v hL5 hL54 hL78 (by rw [hL66]; exact hE) hL1
  have hBA: S.finsuppStrictBound (v 0+v 1) / maxCoordinateValuation S.finsuppStrictBound v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (w310078 _ v hL5.ne)), one_mul]
    exact Valuation.map_add_le _ (w670439 _ v 0) (w670439 _ v 1)
  have hL43: w222218 (maxNonnegative_2 D (S.w d) (S.δ d) v) =
      max (maxWronskianRatio D S.finsuppStrictBound u) (w222218 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v)))^14 := by
    rw [w557873 D hL32, hjs, hL17, hL247, hL66 S.finsuppStrictBound]
    exact w125995 _ _ _ _ hBA
  have hL140: ∀ w: Valuation F Γ, maxWronskianRatio D w (existsFrameFlat v) = maxWronskianRatio D w u := fun w => by
    rw [w685643, w688646, hL66]
  have hC := w675388 K F D S d (existsFrameFlat v)
  rw [hL140, hL140] at hC
  have hL241: max (maxWronskianRatio D S.finsuppStrictBound u) (w222218 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) =
      max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v)) := by
    have l: w222218 (max (maxWronskianRatio D (S.w d) u) (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) =
        max (maxWronskianRatio D S.finsuppStrictBound u) (w222218 (matrixIdentityEqToP D (S.w d) (S.δ d) (existsFrameFlat v))) := by
      rw [w434205, w152579 D hL32]
    have r: w222218 (max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v))) =
        max (maxWronskianRatio D S.finsuppStrictBound u) (matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (existsFrameFlat v)) := by
      rw [w434205, w152579 D hw0, w221424 D hw0]
    rw [← l, ← r]
    refine w429192 ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w598461 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have hL191: S.finsuppStrictBound (toFunInvFun i u 2) = maxCoordinateValuation S.finsuppStrictBound u := by rw [← hL169]; exact hL54
  have hL6 := w412401 D S.subgroupEquivIdentity hL189 u hu i hL191
  have hL90: dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound u) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k))^14 := by
    unfold dEqAdd; simp only [h0, dif_neg, not_false_eq_true]
  rw [← w472546 (maxNonnegative_2 D (S.w d) (S.δ d) v), hL43, hL241, w826706, hL6, hL90]
theorem w274894 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w641135 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w847387 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Perm (Fin 4)): maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  have hp: ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w641135]; rfl
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this
end WronskianDirection
theorem w066998: AlgPlaceMaxCondition := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB hL3 hq d
  obtain ⟨hL45, hL46, hnn⟩ := WronskianDirection.w925295 K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) hL45 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 hL46 S.subgroupEquivIdentity hL3
  by_cases hL40: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
  · obtain ⟨i, hi⟩ := hL40
    have hL5 := WronskianDirection.w274894 hu (Equiv.swap 1 i.succ)
    have hL1: pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) := by
      rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, WronskianDirection.w847387]; exact hi
    have hL8 := hnn _ hL1
    have hL101: dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hL5 (S.w d) (S.δ d) (q d) hL45 (S.ap d) (hq d)).2.2 hL8
    have hL183: dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 (toFunInvFun i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hL5 S.finsuppStrictBound S.δ0 q0 hL46 S.subgroupEquivIdentity hL3).2.2 hL1
    rw [hL101, hL183]
    by_cases hL7: CondSuccCondition D S.finsuppStrictBound (toFunInvFun i u)
    · exact WronskianDirection.w774005 hA hS K F D _ hL5 S q0 q hB hL3 hq d hL1 hL8 hL7
    by_cases hL2: CondSuccCondition D (S.w d) (toFunInvFun i u)
    · exact WronskianDirection.w152293 hA hS K F D _ hL5 S q0 q hB hL3 hq d hL1 hL8 hL2 hL7
    by_cases hd: S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)
    · exact WronskianDirection.w241850 hA hS K F D _ hL5 S q0 q hB hL3 hq d hL1 hL8 hL2 hd
    by_cases h0: S.finsuppStrictBound (toFunInvFun i u 0) = maxCoordinateValuation S.finsuppStrictBound (toFunInvFun i u)
    · exact WronskianDirection.w177550 hA hS K F D _ hL5 S q0 q hB hL3 hq d hL1 hL8 hL2 h0 hd
    · exact WronskianDirection.w048241 hA hS K F D _ hL5 S q0 q hB hL3 hq d hL1 hL8 hL2 h0
  · by_cases hL151: NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hL151
      have hL5 := WronskianDirection.w274894 hu (Equiv.swap 1 i.succ)
      have hL8: pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) (toFunInvFun i u) := by
        rw [show toFunInvFun i u = u ∘ Equiv.swap 1 i.succ from rfl, WronskianDirection.w847387]; exact hi
      have hL101: dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ hL5 (S.w d) (S.δ d) (q d) hL45 (S.ap d) (hq d)).2.2 hL8
      rw [hL101]
      by_cases hN: CondSuccCondition D (S.w d) (toFunInvFun i u)
      · exact WronskianDirection.w599711 hA hS K F D u hu S q0 q hB hL3 hq d i hi hL40 hN
      by_cases hd: S.w d (toFunInvFun i u 0) = maxCoordinateValuation (S.w d) (toFunInvFun i u)
      · exact WronskianDirection.w612635 hA hS K F D u hu S q0 q hB hL3 hq d i hi hL40 hN hd
      · exact WronskianDirection.w537393 hA hS K F D u hu S q0 q hB hL3 hq d i hi hL40 hN hd
    · exact WronskianDirection.w987720 hA hS K F D u hu S q0 q hB hL3 hq d hL151
end Arithmetic.LevelSeven
end
end
end
