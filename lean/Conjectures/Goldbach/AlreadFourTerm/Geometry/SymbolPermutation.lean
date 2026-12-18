import Conjectures.Goldbach.AlreadFourTerm.Geometry.RationalFunctionValuations2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.CriticalDirections

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M25561 · DirectionalValuations.SubringIdentitySumUnivFour -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers
open Classical Arithmetic.PadicValuationGraphs Equiv
namespace w486335
variable {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
theorem w829665 {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring
theorem w749274 {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) :
    u 0*subringIdentity D (u 0)+u 1*subringIdentity D (u 1)+u 2*subringIdentity D (u 2)+u 3*subringIdentity D (u 3) = 0 := by
  have e: ∀ i, u i*subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h
theorem w443936 (w: Valuation F Γ) {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i: Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [w829665 D (hu.ne i) (hu.ne i), sub_self]
  simp
theorem w593808 (w: Valuation F Γ) {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w829665 D (hu.ne i) (hu.ne j), w829665 D (hu.ne j) (hu.ne i)]
  have: subringIdentity D (u j) - subringIdentity D (u i) = -(subringIdentity D (u i) - subringIdentity D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]
theorem w187000 (w: Valuation F Γ) {u: Fin 4 → F} (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL15: pp D w u 0 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) (h13: pp D w u 1 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u)
    (hL16: pp D w u 0 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) (h12: pp D w u 1 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) :
    Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  have hL1: pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
  have h23: pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
  have hL0: ∀ i: Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key: ∀ i j, pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    intro i j
    rcases hL0 i with rfl | rfl | rfl | rfl <;> rcases hL0 j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [w443936 D w hu]; exact zero_le')
      | rwa [w593808 D w hu]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact Finset.sup_le fun c _ => key c.1 c.2
theorem heightOfSplit {N P Q R S X Y Z: Γ} (hN: N ≠ 0) (hP: P ≤ N) (hQ: Q ≤ N) (hR: R ≤ N)
    (hS: S ≤ N) (h: N*X ≤ max (Q*Y) (R*Z)) :
    P*S*X^7 / N^2 ≤ max (P*Q*Y^7 / N^2) (R*S*Z^7 / N^2) := by
  have hL13: (0: Γ) < N^7 := pow_pos (zero_lt_iff.2 hN) 7
  have hL7: P*S*X^7 ≤ max (P*Q*Y^7) (R*S*Z^7) := by
    rw [← mul_le_mul_iff_right₀ hL13]
    rcases le_total (R*Z) (Q*Y) with hc | hc
    · rw [max_eq_left hc] at h
      have hL8: S*Q^6 ≤ N^7 := by
        calc S*Q^6 ≤ N*N^6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N^7 := (pow_succ' N 6).symm
      have hA: N^7*(P*S*X^7) = P*S*(N*X)^7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N^7*(P*S*X^7) = P*S*(N*X)^7 := hA
        _ ≤ P*S*(Q*Y)^7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P*Q*Y^7)*(S*Q^6) := by
          rw [mul_pow, show Q^7 = Q*Q^6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P*Q*Y^7)*N^7 := mul_le_mul' le_rfl hL8
        _ ≤ max (P*Q*Y^7) (R*S*Z^7)*N^7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N^7*max (P*Q*Y^7) (R*S*Z^7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR: P*R^6 ≤ N^7 := by
        calc P*R^6 ≤ N*N^6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N^7 := (pow_succ' N 6).symm
      have hA: N^7*(P*S*X^7) = P*S*(N*X)^7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N^7*(P*S*X^7) = P*S*(N*X)^7 := hA
        _ ≤ P*S*(R*Z)^7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R*S*Z^7)*(P*R^6) := by
          rw [mul_pow, show R^7 = R*R^6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R*S*Z^7)*N^7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P*Q*Y^7) (R*S*Z^7)*N^7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N^7*max (P*Q*Y^7) (R*S*Z^7) := mul_comm _ _
  rcases le_max_iff.1 hL7 with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')
end w486335
theorem w486335: w294410 := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx: ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) :=
    fun i j => w486335.w829665 D (hu.ne i) (hu.ne j)
  have e1: u 0+u 1+u 2+u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := w486335.w749274 D hu
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN: maxCoordinateValuation w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs: w (u 0+u 1) = maxCoordinateValuation w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have w375114: ∀ {x a b: F}, (u 0+u 1)*x = a - b → maxCoordinateValuation w u*w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have hL4 := w375114 (x := subringIdentity D (u 0 / u 3)) (a := u 1*subringIdentity D (u 0 / u 1))
      (b := u 2*subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 3)*e1)
    have hL3 := w375114 (x := subringIdentity D (u 1 / u 3)) (a := u 0 * -subringIdentity D (u 0 / u 1))
      (b := u 2*subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 3)*e1)
    have hL5 := w375114 (x := subringIdentity D (u 0 / u 2)) (a := u 1*subringIdentity D (u 0 / u 1))
      (b := u 3 * -subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 2)*e1)
    have hL6 := w375114 (x := subringIdentity D (u 1 / u 2)) (a := u 0 * -subringIdentity D (u 0 / u 1))
      (b := u 3 * -subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 2)*e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at hL4 hL3 hL5 hL6
    have w061671: pp D w u 0 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := w486335.heightOfSplit hN (hle 0) (hle 1) (hle 2) (hle 3) hL4
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hL9: pp D w u 1 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := w486335.heightOfSplit hN (hle 1) (hle 0) (hle 2) (hle 3) hL3
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hL10: pp D w u 0 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := w486335.heightOfSplit hN (hle 0) (hle 1) (hle 3) (hle 2) hL5
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hL14: pp D w u 1 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := w486335.heightOfSplit hN (hle 1) (hle 0) (hle 3) (hle 2) hL6
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (w486335.w187000 D w hu w061671 hL9 hL10 hL14) (not_le.2 hn)
  · intro hL0
    by_contra hlt
    rw [not_lt] at hlt
    have mono: ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have hL1: pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
    have h23: pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
    have hw: ∀ i j, w (u i) = w (u j) := fun i j => (hL0 i).trans (hL0 j).symm
    have hL2: w (subringIdentity D (u 1 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)) := by
      have: subringIdentity D (u 1 / u 3) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have hL12: w (subringIdentity D (u 0 / u 2)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      have: subringIdentity D (u 0 / u 2) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have hL11: w (subringIdentity D (u 1 / u 2)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      have: subringIdentity D (u 1 / u 2) = subringIdentity D (u 1 / u 3) - subringIdentity D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hL2 le_rfl)
    have pick: ∀ i j, w (subringIdentity D (u i / u j)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) →
        pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans hL1
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (w486335.w187000 D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left hL2)) (pick 0 2 hL12) (pick 1 2 hL11)) (not_le.2 hn)
end Arithmetic.LevelSeven
end
end

/- P.M59951 · DirectionalValuations.MaxUniv2 -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers
open Classical Arithmetic.PadicValuationGraphs Equiv
namespace w784965
def w628919 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
    (δ: F → F) (u: Fin 4 → F): Γ :=
  max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))
theorem w641135 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w151398 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D x⁻¹ = -subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp
theorem w108962 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold pp
  have e: u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2: u j*u i*(-subringIdentity D (u i / u j))^7 = -(u i*u j*subringIdentity D (u i / u j)^7) := by ring
  rw [e, w151398, e2, Valuation.map_neg]
theorem w283937 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w641135]
  rfl
theorem w955127 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  simp only [w283937]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this
theorem w160416 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (a b x y: Fin 4)
    (h: a = x ∧ b = y ∨ a = y ∧ b = x): pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact w108962 D w u _ _
theorem w514646 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 3) (a b c d: Fin 4)
    (hT: ∀ j, Equiv.swap (1: Fin 4) i.succ j = ![a, b, c, d] j) :
    pairedWronskianRatio D w (toFunInvFun i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold pairedWronskianRatio
  rw [show toFunInvFun i u = u ∘ (Equiv.swap (1: Fin 4) i.succ: Equiv.Perm (Fin 4)) from rfl,
    w283937, w283937, hT, hT, hT, hT]
  rfl
theorem w863102: ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
theorem w069179 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hL4: ¬ NonnegativeMaxNonnegativeCondition D w u) (σ: Equiv.Perm (Fin 4)) :
    ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  apply hL4
  have hlt: pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u := by
    have := hN.1
    rwa [w955127] at this
  unfold pairedWronskianRatio at hlt
  simp only [w283937] at hlt
  have h := w863102 (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [w160416 D w u _ _ _ _ h1, w160416 D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [w514646 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [w514646 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [w514646 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [w514646 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [w514646 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [w514646 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
theorem w744202 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w099728 {a b: Γ}: a^7 ≤ b^7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)
theorem w618526 {a b: Γ}: a^7 < b^7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
theorem w756926 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = w ((∏ i, u i)^2*E^7 / u (σ 0))^7 := by
  unfold isUnitIffEval
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl
theorem w135469 {F: Type} [Field F] (w: Valuation F Γ) (P x y: F) :
    w (P*x^7 / y) = w P / w y*w x^7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]
theorem w587523 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL12: w558669) (hL17: v652425)
    (hL4: ¬ NonnegativeMaxNonnegativeCondition D w u) :
    w628919 D w δ u ≠ 0 ∧ ∀ (σ: Equiv.Perm (Fin 4)) (E: F), GamEquivCondition D w δ q (u ∘ σ) E →
      w ((∏ i, u i)^2*E^7 / u (σ 0)) ≤ w628919 D w δ u^2 ∧
      (w448512 D w δ q u (σ 0) → w ((∏ i, u i)^2*E^7 / u (σ 0)) = w628919 D w δ u^2) ∧
      (¬ w448512 D w δ q u (σ 0) → w ((∏ i, u i)^2*E^7 / u (σ 0)) < w628919 D w δ u^2) := by
  have hS: ∀ σ: Equiv.Perm (Fin 4), Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := w744202 D u hu
  have hL26 := hL17 K F D u hu w δ q h2 hA hF
  have hL13: Arithmetic.LevelSeven.dEqAdd D w δ u = w628919 D w δ u^14 := by
    unfold Arithmetic.LevelSeven.dEqAdd
    simp only [hL4, ↓reduceDIte]
    rfl
  have hL22: w628919 D w δ u^14 = (w628919 D w δ u^2)^7 := by rw [← pow_mul]
  have hM: w628919 D w δ u ≠ 0 := by
    intro h
    apply hL26.1
    rw [hL13, h]
    exact zero_pow (by norm_num)
  have hM2: w628919 D w δ u^2 ≠ 0 := pow_ne_zero _ hM
  have hR: ∀ τ: Equiv.Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ τ) = (w628919 D w δ u^2)^7 := by
    intro τ
    rw [hL26.2.1 τ, hL13, hL22]
  have hle: ∀ (σ: Equiv.Perm (Fin 4)) (E: F), GamEquivCondition D w δ q (u ∘ σ) E →
      w ((∏ i, u i)^2*E^7 / u (σ 0)) ≤ w628919 D w δ u^2 := by
    intro σ E hE
    have h := ((hL12 K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [w756926, hR] at h
    exact w099728.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, hL8, w247376⟩ := hr
    have hT' : w ((∏ i, u i)^2*E' ^ 7 / u (τ 0)) = w628919 D w δ u^2 := by
      rw [w756926, hL13, hL22] at w247376
      exact le_antisymm (w099728.1 w247376.le) (w099728.1 w247376.ge)
    have hL56: (τ⁻¹*σ: Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp: (u ∘ τ) ∘ (τ⁻¹*σ: Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have hL47: GamEquivCondition D w δ q ((u ∘ τ) ∘ (τ⁻¹*σ: Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((hL12 K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' hL8).2 _ E hL56 hL47
    rw [w756926, hR, show w 2^49 = (w 2^7)^7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := w099728.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i)^2) / w (u (σ 0)) with hC
    rw [w135469] at hT' hd' ⊢
    have hL54: w 2^7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt: C*w (E' - E)^7 < C*w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ hL54)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine w618526.1 (lt_of_not_ge fun w112245 => ?_)
      exact absurd (mul_le_mul_right w112245 C) (not_le.2 hlt)
    have hw: w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [w756926, h, hL13, hL22]
theorem w513150 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g h: F) (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g*h) = subringIdentity D g+subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w158339 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (i j: Fin 4) (hij: i ≠ j)
    (hi: w (u i) < maxCoordinateValuation w u) (hj: w (u j) < maxCoordinateValuation w u): pp D w u i j < maxWronskianRatio D w u := by
  classical
  have hL0: ∀ m, u m ≠ 0 := hu.ne
  have hL2: maxCoordinateValuation w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have hL75: w (u k) = maxCoordinateValuation w u := hk.symm
  have hom: subringIdentity D (u i / u j) = subringIdentity D (u i / u k) - subringIdentity D (u j / u k) := by
    have hq: u i / u k = (u i / u j)*(u j / u k) := by
      field_simp [hL0 i, hL0 j, hL0 k]
    have := w513150 D (u i / u j) (u j / u k) (div_ne_zero (hL0 i) (hL0 j))
      (div_ne_zero (hL0 j) (hL0 k))
    rw [← hq] at this
    rw [this]
    ring
  have hle: ∀ c: Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ maxWronskianRatio D w u := fun c =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2: (0: Γ) < maxCoordinateValuation w u^2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 hL2).symm
  rcases eq_or_ne (w (subringIdentity D (u i / u j))) 0 with h0 | h0
  ·
    have hL48: pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [hL48]
    obtain ⟨a, b, hab⟩ := hu.atTopAlgebraMap
    have hpab: pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 hL2)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (hL0 a) (hL0 b)) (pow_ne_zero 7 ?_)
      unfold subringIdentity
      exact div_ne_zero hab (div_ne_zero (hL0 a) (hL0 b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have hL34: w (subringIdentity D (u i / u j)) ≤ max (w (subringIdentity D (u i / u k))) (w (subringIdentity D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key: ∀ a b: Fin 4, w (u b) < maxCoordinateValuation w u →
        w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u a / u k)) →
        w (u a)*w (u b) = w (u i)*w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, hL75]
      have hx0: (0: Γ) < w (subringIdentity D (u i / u j))^7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have hL79: w (subringIdentity D (u i / u j))^7 ≤ w (subringIdentity D (u a / u k))^7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0: (0: Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (hL0 a)).symm
      calc w (u a)*w (u b)*w (subringIdentity D (u i / u j))^7
          < w (u a)*maxCoordinateValuation w u*w (subringIdentity D (u i / u j))^7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a)*maxCoordinateValuation w u*w (subringIdentity D (u a / u k))^7 := mul_le_mul_of_nonneg_left hL79 zero_le
    rcases le_total (w (subringIdentity D (u j / u k))) (w (subringIdentity D (u i / u k))) with hxy | hxy
    · have hx: w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u i / u k)) := by
        simpa [max_eq_left hxy] using hL34
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx: w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u j / u k)) := by
        simpa [max_eq_right hxy] using hL34
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))
theorem w914195 {F: Type} [Field F] (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0)*u (σ 1)*u (σ 2)*u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]
theorem w733460 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (M: Γ) (hM: M ≠ 0)
    (hpp: ∀ i j, pp D w u i j ≤ M) (σ: Equiv.Perm (Fin 4))
    (h0: w (u (σ 0)) < maxCoordinateValuation w u) (h2: w (u (σ 2)) = maxCoordinateValuation w u) (h3: w (u (σ 3)) = maxCoordinateValuation w u)
    (hE: w ((∏ i, u i)^2*((u ∘ σ) 0*prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)^7 / u (σ 0)) = M^2)
    (hL8: w ((∏ i, u i)^2*(prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2))^7 / u (σ 2)) ≤
      M^2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i)*gam D (u ∘ σ)^7) / maxCoordinateValuation w u^4 = M := by
  have hP := w914195 u σ
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg: gam D (u ∘ σ) = subringIdentity D (u (σ 0) / u (σ 1))+subringIdentity D (u (σ 2) / u (σ 3)) := rfl
  generalize hH: prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE hL8
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN: maxCoordinateValuation w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0: Γ) < maxCoordinateValuation w u := zero_lt_iff.2 hN
  have hM' : (0: Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with w799076
  set o := subringIdentity D (u (σ 1) / u (σ 3)) with ho
  set w802905 := subringIdentity D (u (σ 0) / u (σ 1)) with w122121
  set w538570 := subringIdentity D (u (σ 2) / u (σ 3)) with w687105
  set N := maxCoordinateValuation w u with w902749
  set C: F := P^2 / (u (σ 0)*u (σ 2)) with hC
  have hL80: w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X: F := u (σ 2)*(u (σ 0)*H / u (σ 2)^2+o*(w802905+w538570) / u (σ 2)) with hX
  set Y: F := u (σ 0)*(H / u (σ 2)) with hY
  set Z: F := o*(w802905+w538570) with hL4
  have hL52: X - Y = Z := by
    rw [hX, hY, hL4]; field_simp; ring
  have hL57: C*X^7 =
      P^2*(u (σ 0)*H / u (σ 2)^2+o*(w802905+w538570) / u (σ 2))^7 / u (σ 0) *
        u (σ 2)^6 := by
    rw [hC, hX]; field_simp; ring
  have hL70: C*Y^7 = P^2*(H / u (σ 2))^7 / u (σ 2)*u (σ 0)^6 := by
    rw [hC, hY]; field_simp
  have eZ: C*Z^7 = (u (σ 1)*u (σ 3)*o^7)*(P*(w802905+w538570)^7) := by
    rw [hC, hL4, hP]; field_simp
  have hL41: w (C*X^7) = M^2*N^6 := by
    rw [hL57, map_mul, hE, map_pow, h2]
  have hL60: w (C*Y^7) < M^2*N^6 := by
    rw [hL70, map_mul, map_pow]
    calc _ ≤ M^2*w (u (σ 0))^6 := mul_le_mul_of_nonneg_right hL8 zero_le
      _ < M^2*N^6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX: w Y < w X := by
    have h := hL60
    rw [← hL41, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have hL64: w (u (σ 1)*u (σ 3)*o^7)*w (P*(w802905+w538570)^7) = M^2*N^6 := by
    rw [← map_mul, ← eZ, ← hL52, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, hL41]
  have hL50: pp D w u (σ 1) (σ 3)*(w (P*(w802905+w538570)^7) / N^4) = M^2 := by
    unfold pp
    rw [div_mul_div_comm, hL64, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have hL19: M ≤ w (P*(w802905+w538570)^7) / N^4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M*M = M^2 := (sq M).symm
      _ = _ := hL50.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2: (0: Γ) < N^2 := pow_pos hN' _
  have hL39: (0: Γ) < N^4 := pow_pos hN' _
  have hL30: N^4 = N^2*N^2 := by rw [← pow_add]
  have e1: w (P*w802905^7) / N^4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← w902749, hP, show u (σ 0)*u (σ 1)*u (σ 2)*u (σ 3)*w802905^7 =
      u (σ 0)*u (σ 1)*w802905^7*(u (σ 2)*u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, hL30, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2: w (P*w538570^7) / N^4 =
      pp D w u (σ 2) (σ 3)*(w (u (σ 0))*w (u (σ 1)) / N^2) := by
    unfold pp
    rw [← w902749, div_mul_div_comm, ← hL30, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx: w (u (σ 0))*w (u (σ 1)) / N^2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0))*N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N*N := mul_lt_mul_of_pos_right h0 hN'
      _ = N^2 := (sq N).symm
  have hlt: w (P*w538570^7) / N^4 < M := by
    rw [e2]
    calc _ ≤ M*(w (u (σ 0))*w (u (σ 1)) / N^2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add w802905 w538570
  rcases le_total (w w538570) (w w802905) with h | h
  · rw [max_eq_left h] at hsum
    have hL31: w (P*(w802905+w538570)^7) / N^4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right hL39, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (hL19.trans hL31), le_antisymm (hL31.trans (hpp _ _)) hL19⟩
  · rw [max_eq_right h] at hsum
    have hL55: w (P*(w802905+w538570)^7) / N^4 ≤ w (P*w538570^7) / N^4 := by
      rw [div_le_div_iff_of_pos_right hL39, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (hL19.trans_lt (hL55.trans_lt hlt)) (lt_irrefl _)
theorem w298385 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ w 2 := by
  have e: δ (g*h) / (g*h) - δ g / g - δ h / h =
      (δ (g*h) - g*δ h - h*δ g) / (g*h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh: w g*w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g*h) - g*δ h - h*δ g) / (w g*w h)
      ≤ w 2*(w g*w h) / (w g*w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]
theorem w439567 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this
theorem w657175 {F: Type} [Field F] (w: Valuation F Γ) (h2: (2: F) ≠ 0) (e: F)
    (he: w e ≤ w 2): w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e*(w 2)⁻¹ ≤ w 2*(w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)
theorem w851358 {F: Type} [Field F] (w: Valuation F Γ) (a b: F) (ha: w a ≤ 1) :
    w (a*b) ≤ w b := by
  rw [map_mul]
  calc w a*w b ≤ 1*w b := mul_le_mul_left ha _
    _ = w b := one_mul _
theorem w904431 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (x y: F) (hx: x ≠ 0)
    (hy: y ≠ 0) :
    w (jjImpl D δ (1 / y) (x / y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D (x / y))) (w (subringIdentity D y))) := by
  by_cases hL21: (2: F) = 0
  · have: jjImpl D δ (1 / y) (x / y) = 0 := by simp [jjImpl, hL21]
    rw [this, map_zero]
    exact zero_le
  have hL37 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at hL37
  have hL36 := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hL36
  have hL43: D (x / y) = (D x - x / y*D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hL37
  have hL65: D (1 / y) = -(1 / y*D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hL36
  set e2 := δ (1 / y) / (1 / y)+δ y / y with w441559
  set w694113 := δ (x / y) / (x / y) - δ x / x+δ y / y with w166399
  have w759487: jjImpl D δ (1 / y) (x / y) =
      jjImpl D δ x y+e2 / 2*subringIdentity D (x / y)+w694113 / 2*subringIdentity D y := by
    simp only [jjImpl, symbol, subringIdentity, w441559, w166399]
    rw [hL43, hL65]
    field_simp
    ring
  have hL67: w e2 ≤ w 2 := by
    have h1 := w298385 w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e: e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [w441559]; ring
    rw [e]
    exact Valuation.map_sub_le w (w439567 w δ hA) h1
  have hL62: w w694113 ≤ w 2 := by
    have h1 := w298385 w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e: w694113 = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [w166399]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [w759487]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (w851358 w _ _ (w657175 w hL21 e2 hL67)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (w851358 w _ _ (w657175 w hL21 w694113 hL62)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
theorem w313204 (c X A B E M: Γ) (hX: X ≤ max A (max B E)) (hA: c*A^7 ≤ M)
    (hB: c*B^7 ≤ M) (hE: c*E^7 ≤ M): c*X^7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE
theorem w271167 (a X N: Γ) (hN: N ≠ 0) (k m: ℕ) (hm: m = k+1) :
    a*N^k*X / N^m = a / N*X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a*N^k*X*((N^k)⁻¹*N⁻¹) = N^k*(N^k)⁻¹*(a*N⁻¹*X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]
theorem w673260 (a X N: Γ) (hN: N ≠ 0): a*N*X / N^2 = a / N*X := by
  have h := w271167 a X N hN 1 2 rfl
  rwa [pow_one] at h
theorem w973164 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (g h: F): w (jjImpl D δ g h) = w (jjImpl D δ h g) := by
  have e: jjImpl D δ g h = - jjImpl D δ h g := by unfold jjImpl symbol; ring
  rw [e, Valuation.map_neg]
theorem w683242 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (h2: w 2 < 1)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) (M: Γ) (hpp: ∀ i j, pp D w u i j ≤ M)
    (hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l: Fin 4) (hij: i ≠ j) (hL58: i ≠ l)
    (hjl: j ≠ l) (hN: ∀ m, m ≠ i → w (u m) = maxCoordinateValuation w u) :
    w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u l / u j) (u i / u j))^7 ≤ M := by
  have hL2: maxCoordinateValuation w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle: w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc: w (u i) / maxCoordinateValuation w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i)*(maxCoordinateValuation w u)⁻¹ ≤ maxCoordinateValuation w u*(maxCoordinateValuation w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hL2
  have hL35: w (∏ k, u k) = w (u i)*maxCoordinateValuation w u^3 := by
    have e: ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, maxCoordinateValuation w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hL27: ∀ p q, p ≠ q → w (u i) / maxCoordinateValuation w u*w (subringIdentity D (u p / u q))^7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp: p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), w673260 _ _ _ hL2] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq: q = i
      · rw [hq] at h ⊢
        rw [mul_comm (maxCoordinateValuation w u) (w (u i)), w673260 _ _ _ hL2] at h
        exact h
      · rw [hN q hq, ← pow_two (maxCoordinateValuation w u), mul_div_right_comm, div_self (pow_ne_zero 2 hL2),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base: ∀ m a b d: Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u a / u d) (u b / u d))^7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold matrixIdentityEqToP at h
    rw [w641135] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, hL35,
      w271167 _ _ _ hL2 3 4 rfl, ha, hb, hd] at h
    exact h
  have w169351: ∀ a b d: Fin 4, w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u a / u d) (u b / u d))^7 ≤ M →
      w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u b / u d) (u a / u d))^7 ≤ M := by
    intro a b d h
    rwa [w973164]
  have hL1: ∀ a b d: Fin 4, a ≠ b → b ≠ d →
      w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u a / u d) (u b / u d))^7 ≤ M →
      w (u i) / maxCoordinateValuation w u*w (jjImpl D δ (u d / u b) (u a / u b))^7 ≤ M := by
    intro a b d hab w700477 h
    have e := w904431 D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact w313204 _ _ _ _ _ _ e h (hL27 a b hab) (hL27 b d w700477)
  clear hpp hjk hL35 hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hL58
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| hL1 _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| hL1 _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| hL1 _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| hL1 _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| hL1 _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| hL1 _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| hL1 _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| hL1 _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact hL1 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
theorem w956949 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w000943 {c B a b: Γ} (ha: c*a^7 ≤ B) (hb: c*b^7 ≤ B) :
    c*max a b^7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w954409 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL5: v870906) (M: Γ) (hM: M ≠ 0)
    (hpp: ∀ i j, pp D w u i j ≤ M) (hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1: w (u 1) = maxCoordinateValuation w u) (hu2: w (u 2) = maxCoordinateValuation w u) (hu3: w (u 3) = maxCoordinateValuation w u)
    (hL11: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < M^2)
    (hL25: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < M^2) :
    pp D w u 0 1*(w ((∏ i, u i)*gam D u^7) / maxCoordinateValuation w u^4) < M^2 := by
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hw0: ∀ x: F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have hL3: 0 < maxCoordinateValuation w u := hu1 ▸ hw0 _ (hL0 1)
  have hL78: 0 < M := zero_lt_iff.mpr hM
  have ha0: w (u 0) ≤ maxCoordinateValuation w u := by
    unfold maxCoordinateValuation
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have hL33: ∀ m, m ≠ (0: Fin 4) → w (u m) = maxCoordinateValuation w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have hL16: ∀ l: Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0)*w (jjImpl D δ (u l / u 1) (u 0 / u 1))^7 ≤ M*maxCoordinateValuation w u := by
    intro l w308160 w239942
    have h := w683242 D w δ u hL0 h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm w308160)
      (Ne.symm w239942) hL33
    rwa [div_mul_eq_mul_div, div_le_iff₀ hL3] at h
  have hom: ∀ l: Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0)*w (subringIdentity D (u l / u 1))^7 ≤ M*maxCoordinateValuation w u := by
    intro l w308160 w239942
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hL3 2), map_mul, map_mul, map_pow, hL33 l w308160, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hL3).mp ?_
    calc w (u 0)*w (subringIdentity D (u l / u 1))^7*maxCoordinateValuation w u
        ≤ maxCoordinateValuation w u*w (subringIdentity D (u l / u 1))^7*maxCoordinateValuation w u := by
          gcongr
      _ = maxCoordinateValuation w u*maxCoordinateValuation w u*w (subringIdentity D (u l / u 1))^7 := by rw [mul_right_comm]
      _ ≤ M*maxCoordinateValuation w u^2 := h
      _ = M*maxCoordinateValuation w u*maxCoordinateValuation w u := by rw [pow_two, mul_assoc]
  have hL18: w (u 0)*w (subringIdentity D (u 0 / u 1))^7 ≤ M*maxCoordinateValuation w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hL3 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hL3).mp ?_
    calc w (u 0)*w (subringIdentity D (u 0 / u 1))^7*maxCoordinateValuation w u
        = w (u 0)*maxCoordinateValuation w u*w (subringIdentity D (u 0 / u 1))^7 := by rw [mul_right_comm]
      _ ≤ M*maxCoordinateValuation w u^2 := h
      _ = M*maxCoordinateValuation w u*maxCoordinateValuation w u := by rw [pow_two, mul_assoc]
  set m: Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (subringIdentity D (u 0 / u 1))) with hm
  have hmM: w (u 0)*m^7 ≤ M*maxCoordinateValuation w u := by
    refine w000943 (w000943 ?_ ?_) hL18
    · exact w000943 (hL16 3 (by decide) (by decide))
        (w000943 (hom 3 (by decide) (by decide)) hL18)
    · exact w000943 (hL16 2 (by decide) (by decide))
        (w000943 (hom 2 (by decide) (by decide)) hL18)
  set σ: Equiv.Perm (Fin 4) := Equiv.swap 0 2*Equiv.swap 1 3 with hσ
  have s0: σ 0 = 2 := by rw [hσ]; decide
  have s1: σ 1 = 3 := by rw [hσ]; decide
  have s2: σ 2 = 0 := by rw [hσ]; decide
  have hL68: σ 3 = 1 := by rw [hσ]; decide
  have hL40: (σ*Equiv.swap 0 1: Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0: (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1: (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2: (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3: (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, hL68]
  have hK := (hL5 K F D (u ∘ σ) (w956949 D u hu σ) w δ q h2 hA hF
    (by rw [w641135, v3]; exact hu1)).2
  simp only [gam, v0, v1, v2, v3] at hK
  set A := prodMemF D δ q (u ∘ σ) with w948971
  set B := prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with w332491
  have hL6 := hL11 σ s0
  rw [s0] at hL6
  have hL15 := hL25 (σ*Equiv.swap 0 1: Equiv.Perm (Fin 4)) hL40
  have hc: u ∘ ⇑(σ*Equiv.swap 0 1: Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, hL40] at hL15
  set K0 := u 3^2*A+u 2^2*B -
    u 2*u 3*subringIdentity D (u 0 / u 1)*(subringIdentity D (u 2 / u 3)+subringIdentity D (u 0 / u 1)) with hK0
  have hS: w K0 ≤ w 2*(maxCoordinateValuation w u*m)^2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := subringIdentity D (u 0 / u 1)*gam D u with hT
  have hL71: T = u 3*(A / u 2)+u 2*(B / u 3) - K0 / (u 2*u 3) := by
    rw [hT, hK0, gam]
    field_simp [hL0 2, hL0 3]
    ring
  have hL59: w T ≤
      max (max (w (u 3*(A / u 2))) (w (u 2*(B / u 3)))) (w (K0 / (u 2*u 3))) := by
    rw [hL71]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0^2*u 1^2*u 2*u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos hL3 2) (pow_pos hL3 4)), ← map_mul]
  have hL4: u 0*u 1*subringIdentity D (u 0 / u 1)^7*((∏ i, u i)*gam D u^7) = C*T^7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [hL4]
  have hY: ∀ Y, w T ≤ w Y → w (C*Y^7) < M^2*(maxCoordinateValuation w u^2*maxCoordinateValuation w u^4) →
      w (C*T^7) < M^2*(maxCoordinateValuation w u^2*maxCoordinateValuation w u^4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T^7), map_mul w C (Y^7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have hL66: maxCoordinateValuation w u^2*maxCoordinateValuation w u^4 = maxCoordinateValuation w u^6 := by rw [← pow_add]
  rw [hL66] at hY ⊢
  rcases le_max_iff.mp hL59 with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e: C*(u 3*(A / u 2))^7 = (∏ i, u i)^2*(A / u 2)^7 / u 2*u 3^6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hL0 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hL3 6)).mpr hL6
    · refine hY _ h ?_
      have e: C*(u 2*(B / u 3))^7 = (∏ i, u i)^2*(B / u 3)^7 / u 3*u 2^6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hL0 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hL3 6)).mpr hL15
  · refine hY _ h ?_
    have e: C*(K0 / (u 2*u 3))^7*(u 2^6*u 3^6) = u 0^2*u 1^2*K0^7 := by
      rw [hC]
      field_simp [hL0 2, hL0 3]
    have hw: w (u 2^6*u 3^6) = maxCoordinateValuation w u^6*maxCoordinateValuation w u^6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C*(K0 / (u 2*u 3))^7)*(maxCoordinateValuation w u^6*maxCoordinateValuation w u^6) =
        w (u 0^2*u 1^2*K0^7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos hL3 6) (pow_pos hL3 6))).mp ?_
    rw [e']
    have h7: w 2^7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0^2*u 1^2*K0^7) = w (u 0)^2*maxCoordinateValuation w u^2*w K0^7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0)^2*maxCoordinateValuation w u^2*(w 2*(maxCoordinateValuation w u*m)^2)^7 := by
          gcongr
      _ = w 2^7*((w (u 0)*m^7)^2*maxCoordinateValuation w u^16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show maxCoordinateValuation w u^16 = maxCoordinateValuation w u^2*maxCoordinateValuation w u^(2*7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2^7*((M*maxCoordinateValuation w u)^2*maxCoordinateValuation w u^16) := by
          gcongr
      _ < (M*maxCoordinateValuation w u)^2*maxCoordinateValuation w u^16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos hL78 hL3) 2)
            (pow_pos hL3 16)) h7
      _ = M^2*maxCoordinateValuation w u^6*(maxCoordinateValuation w u^6*maxCoordinateValuation w u^6) := by
          have e1: (M*maxCoordinateValuation w u)^2*maxCoordinateValuation w u^16 = M^2*maxCoordinateValuation w u^18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2: M^2*maxCoordinateValuation w u^6*(maxCoordinateValuation w u^6*maxCoordinateValuation w u^6) = M^2*maxCoordinateValuation w u^18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]
theorem w817659 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (τ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩
theorem w987245 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (ρ: Equiv.Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ ρ) =
      w ((∏ i, u i)*jjImpl D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3))^7) / maxCoordinateValuation w u^4 := by
  unfold matrixIdentityEqToP
  rw [w641135, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl
theorem w847804 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a b c e: Fin 4)
    (hP: ∏ i, u i = u a*u b*(u c*u e)) :
    w ((∏ i, u i)*subringIdentity D (u a / u b)^7) / maxCoordinateValuation w u^4 ≤ pp D w u a b := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN: 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show maxCoordinateValuation w u^4 = maxCoordinateValuation w u^2*maxCoordinateValuation w u^2 by rw [← pow_add],
    show u a*u b*(u c*u e)*subringIdentity D (u a / u b)^7 =
      u a*u b*subringIdentity D (u a / u b)^7*(u c*u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)
theorem w277202 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (P: F) (N: Γ) (g h: F) :
    w (P*jjImpl D δ g h^7) / N = w (P*jjImpl D δ h g^7) / N := by
  have e: jjImpl D δ g h = -jjImpl D δ h g := by
    unfold jjImpl symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]
theorem w702292 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (P: F) (N M: Γ) (a b c: Fin 4)
    (h1: w (P*jjImpl D δ (u a / u c) (u b / u c)^7) / N ≤ M)
    (h3: w (P*subringIdentity D (u a / u b)^7) / N ≤ M) (h4: w (P*subringIdentity D (u b / u c)^7) / N ≤ M) :
    w (P*jjImpl D δ (u c / u b) (u a / u b)^7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := w904431 D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key: ∀ z: F, w (jjImpl D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P*jjImpl D δ (1 / (u b / u c)) (u a / u c / (u b / u c))^7) / N ≤
        w (P*z^7) / N := by
    intro z hz
    have hmono: ∀ A B: Γ, A ≤ B → w P*A^7 / N ≤ w P*B^7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4
theorem w706664 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL5: v870906) (M: Γ) (hM: M ≠ 0)
    (hpp: ∀ i j, pp D w u i j ≤ M) (hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0: w (u 0) = maxCoordinateValuation w u) (hu2: w (u 2) = maxCoordinateValuation w u) (hu3: w (u 3) = maxCoordinateValuation w u)
    (hL11: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < M^2)
    (hL25: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < M^2) :
    pp D w u 1 0*(w ((∏ i, u i)*gam D (u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)))^7) /
      maxCoordinateValuation w u^4) < M^2 := by
  set τ: Equiv.Perm (Fin 4) := Equiv.swap 0 1*Equiv.swap 2 3 with hτ
  have e0: τ 0 = 1 := by rw [hτ]; decide
  have e1: τ 1 = 0 := by rw [hτ]; decide
  have e2: τ 2 = 3 := by rw [hτ]; decide
  have w694113: τ 3 = 2 := by rw [hτ]; decide
  have hL0 := hu.ne
  have hP: ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN: maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := w641135 w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have hL7: ∀ a b c e: Fin 4, ∏ i, u i = u a*u b*(u c*u e) →
      w ((∏ i, u i)*subringIdentity D (u a / u b)^7) / maxCoordinateValuation w u^4 ≤ M := fun a b c e h =>
    (w847804 D w u hL0 a b c e h).trans (hpp a b)
  have hL61: w ((∏ i, u i)*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^7) / maxCoordinateValuation w u^4 ≤ M := by
    have := hjk 0
    rw [w987245] at this
    exact this
  have w456038: w ((∏ i, u i)*jjImpl D δ (u 0 / u 3) (u 2 / u 3)^7) / maxCoordinateValuation w u^4 ≤ M := by
    have := hjk 1
    rw [w987245] at this
    exact this
  have w475049: w ((∏ i, u i)*jjImpl D δ (u 0 / u 3) (u 1 / u 3)^7) / maxCoordinateValuation w u^4 ≤ M := by
    have := hjk 2
    rw [w987245, w277202] at this
    exact this
  have w303567: w ((∏ i, u i)*jjImpl D δ (u 1 / u 0) (u 2 / u 0)^7) / maxCoordinateValuation w u^4 ≤ M := by
    have := hjk 3
    rw [w987245] at this
    exact this
  have hL46: ∀ k, matrixIdentityEqToP D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ*Equiv.swap 0 k) from rfl, w987245]
    fin_cases k
    · show w ((∏ i, u i)*jjImpl D δ (u 0 / u 2) (u 3 / u 2)^7) / maxCoordinateValuation w u^4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u hL0 _ _ M 0 2 3 w456038
        (hL7 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (hL7 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i)*jjImpl D δ (u 1 / u 2) (u 3 / u 2)^7) / maxCoordinateValuation w u^4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u hL0 _ _ M 1 2 3 hL61
        (hL7 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (hL7 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i)*jjImpl D δ (u 0 / u 2) (u 1 / u 2)^7) / maxCoordinateValuation w u^4 ≤ M
      exact w702292 D w δ h2 hA u hL0 _ _ M 1 2 0 w303567
        (hL7 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (hL7 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i)*jjImpl D δ (u 0 / u 1) (u 3 / u 1)^7) / maxCoordinateValuation w u^4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u hL0 _ _ M 0 1 3 w475049
        (hL7 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (hL7 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have hL6: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i)^2*(prodMemF D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0))^7 / (u ∘ τ) (σ 0)) <
        M^2 := by
    intro σ hσ
    have := hL25 (τ*σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have hL15: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i)^2*(prodMemF D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0))^7 / (u ∘ τ) (σ 0)) <
        M^2 := by
    intro σ hσ
    have := hL11 (τ*σ) (by rw [Equiv.Perm.mul_apply, hσ, w694113])
    rw [hP]
    exact this
  have hv1: w ((u ∘ τ) 1) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have hL49: w ((u ∘ τ) 2) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have hL69: w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, w694113]; exact hu2
  have f := w954409 D (u ∘ τ) (w817659 D u hu τ) w δ q h2 hA hF hL5 M hM hpp' hL46 hv1 hL49
    hL69 hL6 hL15
  have hp: pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f
theorem w625854 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (a b: F) (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w221901 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w376747 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (hN: ∀ i, w (u i) = maxCoordinateValuation w u) (k: Fin 4) (E: F) :
    w ((∏ i, u i)^2*(E / u k)^7 / u k) = w E^7 := by
  have hL63: w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1: ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self hL63]
  have h2: (∏ i, u i)^2*(E / u k)^7 / u k = E^7*(∏ i, (u i / u k))^2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]
theorem w932381 (a b c: Γ) (ha: a^7 ≤ c) (hb: b^7 ≤ c): max a b^7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w720672 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL5: v870906) (M: Γ) (hM: M ≠ 0)
    (hpp: ∀ i j, pp D w u i j ≤ M) (hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN: ∀ i, w (u i) = maxCoordinateValuation w u)
    (hL76: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) = M^2)
    (hL11: ∀ σ: Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < M^2) :
    pp D w u 0 3*(w ((∏ i, u i)*gam D u^7) / maxCoordinateValuation w u^4) = M^2 := by
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hL2: maxCoordinateValuation w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (hL0 0)
  have hL23: 0 < M := zero_lt_iff.2 hM
  have hL32: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hL2)
  have hom: ∀ i j, w (subringIdentity D (u i / u j))^7 ≤ M := fun i j => by rw [← hL32]; exact hpp i j
  have hL16: ∀ l: Fin 4, l ≠ 0 → l ≠ 3 → w (jjImpl D δ (u l / u 3) (u 0 / u 3))^7 ≤ M := by
    intro l w308160 w491648
    have := w683242 D w δ u hL0 h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm w308160) (Ne.symm w491648)
      (fun m _ => hN m)
    rwa [hN 0, div_self hL2, one_mul] at this
  have hL28: ∀ l: Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3)^7 ≤ M :=
    fun l w308160 w491648 => w932381 _ _ _ (hL16 l w308160 w491648) (w932381 _ _ _ (hom _ _) (hom _ _))
  have hs0: (Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1: (Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have hL53: (Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have hL77: (Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have hL38: (Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 0 1: Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (hL5 K F D (u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4)))
    (w221901 D u hu _) w δ q h2 hA hF (by rw [w641135]; exact hN _)).2
  have hL10 := hL76 (Equiv.swap 0 1*Equiv.swap 1 2) hs0
  have hL6 := hL11 (Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 0 1) hL38
  rw [hs0, w376747 w u hL0 hN] at hL10
  rw [hL38, w376747 w u hL0 hN] at hL6
  have e2: prodMemF D δ q (u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      prodMemF D δ q ((u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at hL6
  simp only [Function.comp_apply, hs0, hs1, hL53, hL77, gam] at hK
  generalize prodMemF D δ q (u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4))) = A1 at hK hL10
  generalize prodMemF D δ q ((u ∘ ⇑(Equiv.swap 0 1*Equiv.swap 1 2: Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK hL6
  have hT: max (max (w (u 2)*size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1)*size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3*subringIdentity D (u 0 / u 3)))^7 ≤
      maxCoordinateValuation w u^7*M := by
    refine w932381 _ _ _ (w932381 _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (hL28 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (hL28 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have w503105: w 2^7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM: 0 < maxCoordinateValuation w u^7*M := mul_pos (pow_pos (zero_lt_iff.2 hL2) 7) hL23
  have hX: w (u 2^2*A1+u 1^2*A2 -
      u 1*u 2*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))) <
      maxCoordinateValuation w u^2*w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2^7*(maxCoordinateValuation w u^7*M)^2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (maxCoordinateValuation w u^7*M)^2 := mul_lt_of_lt_one_left (pow_pos hNM 2) w503105
      _ = (maxCoordinateValuation w u^2*w A1)^7 := by rw [mul_pow, mul_pow, hL10, ← pow_mul, ← pow_mul]
  have hL44: w (u 1^2*A2) < maxCoordinateValuation w u^2*w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (hL10 ▸ hL6))
      (pow_pos (zero_lt_iff.2 hL2) 2)
  have hsplit: u 1*u 2*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) =
      u 2^2*A1+(u 1^2*A2 - (u 2^2*A1+u 1^2*A2 -
        u 1*u 2*subringIdentity D (u 0 / u 3)*(subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)))) := by ring
  have hL14 := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at hL14
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w hL44 hX
  simp only [map_mul, map_pow, hN] at hL14
  rw [← sq, mul_assoc] at hL14
  have hL72: w (subringIdentity D (u 0 / u 3))*w (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hL2) hL14
  have hL29: w (subringIdentity D (u 0 / u 3))^7*w (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))^7 = M^2 := by
    rw [← mul_pow, hL72, hL10]
  have hg' : M ≤ w (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3))^7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt hL23)
    rw [hL29, ← sq] at this
    exact lt_irrefl _ this
  have hL45: gam D u = (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) - 2*subringIdentity D (u 1 / u 2) := by
    unfold gam
    rw [w625854 D _ _ (hL0 0) (hL0 1), w625854 D _ _ (hL0 2) (hL0 3),
      w625854 D _ _ (hL0 1) (hL0 2), w625854 D _ _ (hL0 0) (hL0 3)]
    ring
  have hL73: w (2*subringIdentity D (u 1 / u 2)) < w (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left hL23 w503105)
  have hL51: w (gam D u) = w (subringIdentity D (u 1 / u 2)+subringIdentity D (u 0 / u 3)) := by
    rw [hL45]; exact Valuation.map_sub_eq_of_lt_left w hL73
  have hP: w (∏ i, u i) = maxCoordinateValuation w u^4 := by
    rw [map_prod]; simp [hN]
  rw [hL32 0 3, map_mul, map_pow, hP, hL51, mul_div_cancel_left₀ _ (pow_ne_zero 4 hL2)]
  exact hL29
theorem w697230 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hN: ∀ i, w (u i) = maxCoordinateValuation w u) (hu: ∀ i, u i ≠ 0)
    (G: Γ) (h: pp D w u 0 1*G < pp D w u 0 3*G) :
    w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)) := by
  have hn: maxCoordinateValuation w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key: ∀ j, pp D w u 0 j = w (subringIdentity D (u 0 / u j))^7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show maxCoordinateValuation w u*maxCoordinateValuation w u*w (subringIdentity D (u 0 / u j))^7 =
        w (subringIdentity D (u 0 / u j))^7*maxCoordinateValuation w u^2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'
end w784965
theorem w261619: w914093 := by
  intro hL74 K F _ _ _ _ _ D u hu w δ q w503105 hA hF hL4 w575353 r1 w563869 w128700
  obtain ⟨⟨_, _, hL5, _⟩, hL17, _, hL12, _, _⟩ := hL74
  have hL20 := w784965.w069179 D w u hL4
  obtain ⟨hM, hB⟩ := w784965.w587523 D u hu w δ q w503105 hA hF hL12 hL17 hL4
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep: maxWronskianRatio D w u ≤ w784965.w628919 D w δ u := le_max_left _ _
  have hpp: ∀ i j, pp D w u i j ≤ w784965.w628919 D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk: ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ w784965.w628919 D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have hL9 := w784965.w641135 w u
  have ty1: ∀ σ: Equiv.Perm (Fin 4), w (u (σ 0)) = maxCoordinateValuation w u →
      GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => hL20 (σ*Equiv.swap 1 i.succ: Equiv.Perm (Fin 4)), Or.inl ⟨by rw [hL9]; exact h, rfl⟩⟩
  have lo: ∀ k: Fin 4, w (u k) = maxCoordinateValuation w u → ¬ w448512 D w δ q u k → ∀ σ: Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i)^2*(prodMemF D δ q (u ∘ σ) / u (σ 0))^7 / u (σ 0)) < w784965.w628919 D w δ u^2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have hL24: ∀ σ: Equiv.Perm (Fin 4), w (u (σ 0)) < maxCoordinateValuation w u → w (u (σ 2)) = maxCoordinateValuation w u →
      w (u (σ 3)) = maxCoordinateValuation w u → w448512 D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = w784965.w628919 D w δ u ∧
        w ((∏ i, u i)*gam D (u ∘ σ)^7) / maxCoordinateValuation w u^4 = w784965.w628919 D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs: GamEquivCondition D w δ q (u ∘ σ) ((u ∘ σ) 0*prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
        subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => hL20 (σ*Equiv.swap 1 i.succ: Equiv.Perm (Fin 4)), Or.inr ⟨by rw [hL9]; exact h0,
        by rw [hL9]; exact h2, by rw [hL9]; exact h3, rfl⟩⟩
    have e2: (σ*Equiv.swap 0 2: Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have hL8 := (hB (σ*Equiv.swap 0 2: Equiv.Perm (Fin 4)) _ (ty1 (σ*Equiv.swap 0 2: Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at hL8
    exact w784965.w733460 D w δ q u hL0 _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) hL8
  have hL42: ∀ σ: Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have w641148: ∀ k: Fin 4, w (u k) < maxCoordinateValuation w u → w448512 D w δ q u k → ∀ j, j ≠ k → w (u j) = maxCoordinateValuation w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, w247376⟩ := hr
    subst hσ
    have hr' : w448512 D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, w247376⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (hL20 σ)
    · rw [hL9] at h1; exact absurd h1 hk.ne
    · rw [hL9] at h2 h3
      have hp := (hL24 σ hk h2 h3 hr').1
      have h1: w (u (σ 1)) = maxCoordinateValuation w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := w784965.w158339 D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases hL42 σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0: w (u 0) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := w641148 0 h0 w575353
    have p := hL24 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) w575353
    have p1: pp D w u 0 1 = w784965.w628919 D w δ u := p.1
    have p2: w ((∏ i, u i)*gam D u^7) / maxCoordinateValuation w u^4 = w784965.w628919 D w δ u := p.2
    have f := w784965.w954409 D u hu w δ q w503105 hA hF hL5 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) w563869) (lo 3 (hb 3 (by decide)) w128700)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1: w (u 1) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := w641148 1 h1 r1
    have t0: (Equiv.swap 0 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1: (Equiv.swap 0 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2: (Equiv.swap 0 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have w823203: (Equiv.swap 0 1*Equiv.swap 2 3: Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := hL24 (Equiv.swap 0 1*Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [w823203]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := w784965.w706664 D u hu w δ q w503105 hA hF hL5 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) w563869) (lo 3 (hb 3 (by decide)) w128700)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN: ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := w784965.w954409 D u hu w δ q w503105 hA hF hL5 _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 w563869)
    (lo 3 hu3 w128700)
  have h := w784965.w720672 D u hu w δ q w503105 hA hF hL5 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 w563869)
  exact w784965.w697230 D w u hN hL0 _ (by rw [h]; exact f)
end Arithmetic.LevelSeven
end
end

/- P.M29753 · DirectionalValuations.ArithmeticLevelSeven -/
section
namespace Arithmetic.LevelSeven
theorem w249786: w183809 := w908850 (w316556 w486335) w661686 w261619 w486335
theorem w041813: w365096 := w803883 w486335
end Arithmetic.LevelSeven
end

/- P.M58456 · DirectionalValuations.MultiplicativeOfLex -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w462490
def mk (x: ℝ) (k: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem v935861 (x y: ℝ) (k j: ℤ): mk x k*mk y j = mk (x+y) (k+j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem w857264 (x: ℝ) (k: ℤ): logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]
theorem w318744 (x: ℝ) (k: ℤ): primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]
theorem w177997 (γ: Γ) (h: γ ≠ 0): ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩
theorem w557184 (x y: ℝ) (k j: ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex
theorem v433296: (1: Γ) = mk 0 0 := rfl
theorem w453810: logLeNatAbs (1: Γ) = 0 := by rw [v433296, w857264]
theorem w309752 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [v935861]; simp only [w857264]
theorem w814998 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [w453810]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w693358 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem w686263 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: a ≤ b) (hl: logLeNatAbs a = logLeNatAbs b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264, w318744] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega
theorem w982526 {a b: Γ} (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  simp only [w857264] at h
  refine not_le.mp fun h' => ?_
  rw [w557184] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith
theorem w805300 {a: Γ} (ha: a ≠ 0) (h: a < 1) (hL9: primrecSucc a = 0): logLeNatAbs a < 0 := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  simp only [w857264]; simp only [w318744] at hL9
  have hk: k = 0 := by omega
  subst hk
  rw [v433296] at h
  have h2: ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [w557184] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2
theorem w274894 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w841164 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D): S.finsuppStrictBound 2 < 1 ∧ logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
  have h2: (2: F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hL16: (2: F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0: S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, w805300 ((Valuation.ne_zero_iff _).mpr hL16) h0 (S.hPrimrecSuccEqZero 2)⟩
theorem w280035 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir): S.w d 2 < 1 := by
  apply w982526 one_ne_zero
  rw [S.size, w453810]; exact (w841164 S).2
end w462490
theorem w462490: w715914 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hL1 w285542
  obtain ⟨_, w607907, hL15, hL2, w315391, _⟩ := hL
  simp only [SubmoduleCondition, not_forall, not_lt, exists_prop] at w285542
  obtain ⟨hL0, E, hE, hRE⟩ := w285542
  have w573381: SubMatrixRelEqCases D (u ∘ hL0) := w462490.w274894 hu hL0
  obtain ⟨h0, w667311⟩ := w462490.w841164 S
  have hL6 := w607907 K F D u hu S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity hF0
  have hL14 := ((hL2 K F D (u ∘ hL0) w573381 S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity hF0).2 E hE).1
  have hL7: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ hL0) = dEqAdd D S.finsuppStrictBound S.δ0 u := hL6.2.1 hL0
  have hL5: isUnitIffEval S.finsuppStrictBound (u ∘ hL0) E = dEqAdd D S.finsuppStrictBound S.δ0 u := le_antisymm (hL7 ▸ hL14) hRE
  have hL11: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hL6.1
  have hy0: S.finsuppStrictBound ((∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0)^7 = dEqAdd D S.finsuppStrictBound S.δ0 u := hL5
  have hy: (∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact hL11 hy0.symm
  have hL4: E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => primrecSucc (S.w d (((∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0)^7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold v739766
  have hd := w462490.w280035 S d
  have hSd := w607907 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (hL1 d)
  obtain ⟨σ', E', hσ', w745764⟩ :=
    (hL2 K F D (u ∘ hL0) w573381 (S.w d) (S.δ d) (q d) hd (S.ap d) (hL1 d)).1 0
  have hN' := ((hL2 K F D ((u ∘ hL0) ∘ σ') (w462490.w274894 w573381 σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (hL1 d)).2 E' w745764).1
  have hL12: dEqAdd D (S.w d) (S.δ d) ((u ∘ hL0) ∘ σ') = dEqAdd D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (hL0*σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have hL3 := w315391 K F D (u ∘ hL0) w573381 S q0 q hB hF0 hL1 d σ' E E' hσ' hE w745764
  rw [hL7, ← hL5] at hL3
  simp only [isUnitIffEval, mul_div_right_comm _ (_^7), map_mul, map_pow] at hL3
  have hL10: S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc: S.finsuppStrictBound ((∏ i, (u ∘ hL0) i)^2 / (u ∘ hL0) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => w573381.ne i))
        (w573381.ne 0)
    set c := S.finsuppStrictBound ((∏ i, (u ∘ hL0) i)^2 / (u ∘ hL0) 0) with w215133
    have ha: S.finsuppStrictBound E ≠ 0 := (Valuation.ne_zero_iff _).mpr hL4
    have hb: S.finsuppStrictBound (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht: S.finsuppStrictBound 2 ≠ 0 := fun h2 => by rw [h2] at w667311; simp [logLeNatAbs] at w667311
    have key := w462490.w693358 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) hL3
    rw [w462490.w814998 (mul_ne_zero hc (pow_ne_zero _ hb)),
      w462490.w309752 hc (pow_ne_zero _ hb), w462490.w814998 hb,
      w462490.w309752 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      w462490.w814998 ht, w462490.w814998 (mul_ne_zero hc (pow_ne_zero _ ha)),
      w462490.w309752 hc (pow_ne_zero _ ha), w462490.w814998 ha] at key
    push_cast at key
    have hlt: S.w d (E' - E) < S.w d E := by
      apply w462490.w982526 ((Valuation.ne_zero_iff _).mpr hL4)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have hL8 := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he: E+(E' - E) = E' := by ring
    rwa [he] at hL8
  have hp: ∏ i, ((u ∘ hL0) ∘ σ') i = ∏ i, (u ∘ hL0) i := Equiv.prod_comp σ' (u ∘ hL0)
  have hL17: ((u ∘ hL0) ∘ σ') 0 = (u ∘ hL0) 0 := by simp [hσ']
  have hL13: S.w d ((∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0) =
      S.w d ((∏ i, ((u ∘ hL0) ∘ σ') i)^2*E' ^ 7 / ((u ∘ hL0) ∘ σ') 0) := by
    rw [hp, hL17]; simp only [map_mul, map_div₀, map_pow, hL10]
  have hle: S.w d (((∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0)^7) ≤
      dEqAdd D (S.w d) (S.δ d) u := by
    rw [map_pow, hL13, ← hL12]; exact hN'
  have hlg: logLeNatAbs (S.w d (((∏ i, (u ∘ hL0) i)^2*E^7 / (u ∘ hL0) 0)^7)) =
      logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (hL15 K F D u hu S q0 q hB hF0 hL1 d).symm
  exact w462490.w686263 ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg
end Arithmetic.LevelSeven
end
end

/- P.M27133 · DirectionalValuations.NeZeroIffExistsSupInduction -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w092160
theorem w127348 (x: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x: Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]
theorem w802239: primrecSucc (0: Γ) = 0 := by simp [primrecSucc]
theorem normRightCongrRight: primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w127348]; simp
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul, ofLex_add, Prod.snd_add]
  ring
theorem w234412 (a: Γ): primrecSucc a⁻¹ = -primrecSucc a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w802239]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, w127348, w127348]
  simp
theorem w922447 {a b: Γ} (ha: 0 ≤ primrecSucc a) (hb: 0 ≤ primrecSucc b): 0 ≤ primrecSucc (a*b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [w802239]
  rw [w295601 h1 h2]; omega
theorem w780124 {a b: Γ} (ha: primrecSucc a ≤ 0) (hb: primrecSucc b ≤ 0): primrecSucc (a*b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [w802239]
  rw [w295601 h1 h2]; omega
theorem w627039 {a: Γ} (ha: 0 ≤ primrecSucc a) (n: ℕ): 0 ≤ primrecSucc (a^n) := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact w922447 ih ha
theorem w800397 {a: Γ} (ha: primrecSucc a ≤ 0) (n: ℕ): primrecSucc (a^n) ≤ 0 := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact w780124 ih ha
theorem w892164 {a b: Γ} (ha: 0 ≤ primrecSucc a) (hb: primrecSucc b ≤ 0): 0 ≤ primrecSucc (a / b) := by
  rw [div_eq_mul_inv]; exact w922447 ha (by rw [w234412]; omega)
theorem w897151 {a b: Γ} (ha: primrecSucc a ≤ 0) (hb: 0 ≤ primrecSucc b): primrecSucc (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact w780124 ha (by rw [w234412]; omega)
theorem w334567 {a b: Γ} (ha: 0 ≤ primrecSucc a) (hb: 0 ≤ primrecSucc b): 0 ≤ primrecSucc (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w407611 {a b: Γ} (ha: primrecSucc a ≤ 0) (hb: primrecSucc b ≤ 0): primrecSucc (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem w477055 {a b: Γ} (ha: 0 ≤ primrecSucc a) (hb: 0 ≤ primrecSucc b): 0 ≤ primrecSucc (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption
theorem w173884 {a b: Γ} (ha: primrecSucc a ≤ 0) (hb: primrecSucc b ≤ 0): primrecSucc (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption
theorem w032758: (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
theorem w304720 {ι: Type*} (s: Finset ι) (f: ι → Γ) (h: ∀ i, 0 ≤ primrecSucc (f i)) :
    0 ≤ primrecSucc (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ primrecSucc a) (by rw [w032758]; simp [w802239])
    (fun _ ha _ hb => w334567 ha hb) (fun i _ => h i)
theorem w756204 {ι: Type*} (s: Finset ι) (f: ι → Γ) (h: ∀ i, primrecSucc (f i) ≤ 0) :
    primrecSucc (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => primrecSucc a ≤ 0) (by rw [w032758]; simp [w802239])
    (fun _ ha _ hb => w407611 ha hb) (fun i _ => h i)
section
variable {K F: Type} [Field K] [Field F] [Algebra K F]
def U (R: Subalgebra K F) (x: F): Prop := x ∈ R ∧ x⁻¹ ∈ R
variable {R: Subalgebra K F}
theorem w342495 {x y: F} (hx: U R x) (hy: U R y): U R (x*y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩
theorem w340419 {x: F} (hx: U R x): U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
theorem w247233 {x y: F} (hx: U R x) (hy: U R y): U R (x / y) := by
  rw [div_eq_mul_inv]; exact w342495 hx (w340419 hy)
theorem w636853 {x: F} (hx: U R x): U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩
theorem w375990 {x: F} (hx: U R x) (n: ℕ): U R (x^n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩
theorem w773510: U R (2: F) :=
  ⟨by have := R.algebraMap_mem (2: K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹: K); rwa [map_inv₀, map_ofNat] at this⟩
def w996845 (R: Subalgebra K F) (v: Fin 4 → F): Prop := ∀ i j, U R (v i) ∧ U R (v i+v j)
theorem w938622 {v: Fin 4 → F} (h: w996845 R v) (σ: Equiv.Perm (Fin 4)): w996845 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)
theorem w839756 {v: Fin 4 → F} (h: w996845 R v) (i: Fin 3): w996845 R (toFunInvFun i v) :=
  w938622 h _
theorem w475477 {v: Fin 4 → F} (h: w996845 R v): w996845 R (existsFrameFlat v) := by
  have key: ∀ i, ∃ j, existsFrameFlat v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b
variable {D: Derivation K F F} {δ q: F → F}
theorem w844179 (hD: ∀ g ∈ R, D g ∈ R) {g: F} (hg: U R g): Arithmetic.LevelSeven.subringIdentity D g ∈ R := by
  unfold Arithmetic.LevelSeven.subringIdentity; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2
theorem w645524 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) {g h: F} (hg: U R g)
    (hh: U R h): Arithmetic.LevelSeven.jjImpl D δ g h ∈ R := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (w342495 hg hh).2) w773510.2
theorem w001952 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hq: ∀ g ∈ R, q g ∈ R)
    {g h: F} (hg: U R g) (hh: U R h): Arithmetic.LevelSeven.natDegreeIdentity D δ q g h ∈ R := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  have e1: q g / g^2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (w375990 hg 2).2
  have e2: q h / h^2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (w375990 hh 2).2
  have a := w645524 hD hδ hg hh
  have b := w844179 hD hg
  have c := w844179 hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)
variable {w: Valuation F Γ}
theorem w972448 (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) {x: F} (hx: U R x): primrecSucc (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, w234412] at h2; omega
end
end w092160
namespace w092160
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {R: Subalgebra K F}
  {D: Derivation K F F} {δ q: F → F} {w: Valuation F Γ} {v: Fin 4 → F}
theorem w919318 {x y: F} (hx: x ∈ R) (hy: U R y): x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2
theorem w898658 (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (w573381: w996845 R v): primrecSucc (maxCoordinateValuation w v) = 0 := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  have h1 := w304720 Finset.univ (fun i => w (v i)) fun i => (w972448 hw (w573381 i i).1).ge
  have h2 := w756204 Finset.univ (fun i => w (v i)) fun i => (w972448 hw (w573381 i i).1).le
  omega
theorem w209115 (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (w573381: w996845 R v): primrecSucc (smallerPairValuationRatio w v) = 0 := by
  unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
  have a: ∀ i, primrecSucc (w (v i)) = 0 := fun i => w972448 hw (w573381 i i).1
  have n := w898658 hw w573381
  have h1 := w892164 (w477055 (w334567 (a 0).ge (a 1).ge) (w334567 (a 2).ge (a 3).ge)) n.le
  have h2 := w897151 (w173884 (w407611 (a 0).le (a 1).le) (w407611 (a 2).le (a 3).le)) n.ge
  omega
theorem w985541 (hD: ∀ g ∈ R, D g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (w573381: w996845 R v) (i j: Fin 4) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.pp D w v i j) := by
  unfold Arithmetic.LevelSeven.pp
  exact w892164 (hw _ (mul_mem (mul_mem (w573381 i i).1.1 (w573381 j j).1.1)
    (pow_mem (w844179 hD (w247233 (w573381 i i).1 (w573381 j j).1)) 7))) (w800397 (w898658 hw w573381).le 2)
theorem w174361 (hD: ∀ g ∈ R, D g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (w573381: w996845 R v) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w v) := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact w304720 _ _ fun c => w985541 hD hw w573381 c.1 c.2
theorem w520858 (hD: ∀ g ∈ R, D g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (w573381: w996845 R v) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.pairedWronskianRatio D w v) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  exact w334567 (w985541 hD hw w573381 0 1) (w985541 hD hw w573381 2 3)
theorem w380816 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (w573381: w996845 R v): 0 ≤ primrecSucc (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ v) := by
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  exact w892164 (hw _ (mul_mem (prod_mem fun i _ => (w573381 i i).1.1)
    (pow_mem (w645524 hD hδ (w247233 (w573381 1 1).1 (w573381 3 3).1) (w247233 (w573381 2 2).1 (w573381 3 3).1)) 7)))
    (w800397 (w898658 hw w573381).le 4)
theorem w826639 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (w573381: w996845 R v) :
    Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ v ∈ R := by
  unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
  exact w919318 (mul_mem (w573381 0 1).2.1
    (w645524 hD hδ (w247233 (w573381 1 1).1 (w573381 3 3).1) (w247233 (w573381 0 1).2 (w573381 3 3).1)))
    (w342495 (w573381 1 1).1 (w573381 3 3).1)
theorem w076376 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (w573381: w996845 R v): 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) := by
  unfold Arithmetic.LevelSeven.maxNonnegative
  split_ifs
  · exact w922447 (hw _ (mul_mem (prod_mem fun i _ => (w573381 i i).1.1)
      (pow_mem (w826639 hD hδ w573381) 7))) (w627039 (w898658 hw w573381).ge 3)
  · exact w380816 hD hδ hw w573381
  · exact w380816 hD hδ hw (w475477 w573381)
theorem w843577 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (w573381: w996845 R v): 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  have e := w174361 hD hw w573381
  have n := w520858 hD hw w573381
  have s := w209115 hw w573381
  have j := w076376 hD hδ hw w573381
  have a: primrecSucc (w (v 0+v 1)) = 0 := w972448 hw (w573381 0 1).2
  have m := w898658 hw w573381
  exact w334567 (w334567 (w627039 (w922447 e n) 7)
    (w627039 (w892164 (w922447 (w627039 (w892164 a.ge m.le) 7) (w627039 e 2)) (w800397 s.le 5)) 7))
    (w334567 (w922447 (w627039 (w922447 s.ge e) 6) (w627039 j 8)) (w627039 j 14))
theorem w655031 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (w573381: w996845 R v): 0 ≤ primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ v) := by
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact w843577 hD hδ hw (w839756 w573381 _)
  · exact w627039 (w334567 (w174361 hD hw w573381) (w304720 _ _ fun _ => w380816 hD hδ hw (w938622 w573381 _))) 14
theorem w705612 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hq: ∀ g ∈ R, q g ∈ R)
    (w573381: w996845 R v): Arithmetic.LevelSeven.prodMemF D δ q v ∈ R := by
  unfold Arithmetic.LevelSeven.prodMemF
  exact w001952 hD hδ hq (w247233 (w636853 (w573381 1 1).1) (w573381 3 3).1)
    (w247233 (w636853 (w573381 2 2).1) (w573381 3 3).1)
theorem w441541 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hq: ∀ g ∈ R, q g ∈ R)
    (w573381: w996845 R v) (hs: v 0+v 1+v 2+v 3 = 0) (h3: v 3 ≠ 0) :
    Arithmetic.LevelSeven.gam_3 D δ q v ∈ R := by
  have hb: U R ((v 0+v 1) / v 3) := w247233 (w573381 0 1).2 (w573381 3 3).1
  have hU: U R (-v 1 / v 3) := w247233 (w636853 (w573381 1 1).1) (w573381 3 3).1
  have e: 1+(v 0+v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1: U R ((1+(v 0+v 1) / v 3)^2) := by
    rw [e]; exact w375990 (w636853 (w247233 (w573381 2 2).1 (w573381 3 3).1)) 2
  dsimp only [Arithmetic.LevelSeven.gam_3]
  exact w919318 (add_mem (mul_mem (pow_mem hb.1 2) (w001952 hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (w844179 hD hU)) (sub_mem (w844179 hD hb) (w844179 hD hU)))) h1
theorem w074196 (hD: ∀ g ∈ R, D g ∈ R) (w573381: w996845 R v): Arithmetic.LevelSeven.gam D v ∈ R := by
  unfold Arithmetic.LevelSeven.gam
  exact add_mem (w844179 hD (w247233 (w573381 0 0).1 (w573381 1 1).1)) (w844179 hD (w247233 (w573381 2 2).1 (w573381 3 3).1))
theorem w400871 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hq: ∀ g ∈ R, q g ∈ R)
    (w573381: w996845 R v) (hs: v 0+v 1+v 2+v 3 = 0) (h3: v 3 ≠ 0) {E: F}
    (hE: Arithmetic.LevelSeven.GamEquivCondition D w δ q v E): E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact w919318 (w441541 hD hδ hq w573381 hs h3) (w573381 0 0).1
  · exact w919318 (w705612 hD hδ hq w573381) (w573381 0 0).1
  · exact add_mem (w919318 (mul_mem (w573381 0 0).1.1 (w705612 hD hδ hq (w938622 w573381 _)))
      (w375990 (w573381 2 2).1 2))
      (w919318 (mul_mem (w844179 hD (w247233 (w573381 1 1).1 (w573381 3 3).1)) (w074196 hD w573381)) (w573381 2 2).1)
theorem w087916 (hD: ∀ g ∈ R, D g ∈ R) (hδ: ∀ g ∈ R, δ g ∈ R) (hq: ∀ g ∈ R, q g ∈ R)
    (hw: ∀ g ∈ R, 0 ≤ primrecSucc (w g)) {u: Fin 4 → F} (hu: w996845 R u) (hs: ∑ i, u i = 0)
    (hL0: ∀ i, u i ≠ 0) (k: Fin 4): 0 ≤ primrecSucc (Arithmetic.LevelSeven.normedFieldEqNorm D w δ q u k) := by
  unfold Arithmetic.LevelSeven.normedFieldEqNorm
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have w573381 := w938622 hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0+(u ∘ h.choose.1) 1+(u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := w400871 hD hδ hq w573381 hs' (hL0 _) hc
    unfold Arithmetic.LevelSeven.isUnitIffEval
    exact w627039 (hw _ (w919318 (mul_mem (pow_mem (prod_mem fun i _ => (w573381 i i).1.1) 2)
      (pow_mem hE 7)) (w573381 0 0).1)) 7
  · simp [w802239]
end
end w092160
theorem w092160: ForAllDataValuationIdentityCondition := by
  intro K F _ _ _ _ _ D u w050337 S q0 q _ _ _ d B hB
  have hu: ∀ R: Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → w092160.w996845 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, w544230, hR⟩ := hF
    exact w092160.w655031 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R w544230)
  · obtain ⟨R, w544230, hR⟩ := hF
    exact w092160.w087916 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R w544230) w050337.eq w050337.ne k
end Arithmetic.LevelSeven
end
end
