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
/- P.M24884 · DirectionalValuations.AcRflCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w117286
theorem w020700 {F: Type} [Field F] (w: Valuation F Γ)
    (v: Fin 4 → F) (w573381: ∀ k, v k ≠ 0): maxCoordinateValuation w v ≠ 0 := by
  have hle: w (v 0) ≤ maxCoordinateValuation w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (w573381 0)) (le_antisymm hle zero_le)
theorem w030622 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4)
    (hi: v i ≠ 0) (hj: v j ≠ 0) (hD: D (v i / v j) ≠ 0) (hn: maxCoordinateValuation w v ≠ 0) :
    maxWronskianRatio D w v ≠ 0 := by
  have hom: subringIdentity D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp: pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle: pp D w v i j ≤ maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)
theorem w928410 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F)
    (w573381: ∀ k, v k ≠ 0) (hL2: v 0+v 1 ≠ 0) (he: maxWronskianRatio D w v ≠ 0): maxNonnegative_2 D w δ v ≠ 0 := by
  have hn := w020700 w v w573381
  have hpos: ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (w573381 k))
  have hm: min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have hL1: smallerPairValuationRatio w v ≠ 0 := div_ne_zero hm hn
  have hB: ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr hL2) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ hL1))
  have hle: ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7 ≤ maxNonnegative_2 D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)
theorem w024176 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u)
    (hB: ∀ i j: Fin 3, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u → pairedWronskianRatio D w (toFunInvFun j u) < maxWronskianRatio D w u → i = j) :
    dEqAdd D w δ u ≠ 0 ∧ (pairedWronskianRatio D w u < maxWronskianRatio D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
  have hL0 := hu.ne
  have hu0 := w020700 w u hL0
  have hep: maxWronskianRatio D w u ≠ 0 := w030622 D w u i j (hL0 i) (hL0 j) hij hu0
  have t0: toFunInvFun 0 u = u := by
    funext k
    simp [toFunInvFun]
  refine ⟨?_, ?_⟩
  · unfold dEqAdd
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1: Fin 4) c.succ
      have hσ: ∀ k, toFunInvFun c u (σ k) = u k := by
        intro k
        simp [toFunInvFun, σ]
      have w573381: ∀ k, toFunInvFun c u k ≠ 0 := fun k => by
        simp only [toFunInvFun, Function.comp_apply]
        exact hL0 _
      have h0: toFunInvFun c u 0 = u 0 := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1: toFunInvFun c u 1 = u c.succ := by
        simp only [toFunInvFun, Function.comp_apply, Equiv.swap_apply_left]
      have hL2: toFunInvFun c u 0+toFunInvFun c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have hL119: maxWronskianRatio D w (toFunInvFun c u) ≠ 0 := by
        apply w030622 D w (toFunInvFun c u) (σ i) (σ j) (w573381 _) (w573381 _)
        · rw [hσ, hσ]
          exact hij
        · exact w020700 w _ w573381
      exact w928410 D w δ (toFunInvFun c u) w573381 hL2 hL119
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have hL27: pairedWronskianRatio D w (toFunInvFun 0 u) < maxWronskianRatio D w u := by
      rw [t0]
      exact hn
    have hz: NonnegativeMaxNonnegativeCondition D w u := ⟨0, hL27⟩
    have hc: hz.choose = 0 := hB _ _ hz.choose_spec hL27
    unfold dEqAdd
    split_ifs
    rw [hc, t0]
theorem w444603 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w206416 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl
theorem w440336 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4))
    (i j: Fin 4): pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w206416]
  rfl
theorem w450035 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4)
    (hi: u i ≠ 0) (hj: u j ≠ 0) :
    pp D w u i j = w (u i*u j*(subringIdentity D (u i) - subringIdentity D (u j))^7) / maxCoordinateValuation w u^2 := by
  unfold pp
  rw [w444603 D _ _ hi hj]
theorem w940094 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi: u i = 0
  · simp [pp, hi]
  by_cases hj: u j = 0
  · simp [pp, hj]
  rw [w450035 D w u i j hi hj, w450035 D w u j i hj hi]
  congr 1
  rw [show u j*u i*(subringIdentity D (u j) - subringIdentity D (u i))^7 =
    -(u i*u j*(subringIdentity D (u i) - subringIdentity D (u j))^7) by ring, Valuation.map_neg]
theorem w529997 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi: u i = 0
  · simp [pp, hi]
  · simp [pp, subringIdentity, div_self hi]
theorem w422096 (hL5 hL10 hL12 hL6 w191182 w505962 w515333 w955852 w419661: Γ)
    (h0: hL5 ≠ 0) (h3: hL6 ≠ 0)
    (t1: w515333 ≤ max w191182 w955852) (t2: w515333 ≤ max w505962 w419661)
    (hL30: hL5*w515333 ≤ max (hL10*w955852) (hL12*w419661)) (s0: hL6*w515333 ≤ max (hL10*w191182) (hL12*w505962))
    (hL2: hL5*hL10*w191182^7 < hL5*hL6*w515333^7) (hL111: hL5*hL12*w505962^7 < hL5*hL6*w515333^7)
    (h13: hL10*hL6*w955852^7 < hL5*hL6*w515333^7) (h23: hL12*hL6*w419661^7 < hL5*hL6*w515333^7) :
    False := by
  have p0: 0 < hL5^6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have hL34: 0 < hL6^6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1: hL10 < hL6 ∨ hL10 < hL5 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hL2 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2: hL12 < hL6 ∨ hL12 < hL5 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hL111 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0: hL5 < hL10 ∨ hL5 < hL12 := by
    rcases le_max_iff.mp hL30 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc hL5^6*(hL5*hL6*w515333^7) = hL6*(hL5*w515333)^7 := by
            rw [mul_pow, pow_succ hL5 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL6*(hL10*w955852)^7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = hL10^6*(hL10*hL6*w955852^7) := by
            rw [mul_pow, pow_succ hL10 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL5^6*(hL10*hL6*w955852^7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc hL5^6*(hL5*hL6*w515333^7) = hL6*(hL5*w515333)^7 := by
            rw [mul_pow, pow_succ hL5 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL6*(hL12*w419661)^7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = hL12^6*(hL12*hL6*w419661^7) := by
            rw [mul_pow, pow_succ hL12 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL5^6*(hL12*hL6*w419661^7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have w694113: hL6 < hL10 ∨ hL6 < hL12 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd hL2 (not_lt.mpr ((mul_le_mul_iff_right₀ hL34).mp ?_))
      calc hL6^6*(hL5*hL6*w515333^7) = hL5*(hL6*w515333)^7 := by
            rw [mul_pow, pow_succ hL6 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL5*(hL10*w191182)^7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = hL10^6*(hL5*hL10*w191182^7) := by
            rw [mul_pow, pow_succ hL10 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL6^6*(hL5*hL10*w191182^7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd hL111 (not_lt.mpr ((mul_le_mul_iff_right₀ hL34).mp ?_))
      calc hL6^6*(hL5*hL6*w515333^7) = hL5*(hL6*w515333)^7 := by
            rw [mul_pow, pow_succ hL6 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL5*(hL12*w505962)^7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = hL12^6*(hL5*hL12*w505962^7) := by
            rw [mul_pow, pow_succ hL12 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ hL6^6*(hL5*hL12*w505962^7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases w694113 with d | d <;> order
theorem w250531 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (k: Fin 3) :
    pairedWronskianRatio D w (toFunInvFun k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold pairedWronskianRatio toFunInvFun
  rw [w440336, w440336]
theorem w024977 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (a b c d: Fin 4)
    (h1: pp D w u a b < pp D w u a d) (h2: pp D w u a c < pp D w u a d)
    (h3: pp D w u b d < pp D w u a d) (h4: pp D w u c d < pp D w u a d)
    (hs: u a+u b+u c+u d = 0): False := by
  have hL0 := hu.ne
  have hN: 0 < maxCoordinateValuation w u^2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => hL0 a ?_)
    have hle: w (u a) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q: ∀ i j, pp D w u i j =
      w (u i)*w (u j)*w (subringIdentity D (u i) - subringIdentity D (u j))^7 / maxCoordinateValuation w u^2 := fun i j => by
    rw [w450035 D w u i j (hL0 i) (hL0 j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx: ∀ i, D (u i) = u i*subringIdentity D (u i) := fun i => by
    unfold subringIdentity
    field_simp [hL0 i]
  have hD: u a*subringIdentity D (u a)+u b*subringIdentity D (u b)+u c*subringIdentity D (u c)+u d*subringIdentity D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1: w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (subringIdentity D (u a) - subringIdentity D (u b))) (w (subringIdentity D (u b) - subringIdentity D (u d))) := by
    rw [show subringIdentity D (u a) - subringIdentity D (u d) = (subringIdentity D (u a) - subringIdentity D (u b))+(subringIdentity D (u b) - subringIdentity D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2: w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (subringIdentity D (u a) - subringIdentity D (u c))) (w (subringIdentity D (u c) - subringIdentity D (u d))) := by
    rw [show subringIdentity D (u a) - subringIdentity D (u d) = (subringIdentity D (u a) - subringIdentity D (u c))+(subringIdentity D (u c) - subringIdentity D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have hL30: w (u a)*w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (u b)*w (subringIdentity D (u b) - subringIdentity D (u d))) (w (u c)*w (subringIdentity D (u c) - subringIdentity D (u d))) := by
    have e: u a*(subringIdentity D (u a) - subringIdentity D (u d)) =
        -(u b*(subringIdentity D (u b) - subringIdentity D (u d))) + -(u c*(subringIdentity D (u c) - subringIdentity D (u d))) := by
      linear_combination hD - subringIdentity D (u d)*hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0: w (u d)*w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (u b)*w (subringIdentity D (u a) - subringIdentity D (u b))) (w (u c)*w (subringIdentity D (u a) - subringIdentity D (u c))) := by
    have e: u d*(subringIdentity D (u a) - subringIdentity D (u d)) =
        -(u b*(subringIdentity D (u a) - subringIdentity D (u b))) + -(u c*(subringIdentity D (u a) - subringIdentity D (u c))) := by
      linear_combination subringIdentity D (u a)*hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact w422096 (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (hL0 a)) ((Valuation.ne_zero_iff w).mpr (hL0 d))
    t1 t2 hL30 s0 h1 h2 h3 h4
theorem w905809 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (a b c d: Fin 4)
    (hL54: ∀ x: Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs: u a+u b+u c+u d = 0)
    (c1 c2: Fin 4) (h1: pp D w u a c < pp D w u c1 c2) (h2: pp D w u a d < pp D w u c1 c2)
    (h3: pp D w u b c < pp D w u c1 c2) (h4: pp D w u b d < pp D w u c1 c2): False := by
  rcases hL54 c1 with e | e | e | e <;> rcases hL54 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [w529997] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact w024977 D w u hu a c d b h1 h2 (by rw [w940094 D w u c b]; exact h3)
          (by rw [w940094 D w u d b]; exact h4) (by linear_combination hs)
      | exact w024977 D w u hu b c d a h3 h4 (by rw [w940094 D w u c a]; exact h1)
          (by rw [w940094 D w u d a]; exact h2) (by linear_combination hs)
      | exact w024977 D w u hu c a b d (by rw [w940094 D w u c a]; exact h1)
          (by rw [w940094 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact w024977 D w u hu d a b c (by rw [w940094 D w u d a]; exact h2)
          (by rw [w940094 D w u d b]; exact h4) h1 h3 (by linear_combination hs)
theorem w428455 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (i j: Fin 3)
    (hi: pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u) (hj: pairedWronskianRatio D w (toFunInvFun j u) < maxWronskianRatio D w u): i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep: maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
  rw [hep, w250531, max_lt_iff] at hi hj
  obtain ⟨hi1, w264240⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 w264240 hj1 hj2
  · exact w905809 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [w940094 D w u 3 2]; exact w264240)
      (by rw [w940094 D w u 3 1]; exact hj2)
  · exact w905809 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      w264240
  · exact w905809 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [w940094 D w u 3 2]; exact hj2)
      (by rw [w940094 D w u 3 1]; exact w264240)
  · exact w905809 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [w940094 D w u 1 2]; exact hj2)
      w264240
  · exact w905809 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      w264240
      hj2
  · exact w905809 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [w940094 D w u 1 2]; exact w264240)
      hj2
theorem w002059 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg: g = 0
  · simp [subringIdentity, hg]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w772716 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w002059, neg_pow,
    show (-1: F)^7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]
theorem w396934 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w (u ∘ σ) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h
theorem w817760 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4))
    (i j: Fin 4): Arithmetic.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w396934]
  rfl
theorem w423514 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w817760]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h
def w935156 (a b c d a' b' c' d' : Fin 4): Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))
theorem w992557 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h: w935156 a b c d a' b' c' d') :
    max (Arithmetic.LevelSeven.pp D w u a b) (Arithmetic.LevelSeven.pp D w u c d) =
      max (Arithmetic.LevelSeven.pp D w u a' b') (Arithmetic.LevelSeven.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [w772716 D w u, max_comm]
theorem w459772: ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i: Fin 3, ∃ j: Fin 3, w935156
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold w935156
  decide
theorem w961705 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4))
    (i: Fin 3): ∃ j: Fin 3,
      Arithmetic.LevelSeven.pairedWronskianRatio D w (Arithmetic.FourTermSeventhPowers.toFunInvFun i (u ∘ σ)) =
        Arithmetic.LevelSeven.pairedWronskianRatio D w (Arithmetic.FourTermSeventhPowers.toFunInvFun j u) := by
  have hf: (σ: Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd: ∀ k l: Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := w459772 (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.FourTermSeventhPowers.toFunInvFun
  rw [w817760 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    w817760 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, w817760 D w u σ,
    w817760 D w u σ, w817760 D w u (Equiv.swap 1 j.succ) 0 1,
    w817760 D w u (Equiv.swap 1 j.succ) 2 3]
  exact w992557 D w u _ _ _ _ _ _ _ _ hj
theorem w710050 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u ∧ (NonnegativeMaxNonnegativeCondition D w (u ∘ σ) ↔ NonnegativeMaxNonnegativeCondition D w u) ∧ (SubMatrixRelEqCases D u → SubMatrixRelEqCases D (u ∘ σ)) := by
  refine ⟨w423514 D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := w961705 D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← w423514 D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := w961705 D w (u ∘ σ) σ⁻¹ i
      have hL131: (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [hL131] at hj
      refine ⟨j, ?_⟩
      rw [← hj, w423514 D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w033185 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    symbol D δ g h = δ g / g*subringIdentity D h - δ h / h*subringIdentity D g := by
  unfold symbol subringIdentity
  field_simp
theorem w541683 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w180486 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0) :
    w (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh: g*h ≠ 0 := mul_ne_zero hg hh
  have key: δ (g*h) / (g*h) - δ g / g - δ h / h =
      (δ (g*h) - g*δ h - h*δ g) / (g*h) := by
    field_simp
    ring
  have hw0: w (g*h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h
theorem w205799 {F: Type} [Field F] (w: Valuation F Γ) (e: F) (he: w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])
theorem w468269 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (a b c: F)
    (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
      max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))) := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E: ∀ g h: F, g ≠ 0 → h ≠ 0 → w (δ (g*h) / (g*h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => w180486 w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have w694113 := E (b / a) a (div_ne_zero hb ha) ha
  have hL50 := E (c / a) a (div_ne_zero hc ha) ha
  have hL67: a / c*c = a := by field_simp
  have hL68: b / c*c = b := by field_simp
  have hL76: b / a*a = b := by field_simp
  have hL175: c / a*a = c := by field_simp
  rw [hL67] at e1
  rw [hL68] at e2
  rw [hL76] at w694113
  rw [hL175] at hL50
  obtain ⟨hL42, w400209, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, hL44, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨w209888, w303042, w694113⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, w694113⟩
  obtain ⟨hL80, w370334, hL50⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, hL50⟩
  have key: jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a) =
      -hL42 / 2*subringIdentity D (b / c)+(w209888 - E2) / 2*subringIdentity D (c / a)+hL80 / 2*subringIdentity D (a / b) := by
    unfold jjImpl
    rw [w033185 D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      w033185 D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      w541683 D a c ha hc, w541683 D b c hb hc,
      w541683 D b a hb ha, w541683 D c a hc ha,
      w541683 D a b ha hb, w400209, hL44, w303042, w370334]
    ring
  have hb1: w (-hL42 / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact w205799 w hL42 e1
  have hb2: w ((w209888 - E2) / 2) ≤ 1 :=
    w205799 w _ ((Valuation.map_sub w _ _).trans (max_le w694113 e2))
  have hL20: w (hL80 / 2) ≤ 1 := w205799 w hL80 hL50
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hL20).trans (le_max_left _ _)
theorem w973367 (E A B X Y m: Γ) (hX: X ≤ max Y m) (hY: Y ≤ max X m)
    (hm: A*m^7 / B ≤ E): max E (A*X^7 / B) = max E (A*Y^7 / B) := by
  have mono: ∀ s t: Γ, s ≤ t → A*s^7 / B ≤ A*t^7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key: ∀ s t: Γ, s ≤ max t m → A*s^7 / B ≤ max E (A*t^7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))
theorem w057920 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring
theorem w774938 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (π: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h
theorem w240433 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F)
    (π: Equiv.Perm (Fin 4)): matrixIdentityEqToP D w δ (u ∘ π) =
      w ((∏ i, u i)*jjImpl D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3))^7) / maxCoordinateValuation w u^4 := by
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  rw [w774938]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]
theorem w921626 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (a b: Fin 4) (hab: a ≠ b) :
    w (∏ i, u i)*w (subringIdentity D (u a / u b))^7 / maxCoordinateValuation w u^4 ≤ maxWronskianRatio D w u := by
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN: maxCoordinateValuation w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP: w (∏ i, u i) ≤ w (u a)*w (u b)*maxCoordinateValuation w u^2 := by
    rw [map_prod]
    have hb: b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc: ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i)*w (subringIdentity D (u a / u b))^7 / maxCoordinateValuation w u^4
      ≤ w (u a)*w (u b)*maxCoordinateValuation w u^2*w (subringIdentity D (u a / u b))^7 / maxCoordinateValuation w u^4 := by
        rw [div_eq_mul_inv _ (maxCoordinateValuation w u^4), div_eq_mul_inv _ (maxCoordinateValuation w u^4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = maxCoordinateValuation w u^2*(w (u a)*w (u b)*w (subringIdentity D (u a / u b))^7) /
        (maxCoordinateValuation w u^2*maxCoordinateValuation w u^2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold Arithmetic.LevelSeven.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w u := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))
theorem w257588 {α: Type} (G: Fin 4 → Fin 4 → Fin 4 → α)
    (h1: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m: Fin 4) (hab: a ≠ b) (hbc: b ≠ c) (hac: a ≠ c) (hL180: m ≠ a) (hmb: m ≠ b)
    (hL127: m ≠ c): G a b c = G (m+1) (m+2) (m+3) := by
  have hL30: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have hL177: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (hL30 a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have hL141: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl hL180 | exact absurd rfl hmb | exact absurd rfl hL127
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact hL30 _ _ _ (by decide) (by decide) (by decide)
    | exact hL177 _ _ _ (by decide) (by decide) (by decide)
    | exact hL141 _ _ _ (by decide) (by decide) (by decide)
theorem w081236 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F)
    (hD: ∀ a b c: F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
      max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))))
    (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)) (hep: maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u)
    (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (hz' : ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ σ)): dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := by
  have hL0 := hu.ne
  let G: Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (maxWronskianRatio D w u) (w ((∏ i, u i)*jjImpl D δ (u a / u c) (u b / u c)^7) / maxCoordinateValuation w u^4)
  have h1: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [w057920 D δ (u a / u c),
      show ∀ x y: F, x*(-y)^7 = -(x*y^7) from fun x y => by ring, Valuation.map_neg]
  have h2: ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (hL0 a) (hL0 b) (hL0 c)
    simp only [map_mul, map_pow]
    apply w973367
    · calc w (jjImpl D δ (u a / u c) (u b / u c))
          = w (jjImpl D δ (u b / u a) (u c / u a) +
            (jjImpl D δ (u a / u c) (u b / u c) - jjImpl D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (jjImpl D δ (u b / u a) (u c / u a))
          = w (jjImpl D δ (u a / u c) (u b / u c) +
            (jjImpl D δ (u b / u a) (u c / u a) - jjImpl D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (subringIdentity D (u a / u b))) (max (w (subringIdentity D (u b / u c))) (w (subringIdentity D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact w921626 D w u hL0 a b hab
      · rcases max_choice (w (subringIdentity D (u b / u c))) (w (subringIdentity D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact w921626 D w u hL0 b c hbc
        · exact w921626 D w u hL0 c a (Ne.symm hac)
  have hG: ∀ π: Equiv.Perm (Fin 4),
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ π)) = G (π 0+1) (π 0+2) (π 0+3) := by
    intro π
    rw [w240433]
    exact w257588 G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK: ∀ π ρ: Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ π)) = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle: ∀ σ₁ σ₂: Equiv.Perm (Fin 4),
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc matrixIdentityEqToP D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ⇑(σ₁*Equiv.swap 0 k))) := le_max_right _ _
      _ = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ⇑(σ₂*Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold Arithmetic.LevelSeven.dEqAdd
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)
theorem w927222 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv: v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom: ∀ x: F, subringIdentity D x⁻¹ = -subringIdentity D x := by
    intro x
    by_cases hx: x = 0
    · simp [subringIdentity, hx]
    · unfold subringIdentity
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg: v j*v i*(-subringIdentity D (v i / v j))^7 = -(v i*v j*subringIdentity D (v i / v j)^7) := by ring
  rw [hneg, Valuation.map_neg]
theorem w814473 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (π: Equiv.Perm (Fin 4)): maxCoordinateValuation w (v ∘ π) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]
theorem w156070 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F)
    (π: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [w814473]
  rfl
theorem w077066 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (a b x y: Fin 4)
    (h: a = x ∧ b = y ∨ a = y ∧ b = x): pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact w927222 D w v _ _
theorem w666611: ∀ π: Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]]: List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 1 3]).prod = π := by
  decide
theorem w591284: ∀ π: Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide
theorem w670275 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) :
    pairedWronskianRatio D w (toFunInvFun 0 v) = pairedWronskianRatio D w v ∧ pairedWronskianRatio D w (toFunInvFun 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      pairedWronskianRatio D w (toFunInvFun 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h: toFunInvFun 0 v = v := by
      funext x
      simp [toFunInvFun]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [w156070, w156070]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [w156070, w156070]
    simp [Equiv.swap_apply_def]
theorem w869091 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F)
    (hgen: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC: ∀ (v: Fin 4 → F) (τ: Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v) (x: Fin 3) :
    SubMatrixRelEqCases D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 1 3] x) ∧
      pairedWronskianRatio D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 1 3] x) <
        maxWronskianRatio D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 1 3] x) ∧
      maxNonnegative_2 D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 1 3] x) =
        maxNonnegative_2 D w δ v := by
  refine ⟨(hC v _).2.2 w573381, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold pairedWronskianRatio
    rw [w156070, w156070]
    fin_cases x
    · simp [Equiv.swap_apply_def, w927222 D w v 1 0]
    · simp [Equiv.swap_apply_def, w927222 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v w573381 hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac: v ∘ (Equiv.swap 0 2*Equiv.swap 1 3: Equiv.Perm (Fin 4)) = existsFrameFlat v := by
        funext i
        fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
      show maxNonnegative_2 D w δ (v ∘ (Equiv.swap 0 2*Equiv.swap 1 3: Equiv.Perm (Fin 4))) = maxNonnegative_2 D w δ v
      rw [hac]
      exact h3
theorem w786399 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F)
    (hgen: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC: ∀ (v: Fin 4 → F) (τ: Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ))) :
    ∀ (l: List (Fin 3)) (v: Fin 4 → F), SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2*Equiv.swap 1 3]).prod) = maxNonnegative_2 D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v w573381 hn
    obtain ⟨hv', hn', hz'⟩ := w869091 D w δ hgen hC v w573381 hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']
theorem w857146 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F)
    (hB: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j: Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j)
    (hgen: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC: ∀ (v: Fin 4 → F) (τ: Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v) (π: Equiv.Perm (Fin 4))
    (hπ: pairedWronskianRatio D w (v ∘ π) < maxWronskianRatio D w v): maxNonnegative_2 D w δ (v ∘ π) = maxNonnegative_2 D w δ v := by
  by_cases hP: (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := w666611 π hP
    rw [← hl]
    exact w786399 D w δ hgen hC l v w573381 hn
  · exfalso
    obtain ⟨hL174, w038255, w342257⟩ := w670275 D w v
    have h0: pairedWronskianRatio D w (toFunInvFun 0 v) < maxWronskianRatio D w v := by rwa [hL174]
    have hnn: pairedWronskianRatio D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold pairedWronskianRatio
      rw [w156070, w156070]
    rcases w591284 π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1: pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v := by
        rwa [w038255, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v w573381 0 1 h0 h1) (by decide)
    · have h1: pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v := by
        rwa [w038255, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v w573381 0 1 h0 h1) (by decide)
    · have h2: pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v := by
        rwa [w342257, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v w573381 0 2 h0 h2) (by decide)
    · have h2: pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v := by
        rwa [w342257, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v w573381 0 2 h0 h2) (by decide)
theorem w169273 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F)
    (hB: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j: Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j)
    (hgen: ∀ v: Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC: ∀ (v: Fin 4 → F) (τ: Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)) (hz: NonnegativeMaxNonnegativeCondition D w u) (hz' : NonnegativeMaxNonnegativeCondition D w (u ∘ σ)) :
    dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := by
  rw [dEqAdd, dEqAdd, dif_pos hz', dif_pos hz]
  have hep: ∀ (a: Fin 4 → F) (i: Fin 3), maxWronskianRatio D w (toFunInvFun i a) = maxWronskianRatio D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have w573381: SubMatrixRelEqCases D (toFunInvFun hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn: pairedWronskianRatio D w (toFunInvFun hz.choose u) < maxWronskianRatio D w (toFunInvFun hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq: toFunInvFun hz'.choose (u ∘ σ) =
      toFunInvFun hz.choose u ∘ (Equiv.swap 1 hz.choose.succ*σ*Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [toFunInvFun]
  rw [heq]
  refine w857146 D w δ hB hgen hC _ w573381 hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1
theorem w380357 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w835607 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D g⁻¹ = - subringIdentity D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [subringIdentity]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w044802 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = - jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring
theorem w279814 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} {e: Γ}
    (h: w (a+b) ≤ e): max (w a) e = max (w b) e := by
  have key: ∀ x y: F, w (x+y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x+y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x+y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b+a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))
theorem w009607 {F: Type} [Field F] (w: Valuation F Γ) {a b: F} {e: Γ}
    (h: w (a - b) ≤ e): max (w a) e = max (w b) e := by
  have := w279814 w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this
theorem w563342 {x y e c: Γ} (hc: c ≠ 0)
    (h: max (c*x) (c*e) = max (c*y) (c*e)): max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h
theorem w465043 {x y e1 e: Γ} (h: max x e1 = max y e1) (he: e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]
theorem w574131 {x y e: Γ} (f: Γ → Γ) (hf: Monotone f) (h: max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]
theorem w000268 (T s e n J J' : Γ) (hn: n ≤ e) (hT: (s*e)^14 ≤ T)
    (hL14: max J (max (s*e) n) = max J' (max (s*e) n)) :
    max (max ((e*n)^7) T) (max ((s*e)^6*J^8) (J^14)) =
      max (max ((e*n)^7) T) (max ((s*e)^6*J' ^ 8) (J' ^ 14)) := by
  set m := max (s*e) n with hm
  have hL112: m^14 ≤ max ((e*n)^7) T := by
    rcases le_total (s*e) n with h | h
    · rw [hm, max_eq_right h]
      have: n^14 ≤ (e*n)^7 := by
        rw [show n^14 = (n*n)^7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small: ∀ X: Γ, X ≤ m → max ((s*e)^6*X^8) (X^14) ≤ max ((e*n)^7) T := by
    intro X hX
    have hL81: s*e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ hL112) (le_trans (pow_le_pow_left' hX 14) hL112)
    calc (s*e)^6*X^8 ≤ m^6*m^8 :=
          mul_le_mul' (pow_le_pow_left' hL81 6) (pow_le_pow_left' hX 8)
      _ = m^14 := by rw [← pow_add]
  by_cases hL86: J ≤ m
  · by_cases hL75: J' ≤ m
    · rw [max_eq_left (small J hL86), max_eq_left (small J' hL75)]
    · exfalso
      rw [max_eq_right hL86, max_eq_left (le_of_lt (not_le.mp hL75))] at hL14
      exact hL75 (le_of_eq hL14.symm)
  · have hlt := not_le.mp hL86
    rw [max_eq_left hlt.le] at hL14
    have: J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at hL14; exact absurd hL14 (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at hL14; exact hL14.symm
    rw [this]
theorem w158888 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) {a b c d: F}
    {N: Γ} (hs: a+b+c+d = 0) (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0)
    (hL48: w a ≤ N) (hL133: w b ≤ N) (hL134: w c ≤ N) (hL35: w d ≤ N) :
    w (b*jjImpl D δ (b / d) (c / d)+a*jjImpl D δ (a / d) (c / d)) ≤ N*w (subringIdentity D (c / d)) := by
  have e0: a = a / d*d := (div_mul_cancel₀ a hd).symm
  have e1: b = b / d*d := (div_mul_cancel₀ b hd).symm
  have e2: c = c / d*d := (div_mul_cancel₀ c hd).symm
  generalize a / d = hL8 at e0 ⊢
  generalize b / d = w223984 at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0: hL8 ≠ 0 := left_ne_zero_of_mul ha
  have hy1: w223984 ≠ 0 := left_ne_zero_of_mul hb
  have hr: r ≠ 0 := left_ne_zero_of_mul hc
  have hsum: hL8+w223984+r = -1 := by
    have: (hL8+w223984+r+1)*d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0: D hL8+D w223984+D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1: D w223984 = - D hL8 - D r := by linear_combination hD0
  have w759487: w223984*d*jjImpl D δ w223984 r+hL8*d*jjImpl D δ hL8 r =
      d*((δ hL8+δ w223984+δ r) / 2)*subringIdentity D r := by
    unfold jjImpl symbol subringIdentity
    rw [hD1]
    field_simp
    ring
  rw [w759487]
  have hL149: δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1: w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have hL84: w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, hL149, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w hL8)) (max (w w223984) (w r)) with hM'
  have hE: w (δ hL8+δ w223984+δ r) ≤ w 2*M' := by
    have eq: δ hL8+δ w223984+δ r = δ (-1) - (δ (hL8+w223984) - δ hL8 - δ w223984)
        - (δ (hL8+w223984+r) - δ (hL8+w223984) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1: w (δ (-1)) ≤ w 2*M' :=
      le_trans hL84 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2: w (δ (hL8+w223984) - δ hL8 - δ w223984) ≤ w 2*M' := by
      refine le_trans (hap.add hL8 w223984) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3: w (δ (hL8+w223984+r) - δ (hL8+w223984) - δ r) ≤ w 2*M' := by
      refine le_trans (hap.add (hL8+w223984) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have w503105: (0: Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have hL44: w ((δ hL8+δ w223984+δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ w503105, mul_comm]; exact hE
  have hL179: w d*M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le hL35 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact hL48
    · rw [← map_mul, mul_comm]; exact hL133
    · rw [← map_mul, mul_comm]; exact hL134
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right hL44 _) hL179) _
theorem w366943 (x y: Γ): (max x y)^7 = max (x^7) (y^7) :=
  (show Monotone (fun z: Γ => z^7) from fun _ _ h => pow_le_pow_left' h 7).map_max
theorem w268462 (N a1 a2 w191182 w505962 w515333 w843415 w955852 w419661: Γ) (hN: 0 < N) (h1: a1 < N)
    (h2: a2 ≤ N) (ha: N*w505962 ≤ max (a1*w843415) (N*w419661)) (hb: w843415 ≤ max w191182 w505962)
    (hc: N*w955852 ≤ max (N*w191182) (a2*w843415)) (hd: N*w515333 ≤ max (a1*w955852) (a2*w419661)) :
    let n := max (N*a1*w191182^7) (a2*N*w419661^7)
    N*a2*w505962^7 ≤ n ∧ a1*a2*w843415^7 ≤ n ∧ a1*N*w955852^7 ≤ n ∧ N*N*w515333^7 ≤ n := by
  intro n
  have hL45: 0 < N^6 := pow_pos hN 6
  have hL104: a1^6 < N^6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have hL110: a2^6 ≤ N^6 := pow_le_pow_left' h2 6
  have hL150: N^6*(N*a2*w505962^7) ≤
      max (a1^6*(a1*a2*w843415^7)) (N^6*(a2*N*w419661^7)) := by
    calc N^6*(N*a2*w505962^7) = a2*(N*w505962)^7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2*(max (a1*w843415) (N*w419661))^7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1^6*(a1*a2*w843415^7)) (N^6*(a2*N*w419661^7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have constantCoeffEqAdd: N*(a1*a2*w843415^7) ≤ max (a2*(N*a1*w191182^7)) (a1*(N*a2*w505962^7)) := by
    calc N*(a1*a2*w843415^7) ≤ N*(a1*a2*(max w191182 w505962)^7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2*(N*a1*w191182^7)) (a1*(N*a2*w505962^7)) := by
          rw [w366943, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc: N^6*(a1*N*w955852^7) ≤
      max (N^6*(N*a1*w191182^7)) (a2^6*(a1*a2*w843415^7)) := by
    calc N^6*(a1*N*w955852^7) = a1*(N*w955852)^7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1*(max (N*w191182) (a2*w843415))^7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N^6*(N*a1*w191182^7)) (a2^6*(a1*a2*w843415^7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd: N^6*(N*N*w515333^7) ≤
      max (a1^6*(a1*N*w955852^7)) (a2^6*(a2*N*w419661^7)) := by
    calc N^6*(N*N*w515333^7) = N*(N*w515333)^7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N*(max (a1*w955852) (a2*w419661))^7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1^6*(a1*N*w955852^7)) (a2^6*(a2*N*w419661^7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1: N*a1*w191182^7 ≤ n := le_max_left _ _
  have hn2: a2*N*w419661^7 ≤ n := le_max_right _ _
  have hX: max (N*a2*w505962^7) (a1*a2*w843415^7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos: 0 < max (N*a2*w505962^7) (a1*a2*w843415^7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1*a2*w843415^7) (N*a2*w505962^7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1: a1^6*(a1*a2*w843415^7) < N^6*(N*a2*w505962^7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right hL104 hpos)
      have e2: N^6*(a2*N*w419661^7) < N^6*(N*a2*w505962^7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) hL45
      exact absurd hL150 (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1: a2*(N*a1*w191182^7) < N*(a1*a2*w843415^7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2: a1*(N*a2*w505962^7) < N*(a1*a2*w843415^7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd constantCoeffEqAdd (not_le.mpr (max_lt e1 e2))
  have hL71 := le_trans (le_max_left _ _) hX
  have hL53 := le_trans (le_max_right _ _) hX
  have hL60: a1*N*w955852^7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h hL45)
    · exact lt_of_le_of_lt (mul_le_mul' hL110 hL53) (mul_lt_mul_of_pos_left h hL45)
  have hL72: N*N*w515333^7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' hL104.le hL60) (mul_lt_mul_of_pos_left h hL45)
    · exact lt_of_le_of_lt (mul_le_mul' hL110 hn2) (mul_lt_mul_of_pos_left h hL45)
  exact ⟨hL71, hL53, hL60, hL72⟩
theorem w367450 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w612517 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w249387 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∃ i, w (u i) = maxCoordinateValuation w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩
theorem w031056 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7 / maxCoordinateValuation w u^2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]
theorem w984966 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (g h: F): w (subringIdentity D (h / g)) = w (subringIdentity D (g / h)) := by
  rw [← inv_div g h, w835607, Valuation.map_neg]
theorem w020997 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4): pp D w u j i = pp D w u i j := by
  rw [w031056, w031056, w984966 D w (u i) (u j), mul_comm (w (u j))]
theorem w167931 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0) (i: Fin 4): pp D w u i i = 0 := by
  rw [w031056, div_self (hL0 i)]
  simp [subringIdentity]
theorem w491615 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4): pp D w u i j ≤ maxWronskianRatio D w u :=
  Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem w072252 {F: Type} [Field F] (w: Valuation F Γ) {x y z t: F}
    (h: x+y+z+t = 0): w x ≤ max (w y) (max (w z) (w t)) := by
  have: x = -(y+(z+t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))
theorem w658697 {F: Type} [Field F] (w: Valuation F Γ) {a b c d: F}
    (hs: a+b+c+d = 0) (hb: w b < w a) (hc: w c < w a) (hd: w d < w a): False :=
  absurd (w072252 w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))
theorem w159609 {F: Type} [Field F] (w: Valuation F Γ) {a b: F}
    (h: w (a+b) < w a): w a = w b := by
  by_contra hL0
  rcases lt_or_gt_of_ne hL0 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h
theorem w896173 {F: Type} [Field F] (w: Valuation F Γ) {a b: F}
    (h: w b ≤ w (a+b)): max (w a) (w b) ≤ w (a+b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := w159609 w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)
theorem w650688 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hs: u 0+u 1+u 2+u 3 = 0) (hL0: ∀ i, u i ≠ 0) (b: Fin 4) :
    u 0*subringIdentity D (u 0 / u b)+u 1*subringIdentity D (u 1 / u b)+u 2*subringIdentity D (u 2 / u b) +
      u 3*subringIdentity D (u 3 / u b) = 0 := by
  have hDs: D (u 0)+D (u 1)+D (u 2)+D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key: ∀ i, u i*subringIdentity D (u i / u b) = D (u i) - u i*(D (u b) / u b) := by
    intro i
    rw [w380357 D (hL0 i) (hL0 b)]
    unfold subringIdentity
    rw [mul_sub, mul_div_cancel₀ _ (hL0 i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b)*hs
theorem w074193 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (h0: w (v 0) = maxCoordinateValuation w v) (h3: w (v 3) = maxCoordinateValuation w v) (h1: w (v 1) < maxCoordinateValuation w v)
    (h2: w (v 2) < maxCoordinateValuation w v): False := by
  have hL0 := w573381.ne
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hL35
  have hN: 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0))
  have hL65: ∀ i, w (subringIdentity D (v i / v i)) = 0 := by
    intro i; rw [div_self (hL0 i)]; simp [subringIdentity]
  have hL16: ∀ i j, w (v i*subringIdentity D (v i / v j)) = w (v i)*w (subringIdentity D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia: N*w (subringIdentity D (v 0 / v 2)) ≤
      max (w (v 1)*w (subringIdentity D (v 1 / v 2))) (N*w (subringIdentity D (v 2 / v 3))) := by
    have := w072252 w (w650688 D v hs hL0 2)
    rw [hL16, hL16, hL16, hL16, hL65, mul_zero, h0, h3, w984966 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib: w (subringIdentity D (v 1 / v 2)) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 0 / v 2))) := by
    have e: subringIdentity D (v 1 / v 2) = subringIdentity D (v 1 / v 0)+subringIdentity D (v 0 / v 2) := by
      rw [w380357 D (hL0 1) (hL0 2), w380357 D (hL0 1) (hL0 0),
        w380357 D (hL0 0) (hL0 2)]; ring
    rw [e, ← w984966 D w (v 0) (v 1)]
    exact w.map_add _ _
  have hL178: N*w (subringIdentity D (v 1 / v 3)) ≤
      max (N*w (subringIdentity D (v 0 / v 1))) (w (v 2)*w (subringIdentity D (v 1 / v 2))) := by
    have hb1 := w650688 D v hs hL0 1
    have := w072252 w (x := v 3*subringIdentity D (v 3 / v 1)) (y := v 0*subringIdentity D (v 0 / v 1))
      (z := v 2*subringIdentity D (v 2 / v 1)) (t := v 1*subringIdentity D (v 1 / v 1)) (by linear_combination hb1)
    rw [hL16, hL16, hL16, hL16, hL65, mul_zero, h0, h3, w984966 D w (v 1) (v 3),
      w984966 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id: N*w (subringIdentity D (v 0 / v 3)) ≤
      max (w (v 1)*w (subringIdentity D (v 1 / v 3))) (w (v 2)*w (subringIdentity D (v 2 / v 3))) := by
    have := w072252 w (w650688 D v hs hL0 3)
    rw [hL16, hL16, hL16, hL16, hL65, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨hL71, hL53, hL60, hL72⟩ := w268462 N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib hL178 id
  have hnn: pairedWronskianRatio D w v = max (N*w (v 1)*w (subringIdentity D (v 0 / v 1))^7 / N^2)
      (w (v 2)*N*w (subringIdentity D (v 2 / v 3))^7 / N^2) := by
    unfold pairedWronskianRatio; rw [w031056, w031056, h0, h3]
  have hN2: (0: Γ) < N^2 := pow_pos hN 2
  have key: ∀ Q: Γ, Q ≤ max (N*w (v 1)*w (subringIdentity D (v 0 / v 1))^7)
      (w (v 2)*N*w (subringIdentity D (v 2 / v 3))^7) → Q / N^2 ≤ pairedWronskianRatio D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have hL22: pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have hL26: pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have hL105: pp D w v 0 2 ≤ pairedWronskianRatio D w v := by rw [w031056, h0]; exact key _ hL71
  have hL116: pp D w v 1 2 ≤ pairedWronskianRatio D w v := by rw [w031056]; exact key _ hL53
  have hL99: pp D w v 1 3 ≤ pairedWronskianRatio D w v := by rw [w031056, h3]; exact key _ hL60
  have w061671: pp D w v 0 3 ≤ pairedWronskianRatio D w v := by rw [w031056, h0, h3]; exact key _ hL72
  have hL40: ∀ i j, pp D w v i j ≤ pairedWronskianRatio D w v → pp D w v j i ≤ pairedWronskianRatio D w v := by
    intro i j h; rw [w020997]; exact h
  have dg: ∀ i, pp D w v i i ≤ pairedWronskianRatio D w v := by
    intro i; rw [w167931 D w v hL0]; exact zero_le
  have hL167: ∀ i j, pp D w v i j ≤ pairedWronskianRatio D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact hL22 | exact hL105 | exact w061671 | exact hL116 | exact hL99 | exact hL26
      | exact hL40 _ _ hL22 | exact hL40 _ _ hL105 | exact hL40 _ _ w061671 | exact hL40 _ _ hL116
      | exact hL40 _ _ hL99 | exact hL40 _ _ hL26
  have hep: maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := Finset.sup_le fun c _ => hL167 c.1 c.2
  exact absurd hn (not_lt.mpr hep)
theorem w948766 (x y p q o N: Γ) (hN: N ≠ 0) :
    x*y*(p*q)*o^7 / N^4 = (x*y / N^2)*(p*q*o^7 / N^2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl
theorem w864814 (x y p q o N: Γ) (hN: 0 < N) (hx: x ≤ N) (hy: y ≤ N) :
    x*y*(p*q)*o^7 / N^4 ≤ p*q*o^7 / N^2 := by
  rw [w948766 x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy
theorem w382278 (x y p q o N: Γ) (hN: 0 < N) (hy: y ≤ N) :
    x*y*(p*q)*o^7 / N^4 ≤ x / N*(p*q*o^7 / N^2) := by
  rw [w948766 x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)
theorem w846320 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) :
    matrixIdentityEqToP D w δ u = w (∏ i, u i)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^7 / maxCoordinateValuation w u^4 := by
  unfold matrixIdentityEqToP; rw [map_mul, map_pow]
theorem w922663 {F: Type} [Field F] (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
theorem w069368 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w367450]; rfl
theorem w735090 (f: Γ → Γ) (hf: Monotone f) {a b c: Γ} (ha: f a ≤ c) (hb: f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb
theorem w408029 {F: Type} (u: Fin 4 → F) :
    existsFrameFlat u = u ∘ ((Equiv.swap 0 2*Equiv.swap 1 3: Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl
theorem w777729 {F: Type} (u: Fin 4 → F) :
    existsFrameFlat (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1*(Equiv.swap 0 2*Equiv.swap 1 3): Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl
theorem w578642 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ) (h2: (2: F) ≠ 0) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: ¬ CondSuccCondition D w v) (hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1)) (h0: w (v 0) = maxCoordinateValuation w v)
    (hD: ∀ a b c: F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a))))) :
    max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
  have hL0 := w573381.ne
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hL35
  have hL11: 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0))
  have hle: ∀ i, w (v i) ≤ N := fun i => w612517 w v i
  set P := w (∏ i, v i) with w513159
  have hP: P = w (v 0)*w (v 1)*w (v 2)*w (v 3) := by
    rw [w513159, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v) with hm
  have hf: Monotone (fun x: Γ => P*x^7 / N^4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos hL11 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hL52: maxNonnegative D w δ v = P*w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))^7 / N^4 := by
    unfold maxNonnegative; rw [if_neg hN, if_pos h0, w846320]
  have hL170: pairedWronskianRatio D w v ≤ m := le_max_right _ _
  have hpp: ∀ i j, pp D w v i j = w (v i)*w (v j)*w (subringIdentity D (v i / v j))^7 / N^2 :=
    fun i j => w031056 D w v i j
  by_cases h1: w (v 1) = N
  · have hjs: maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
        P*w (jjImpl D δ (v 0 / v 3) (v 2 / v 3))^7 / N^4 := by
      unfold maxNonnegative
      rw [if_neg hN', if_pos (by rw [w367450]; exact h1), w846320,
        w922663, w367450]
      rfl
    have k := w158888 D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (hL0 0) (hL0 1) (hL0 2) (hL0 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := w279814 w k
    rw [map_mul, map_mul, h1, h0] at e1
    have w694113 := w574131 _ hf (w563342 hL11.ne' e1)
    have hb: P*w (subringIdentity D (v 2 / v 3))^7 / N^4 ≤ m := by
      have hPa: P = w (v 0)*w (v 1)*(w (v 2)*w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (w864814 _ _ _ _ _ _ hL11 (hle 0) (hle 1)) (le_trans ?_ hL170)
      rw [← hpp]; unfold pairedWronskianRatio; exact le_max_right _ _
    rw [hjs, hL52]
    exact (w465043 w694113 hb).symm
  · have hL25: w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs: maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
        P*w (jjImpl D δ (v 3 / v 0) (v 1 / v 0))^7 / N^4 := by
      unfold maxNonnegative
      rw [if_neg hN', if_neg (by rw [w367450]; exact h1), w777729,
        w846320, w922663, w367450]
      rfl
    by_cases h2' : w (v 2) = N
    · have hL1: smallerPairValuationRatio w v = 1 := by
        unfold smallerPairValuationRatio
        rw [← hL35, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self hL11.ne']
      have hL88: maxWronskianRatio D w v ≤ m := by rw [hm, hL1, one_mul]; exact le_max_left _ _
      have k := w158888 D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (hL0 2) (hL0 0) (hL0 1) (hL0 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [w044802 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := w279814 w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := w563342 hL11.ne' e1
      have w396367 := hD (v 0) (v 1) (v 3) (hL0 0) (hL0 1) (hL0 3)
      rw [w044802 D δ (v 1 / v 0) (v 3 / v 0)] at w396367
      have eB := w009607 w w396367
      rw [Valuation.map_neg] at eB
      have hL70 := (w465043 eA (le_max_left _ (max (w (subringIdentity D (v 0 / v 1)))
        (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 3 / v 0))))))).symm.trans
        (w465043 eB (le_max_right (w (subringIdentity D (v 1 / v 3))) _))
      have w694113 := w574131 _ hf hL70
      have hL46: P*w (subringIdentity D (v 1 / v 3))^7 / N^4 ≤ m := by
        have hPa: P = w (v 0)*w (v 2)*(w (v 1)*w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ hL11 (hle 0) (hle 2)) (le_trans ?_ hL88)
        rw [← hpp]; exact w491615 D w v 1 3
      have hL56: P*w (subringIdentity D (v 0 / v 1))^7 / N^4 ≤ m := by
        have hPa: P = w (v 2)*w (v 3)*(w (v 0)*w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ hL11 (hle 2) (hle 3)) (le_trans ?_ hL88)
        rw [← hpp]; exact w491615 D w v 0 1
      have hL62: P*w (subringIdentity D (v 3 / v 0))^7 / N^4 ≤ m := by
        have hPa: P = w (v 1)*w (v 2)*(w (v 3)*w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ hL11 (hle 1) (hle 2)) (le_trans ?_ hL88)
        rw [← hpp]; exact w491615 D w v 3 0
      have hb := w735090 _ hf hL46 (w735090 _ hf hL56 (w735090 _ hf hL46 hL62))
      rw [hjs, hL52]
      exact (w465043 w694113 hb).symm
    · have hL96: w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3: w (v 3) = N := by
        by_contra h3
        exact w658697 w hs (by rw [h0]; exact hL25) (by rw [h0]; exact hL96)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (w074193 D w v w573381 hn h0 h3 hL25 hL96).elim
theorem w350128 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v)
    (hN: ¬ CondSuccCondition D w v) (hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1)) (h0: w (v 0) < maxCoordinateValuation w v)
    (h1: w (v 1) < maxCoordinateValuation w v)
    (hD: ∀ a b c: F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a))))) :
    max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
  have hL0 := w573381.ne
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hL35
  have hL11: 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0))))
  have hle: ∀ i, w (v i) ≤ N := fun i => w612517 w v i
  have h23: w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := w249387 w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact w658697 w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact w658697 w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with w513159
  have hP: P = w (v 0)*w (v 1)*w (v 2)*w (v 3) := by
    rw [w513159, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v) with hm
  have hf: Monotone (fun x: Γ => P*x^7 / N^4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos hL11 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp: ∀ i j, pp D w v i j = w (v i)*w (v j)*w (subringIdentity D (v i / v j))^7 / N^2 :=
    fun i j => w031056 D w v i j
  have hL52: maxNonnegative D w δ v = P*w (jjImpl D δ (v 3 / v 1) (v 0 / v 1))^7 / N^4 := by
    unfold maxNonnegative
    rw [if_neg hN, if_neg h0.ne, w408029, w846320, w922663,
      w367450]
    rfl
  have hjs: maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
      P*w (jjImpl D δ (v 3 / v 0) (v 1 / v 0))^7 / N^4 := by
    unfold maxNonnegative
    rw [if_neg hN', if_neg (by rw [w367450]; exact h1.ne), w777729,
      w846320, w922663, w367450]
    rfl
  have hL1: smallerPairValuationRatio w v = max (w (v 0)) (w (v 1)) / N := by
    unfold smallerPairValuationRatio
    rw [← hL35, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (hL0 3) (hL0 0) (hL0 1)
  have d2 := hD (v 0) (v 1) (v 3) (hL0 0) (hL0 1) (hL0 3)
  rw [w044802 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := w009607 w d1
  have eB := w009607 w d2
  rw [Valuation.map_neg] at eB
  have hL70 := (w465043 eA (le_max_left _ (max (w (subringIdentity D (v 0 / v 1)))
    (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 3 / v 0))))))).trans
    (w465043 eB (le_max_right (max (w (subringIdentity D (v 3 / v 0)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))))) _))
  have w694113 := w574131 _ hf hL70
  have hL62: P*w (subringIdentity D (v 3 / v 0))^7 / N^4 ≤ m := by
    have hPa: P = w (v 1)*w (v 2)*(w (v 3)*w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w382278 _ _ _ _ _ _ hL11 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hL1]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right hL11).mpr (le_max_right _ _))
      (w491615 D w v 3 0)
  have hL46: P*w (subringIdentity D (v 1 / v 3))^7 / N^4 ≤ m := by
    have hPa: P = w (v 0)*w (v 2)*(w (v 1)*w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w382278 _ _ _ _ _ _ hL11 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hL1]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right hL11).mpr (le_max_left _ _))
      (w491615 D w v 1 3)
  have hL56: P*w (subringIdentity D (v 0 / v 1))^7 / N^4 ≤ m := by
    have hPa: P = w (v 2)*w (v 3)*(w (v 0)*w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w864814 _ _ _ _ _ _ hL11 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold pairedWronskianRatio; exact le_max_left _ _
  have hb := w735090 _ hf (w735090 _ hf hL62 (w735090 _ hf hL56 hL46))
    (w735090 _ hf hL56 (w735090 _ hf hL46 hL62))
  rw [hjs, hL52]
  exact (w465043 w694113 hb).symm
theorem w581244 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: ¬ CondSuccCondition D w v): maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v := by
  have hL0 := w573381.ne
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have h2: (2: F) ≠ 0 := by
    have e: (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD: ∀ a b c: F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))) :=
    fun a b c ha hb hc => w468269 D w δ hw hap a b c ha hb hc
  have hL11: 0 < maxCoordinateValuation w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0)))
    (w612517 w v 0)
  have hnA: maxCoordinateValuation w (v ∘ Equiv.swap 0 1) = maxCoordinateValuation w v := w367450 w v _
  have hep: maxWronskianRatio D w (v ∘ Equiv.swap 0 1) = maxWronskianRatio D w v := (w710050 D w v (Equiv.swap 0 1)).1
  have s2: (Equiv.swap (0: Fin 4) 1) 2 = 2 := by decide
  have hL30: (Equiv.swap (0: Fin 4) 1) 3 = 3 := by decide
  have hnn: pairedWronskianRatio D w (v ∘ Equiv.swap 0 1) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [w069368, w069368, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, hL30,
      w020997]
  have hL1: smallerPairValuationRatio w (v ∘ Equiv.swap 0 1) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [hnA]; congr 2; exact max_comm _ _
  have hbe: w ((v ∘ Equiv.swap 0 1) 0+(v ∘ Equiv.swap 0 1) 1) = w (v 0+v 1) := by
    show w (v 1+v 0) = _; rw [add_comm]
  have hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, w239942, w491648⟩
    change w (v 1+v 0) < w (v 0) at w239942
    change w (v 1+v 0) < w (v 3) at w491648
    rw [add_comm] at w239942 w491648
    have := w159609 w w239942
    exact hN ⟨hn, this ▸ w239942, w491648⟩
  have hsN: smallerPairValuationRatio w v ≤ w (v 0+v 1) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio
    refine (div_le_div_iff_of_pos_right hL11).mpr ?_
    by_cases hb1: w (v 0+v 1) < w (v 1)
    · have hL20: w (v 3) ≤ w (v 0+v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e: w (v 0+v 1) = w (v 2+v 3) := by
        rw [show v 0+v 1 = -(v 2+v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at hL20 ⊢; exact w896173 w hL20
    · exact min_le_of_left_le (w896173 w (not_lt.mp hb1))
  have hs0: 0 < smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) hL11.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hL0 2)))
        (le_max_left _ _)
  have hT: (smallerPairValuationRatio w v*maxWronskianRatio D w v)^14 ≤
      ((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7 := by
    rw [show (smallerPairValuationRatio w v*maxWronskianRatio D w v)^14 = ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^2)^7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e: (smallerPairValuationRatio w v*maxWronskianRatio D w v)^2 = smallerPairValuationRatio w v^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have hL14: max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v*maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
    by_cases h0: w (v 0) = maxCoordinateValuation w v
    · exact w578642 D w δ v w573381 hap h2 hn hN hN' h0 hD
    · by_cases h1: w (v 1) = maxCoordinateValuation w v
      · have hu: SubMatrixRelEqCases D (v ∘ Equiv.swap 0 1) := (w710050 D w v _).2.2 w573381
        have hL115: (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := w578642 D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [hL115]; exact hN) (by rw [hnA]; exact h1) hD
        rw [hL115, hL1, hep, hnn] at this
        exact this.symm
      · exact w350128 D w δ v w573381 hN hN' (lt_of_le_of_ne (w612517 w v 0) h0)
          (lt_of_le_of_ne (w612517 w v 1) h1) hD
  unfold maxNonnegative_2
  rw [hep, hnn, hL1, hbe, hnA]
  exact w000268 _ _ _ _ _ _ hn.le hT hL14
theorem w993474 (maxWronskianRatio nn sc j: Γ) (hL0: nn ≤ maxWronskianRatio) (hL1: sc ≤ 1) (hj: j ≤ nn) :
    (sc*maxWronskianRatio)^6*j^8 ≤ (maxWronskianRatio*nn)^7 ∧ j^14 ≤ (maxWronskianRatio*nn)^7 := by
  constructor
  · calc (sc*maxWronskianRatio)^6*j^8 ≤ (1*maxWronskianRatio)^6*nn^8 := by gcongr
      _ = maxWronskianRatio^6*nn^7*nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ maxWronskianRatio^6*nn^7*maxWronskianRatio := by gcongr
      _ = (maxWronskianRatio*nn)^7 := by rw [mul_pow, pow_succ maxWronskianRatio 6, mul_right_comm]
  · calc j^14 ≤ nn^14 := by gcongr
      _ = nn^7*nn^7 := by rw [← pow_add]
      _ ≤ maxWronskianRatio^7*nn^7 := by gcongr
      _ = (maxWronskianRatio*nn)^7 := by rw [mul_pow]
theorem w544968 (maxWronskianRatio sc j γ: Γ) (hL1: sc ≠ 0) (hγ: γ ≤ sc)
    (hj: j*sc^6 ≤ γ^7*maxWronskianRatio) :
    (sc*maxWronskianRatio)^6*j^8 ≤ (γ^7*maxWronskianRatio^2 / sc^5)^7 ∧
      j^14 ≤ (γ^7*maxWronskianRatio^2 / sc^5)^7 := by
  have hs: (0: Γ) < sc := zero_lt_iff.2 hL1
  have hL106: (0: Γ) < sc^35 := pow_pos hs 35
  have e: (γ^7*maxWronskianRatio^2 / sc^5)^7 = γ^49*maxWronskianRatio^14 / sc^35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ hL106]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc*maxWronskianRatio)^6*j^8*sc^35*sc^7 = maxWronskianRatio^6*(j*sc^6)^8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ maxWronskianRatio^6*(γ^7*maxWronskianRatio)^8 := by gcongr
      _ = γ^49*maxWronskianRatio^14*γ^7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ^49*maxWronskianRatio^14*sc^7 := by gcongr
  · rw [le_div_iff₀ hL106]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j^14*sc^35*sc^49 = (j*sc^6)^14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ^7*maxWronskianRatio)^14 := by gcongr
      _ = γ^49*γ^49*maxWronskianRatio^14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ^49*sc^49*maxWronskianRatio^14 := by gcongr
      _ = γ^49*maxWronskianRatio^14*sc^49 := by rw [mul_right_comm]
theorem w642167 {α: Type} [SemilatticeSup α] [OrderBot α] (f: Fin 4 → α)
    (σ: Equiv.Perm (Fin 4)): (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w896539 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  have hab: a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1)*h
theorem w244778 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
    (hap: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h0: δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1: w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e: δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2: w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e: δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1
theorem w125760 {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ)
    (b g: F) (hbg: w b ≤ w g): w (δ (b - g) - δ b+δ g) ≤ w 2*w g := by
  have h1: w (δ (b + -g) - δ b - δ (-g)) ≤ w 2*w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2: w (δ (-1*g) - -1*δ g - g*δ (-1)) ≤ w 2*w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3: w (g*δ (-1)) ≤ w 2*w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (w244778 w δ hap) le_rfl
  have e: δ (b - g) - δ b+δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1*g) - -1*δ g - g*δ (-1))+g*δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3
theorem w741063 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (u0 u1 w991243: F)
    (h0: u0 ≠ 0) (h1: u1 ≠ 0) (h3: w991243 ≠ 0) (hbe: u0+u1 ≠ 0) (hlt: w (u0+u1) ≤ w u1)
    (heq: w u0 = w u1) :
    w ((u1+u0)*jjImpl D δ (u0 / w991243) ((u1+u0) / w991243) / (u0*w991243) +
      (u1 / u0)^2*((u0+u1)*jjImpl D δ (u1 / w991243) ((u0+u1) / w991243) / (u1*w991243)))*w u1 ≤
      w (D ((u0+u1) / w991243)) := by
  have h2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg: w ((u0+u1) / w991243) ≤ w (u1 / w991243) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh: u0 / w991243 = (u0+u1) / w991243 - u1 / w991243 := by ring
  have hL49 := w125760 w δ hap _ _ hbg
  rw [← hh] at hL49
  have hD: D (u0 / w991243) = D ((u0+u1) / w991243) - D (u1 / w991243) := by rw [hh, map_sub]
  have hδ: δ (u0 / w991243) = (δ (u0 / w991243) - δ ((u0+u1) / w991243)+δ (u1 / w991243)) +
      δ ((u0+u1) / w991243) - δ (u1 / w991243) := by ring
  have key: (u0+u1)*jjImpl D δ (u0 / w991243) ((u0+u1) / w991243) / (u0*w991243) +
      (u1 / u0)^2*((u0+u1)*jjImpl D δ (u1 / w991243) ((u0+u1) / w991243) / (u1*w991243)) =
      (δ (u0 / w991243) - δ ((u0+u1) / w991243)+δ (u1 / w991243))*D ((u0+u1) / w991243)*w991243 /
        (2*u0^2) := by
    unfold jjImpl symbol
    rw [hD]
    generalize δ (u0 / w991243) - δ ((u0+u1) / w991243)+δ (u1 / w991243) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0+u1) / w991243) = P
    generalize δ (u1 / w991243) = Q
    generalize D ((u0+u1) / w991243) = R
    generalize D (u1 / w991243) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / w991243) - δ ((u0+u1) / w991243)+δ (u1 / w991243) = e at hL49 ⊢
  have w503105: (0: Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1: (0: Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have hL144: (0: Γ) < w w991243 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he: w e*w w991243 ≤ w 2*w u1 := by
    rw [map_div₀] at hL49
    have := mul_le_mul' hL49 (le_refl (w w991243))
    rwa [mul_assoc, div_mul_cancel₀ _ hL144.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos w503105 (pow_pos hw1 2))]
  calc w e*w (D ((u0+u1) / w991243))*w w991243*w u1 =
        (w e*w w991243)*(w (D ((u0+u1) / w991243))*w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2*w u1)*(w (D ((u0+u1) / w991243))*w u1) := by gcongr
    _ = w (D ((u0+u1) / w991243))*(w 2*w u1^2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
theorem w766093 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hL2: w (v 0) = w (v 1)) (h23: w (v 2) = w (v 3)) :
    maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) ∧ smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
  have hnA: maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [hL2]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold smallerPairValuationRatio; rw [hL2, h23, max_self, max_self]
theorem w328404 {F: Type} [Field F] (w: Valuation F Γ) {A B r: F} (hr: w r = 1)
    (h: A = r*B): w A = w B := by
  rw [h, map_mul, hr, one_mul]
theorem w261135 {F: Type} [Field F] (w: Valuation F Γ) (A z z' : F) (h: w z ≤ w z') :
    w (A*z^7) ≤ w (A*z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr
theorem w127746 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a0 a1 a3: F} (h0: a0 ≠ 0) (h1: a1 ≠ 0) (h3: a3 ≠ 0) :
    a3*D ((a0+a1) / a3) = (a0+a1)*subringIdentity D (a1 / a3)+a0*subringIdentity D (a0 / a1) := by
  rw [w896539 D h1 h3, w896539 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w674875 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a0 a1 a2 a3: F} (h2: a2 ≠ 0) (h3: a3 ≠ 0) (hs: a0+a1+a2+a3 = 0) :
    D ((a0+a1) / a3) = -((a2 / a3)*subringIdentity D (a2 / a3)) := by
  have e: a0+a1 = -(a2+a3) := by linear_combination hs
  rw [e, w896539 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w243907 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (w573381: SubMatrixRelEqCases D v) (hL2: w (v 0) = w (v 1))
    (h23: w (v 2) = w (v 3)) (y: F) (hy: w y*w (v 1) ≤ w (D ((v 0+v 1) / v 3))) :
    w ((∏ i, v i)*y^7)*maxCoordinateValuation w v^3 ≤ pairedWronskianRatio D w v ∨
      w ((∏ i, v i)*y^7)*maxCoordinateValuation w v^3*smallerPairValuationRatio w v^6 ≤
        (w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have w570428 := w573381.ne 2
  have hL33 := w573381.ne 3
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hL31: ∏ i, v i = v 0*v 1*v 2*v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, hL1⟩ := w766093 w v hL2 h23
  have hpp: ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hL73: w (v 0 / v 1) = 1 := by
    rw [map_div₀, hL2, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have hL66: w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hL33)]
  have p1: (0: Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have hL34: (0: Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL33)
  have hL172 := w674875 D w570428 hL33 hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold pairedWronskianRatio
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key: w ((∏ i, v i)*y^7*v 1^5) ≤ w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) := by
      calc w ((∏ i, v i)*y^7*v 1^5) = w ((∏ i, v i) / v 1^2*(y*v 1)^7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1^2*D ((v 0+v 1) / v 3)^7) :=
            w261135 w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2*v 3*subringIdentity D (v 2 / v 3)^7) := by
            apply w328404 w (r := -((v 0 / v 1)*(v 2 / v 3)^7))
              (by rw [Valuation.map_neg, map_mul, map_pow, hL73, hL66, one_pow, one_mul])
            rw [hL172, hL31]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := w127746 D n0 n1 hL33
    have hL165: w (y*v 1*v 3) ≤ w (v 3*D ((v 0+v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have hL163: w (v 3*D ((v 0+v 1) / v 3)) ≤
        max (w ((v 0+v 1)*subringIdentity D (v 1 / v 3))) (w (v 0*subringIdentity D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (hL165.trans hL163) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [hL1, hnA, max_eq_right hB, min_eq_left hB]
      have key: w ((∏ i, v i)*y^7*v 3^3*(v 1 / v 3)^6) ≤
          w (((v 0+v 1) / v 3)^7*(v 1*v 3*subringIdentity D (v 1 / v 3)^7 / v 3^2)) := by
        calc w ((∏ i, v i)*y^7*v 3^3*(v 1 / v 3)^6) =
              w ((∏ i, v i)*v 3^3*(v 1 / v 3)^6 / (v 1*v 3)^7 *
                (y*v 1*v 3)^7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i)*v 3^3*(v 1 / v 3)^6 / (v 1*v 3)^7 *
                ((v 0+v 1)*subringIdentity D (v 1 / v 3))^7) := w261135 w _ _ _ hi
          _ = w (((v 0+v 1) / v 3)^7*(v 1*v 3*subringIdentity D (v 1 / v 3)^7 / v 3^2)) := by
              apply w328404 w (r := (v 0 / v 1)*(v 2 / v 3))
                (by rw [map_mul, hL73, hL66, one_mul])
              rw [hL31]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold pairedWronskianRatio
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos hL34 2)]
      have key: w ((∏ i, v i)*y^7*v 3^5) ≤ w (v 0*v 1*subringIdentity D (v 0 / v 1)^7) := by
        calc w ((∏ i, v i)*y^7*v 3^5) =
              w ((∏ i, v i)*v 3^5 / (v 1*v 3)^7*(y*v 1*v 3)^7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i)*v 3^5 / (v 1*v 3)^7*(v 0*subringIdentity D (v 0 / v 1))^7) :=
              w261135 w _ _ _ hi
          _ = w (v 0*v 1*subringIdentity D (v 0 / v 1)^7) := by
              apply w328404 w (r := (v 0 / v 1)^7*(v 2 / v 3))
                (by rw [map_mul, map_pow, hL73, hL66, one_pow, one_mul])
              rw [hL31]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
end w117286
end Arithmetic.LevelSeven
end
end

/- P.M24884 · DirectionalValuations.AcRflCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w117286
theorem w765012 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (v: Fin 4 → F) (hA: w851393) (w573381: SubMatrixRelEqCases D v)
    (hw: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hn: pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN: CondSuccCondition D w v): maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have hL33 := w573381.ne 3
  have hbe: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hs: v 0+v 1+v 2+v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hb1: w (v 0+v 1) < w (v 1) := hN.2.1
  have hL20: w (v 0+v 1) < w (v 3) := hN.2.2
  have hL2: w (v 0) = w (v 1) := by
    have e: v 0 = (v 0+v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23: w (v 2) = w (v 3) := by
    have e: v 2 = -(v 0+v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1: (0: Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have hL34: (0: Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL33)
  obtain ⟨hnA, hL1⟩ := w766093 w v hL2 h23
  have e0: (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1: (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2: (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have w694113: (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hL17: maxCoordinateValuation w (v ∘ Equiv.swap 0 1) = maxCoordinateValuation w v :=
    w642167 (fun i => w (v i)) (Equiv.swap 0 1)
  have hL38: maxWronskianRatio D w (v ∘ Equiv.swap 0 1) = maxWronskianRatio D w v := (w710050 D w v (Equiv.swap 0 1)).1
  have hL121: pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [hL17, e0, e1]
    congr 1
    rw [w896539 D n1 n0, w896539 D n0 n1]
    have e: v 1*v 0*(D (v 1) / v 1 - D (v 0) / v 0)^7 =
        -(v 0*v 1*(D (v 0) / v 0 - D (v 1) / v 1)^7) := by ring
    rw [e, Valuation.map_neg]
  have hL173: pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [hL17, e2, w694113]
  have hnn' : pairedWronskianRatio D w (v ∘ Equiv.swap 0 1) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [hL121, hL173]
  have hL28: smallerPairValuationRatio w (v ∘ Equiv.swap 0 1) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [hL17, e0, e1, e2, w694113, max_comm (w (v 1))]
  have hL85: (v ∘ Equiv.swap 0 1) 0+(v ∘ Equiv.swap 0 1) 1 = v 0+v 1 := by
    rw [e0, e1, add_comm]
  have hN' : CondSuccCondition D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', hL38]; exact hn, ?_, ?_⟩
    · rw [hL85, e1, hL2]; exact hb1
    · rw [hL85, w694113]; exact hL20
  have hL162: ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs: maxNonnegative D w δ v = w ((∏ i, v i)*nonnegativeMaxNonnegative D δ v^7)*maxCoordinateValuation w v^3 := by
    unfold maxNonnegative; rw [if_pos hN]
  have hL58: maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i)*nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)^7)*maxCoordinateValuation w v^3 := by
    unfold maxNonnegative; rw [if_pos hN', hL162, hL17]
  have hL87: smallerPairValuationRatio w v ≤ 1 := by
    rw [hL1, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have hL41: smallerPairValuationRatio w v ≠ 0 := by
    rw [hL1]
    exact div_ne_zero (lt_min p1 hL34).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ: w (v 0+v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
    rw [hL1]; exact div_le_div_of_nonneg_right (le_min hb1.le hL20.le) zero_le
  have hL100: ∀ y, w y*w (v 1) ≤ w (D ((v 0+v 1) / v 3)) →
      max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^6*(w ((∏ i, v i)*y^7)*maxCoordinateValuation w v^3)^8)
        ((w ((∏ i, v i)*y^7)*maxCoordinateValuation w v^3)^14) ≤
      max ((maxWronskianRatio D w v*pairedWronskianRatio D w v)^7)
        (((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7) := by
    intro y hy
    rcases w243907 D w v w573381 hL2 h23 y hy with h | h
    · have := w993474 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) _ hn.le hL87 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := w544968 (maxWronskianRatio D w v) (smallerPairValuationRatio w v) _ _ hL41 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz: maxNonnegative_2 D w δ v = max (max ((maxWronskianRatio D w v*pairedWronskianRatio D w v)^7)
      (((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7))
      (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^6*(w ((∏ i, v i)*nonnegativeMaxNonnegative D δ v^7)*maxCoordinateValuation w v^3)^8)
        ((w ((∏ i, v i)*nonnegativeMaxNonnegative D δ v^7)*maxCoordinateValuation w v^3)^14)) := by
    unfold maxNonnegative_2; rw [hjs]
  have hz' : maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = max (max ((maxWronskianRatio D w v*pairedWronskianRatio D w v)^7)
      (((w (v 0+v 1) / maxCoordinateValuation w v)^7*maxWronskianRatio D w v^2 / smallerPairValuationRatio w v^5)^7))
      (max ((smallerPairValuationRatio w v*maxWronskianRatio D w v)^6 *
          (w ((∏ i, v i)*nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)^7)*maxCoordinateValuation w v^3)^8)
        ((w ((∏ i, v i)*nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)^7)*maxCoordinateValuation w v^3)^14)) := by
    unfold maxNonnegative_2; rw [hL58, hL38, hnn', hL28, hL85, hL17]
  by_cases hX: w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)) = w (nonnegativeMaxNonnegative D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk: w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)+(v 1 / v 0)^2*nonnegativeMaxNonnegative D δ v)*w (v 1) ≤
        w (D ((v 0+v 1) / v 3)) := by
      have hX' : nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) =
          (v 1+v 0)*jjImpl D δ (v 0 / v 3) ((v 1+v 0) / v 3) / (v 0*v 3) := by
        unfold nonnegativeMaxNonnegative; rw [e0, e1, w694113]
      rw [hX']
      exact w741063 D w δ hap (v 0) (v 1) (v 3) n0 n1 hL33 hbe hb1.le hL2
    have hL108: w ((v 1 / v 0)^2*nonnegativeMaxNonnegative D δ v) = w (nonnegativeMaxNonnegative D δ v) := by
      rw [map_mul, map_pow, map_div₀, hL2, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [hL108]; exact hX)] at hk
    have hy' : w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1))*w (v 1) ≤ w (D ((v 0+v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy: w (nonnegativeMaxNonnegative D δ v)*w (v 1) ≤ w (D ((v 0+v 1) / v 3)) := by
      rw [← hL108]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (hL100 _ hy), max_eq_left (hL100 _ hy')]
theorem w022605 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2: F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h
theorem w060311 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w943201 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a: F} (ha: a ≠ 0): subringIdentity D (a / a) = 0 := by
  simp [subringIdentity, div_self ha]
theorem w626788 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w060311 D (hu i) (hu j), w060311 D (hu j) (hu i),
    show u j*u i*(subringIdentity D (u j) - subringIdentity D (u i))^7 =
      -(u i*u j*(subringIdentity D (u i) - subringIdentity D (u j))^7) by ring,
    Valuation.map_neg]
theorem w613631 {K F: Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hap: IsHomogeneousSubalgebraCondition 2 w δ) {a b c: F}
    (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) :
    w (jjImpl D δ (a / c) (b / c) - ((δ a / a - δ c / c)*(subringIdentity D b - subringIdentity D c) -
      (δ b / b - δ c / c)*(subringIdentity D a - subringIdentity D c)) / 2) ≤
      max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c))) := by
  have h2: (2: F) ≠ 0 := w022605 (K := K)
  have w503105: 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have hL132: w (δ a - a / c*δ c - c*δ (a / c)) ≤ w 2*w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have hL169: w (δ b - b / c*δ c - c*δ (b / c)) ≤ w 2*w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key: jjImpl D δ (a / c) (b / c) - ((δ a / a - δ c / c)*subringIdentity D (b / c) -
      (δ b / b - δ c / c)*subringIdentity D (a / c)) / 2 =
      ((δ b - b / c*δ c - c*δ (b / c)) / b*subringIdentity D (a / c) -
        (δ a - a / c*δ c - c*δ (a / c)) / a*subringIdentity D (b / c)) / 2 := by
    unfold jjImpl symbol subringIdentity
    field_simp
    ring
  rw [← w060311 D hb hc, ← w060311 D ha hc, key, map_div₀,
    div_le_iff₀ w503105]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c*δ c - c*δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact hL169
  have ha' : w ((δ a - a / c*δ c - c*δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact hL132
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2*w (subringIdentity D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2*w (subringIdentity D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl
theorem w361867 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (i: Fin 4): 0 < maxCoordinateValuation w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
theorem w591030 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (i: Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w568055 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => w591030 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := w591030 w (u ∘ σ) (σ.symm i)
    simpa using this
theorem w647232 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j k l: Fin 4)
    (hP: ∏ m, u m = u i*u j*(u k*u l)) :
    w ((∏ m, u m)*subringIdentity D (u i / u j)^7) / maxCoordinateValuation w u^4 =
      pp D w u i j*(w (u k*u l) / maxCoordinateValuation w u^2) := by
  unfold pp
  rw [hP, show u i*u j*(u k*u l)*subringIdentity D (u i / u j)^7 =
      u i*u j*subringIdentity D (u i / u j)^7*(u k*u l) by ring, Valuation.map_mul,
    show maxCoordinateValuation w u^4 = maxCoordinateValuation w u^2*maxCoordinateValuation w u^2 by rw [← pow_add], mul_div_mul_comm]
theorem w702189 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0) (k l: Fin 4) (hk: k = 0 ∨ k = 1) (hl: l = 2 ∨ l = 3) :
    w (u k*u l) / maxCoordinateValuation w u^2 ≤ smallerPairValuationRatio w u := by
  have hn := w361867 w u hu 0
  have hA: w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB: w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM: max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ maxCoordinateValuation w u :=
    max_le (max_le (w591030 w u 0) (w591030 w u 1))
      (max_le (w591030 w u 2) (w591030 w u 3))
  unfold smallerPairValuationRatio
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k)*w (u l) ≤ max (w (u 0)) (w (u 1))*max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))*maxCoordinateValuation w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
theorem w775940 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j k l: Fin 4)
    (hP: ∏ m, u m = u i*u j*(u k*u l)) (hr: w (u k*u l) / maxCoordinateValuation w u^2 ≤ smallerPairValuationRatio w u) :
    w ((∏ m, u m)*subringIdentity D (u i / u j)^7) / maxCoordinateValuation w u^4 ≤
      max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  rw [w647232 D w u i j k l hP, mul_comm (smallerPairValuationRatio w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)
theorem w939956 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j k l: Fin 4)
    (hP: ∏ m, u m = u i*u j*(u k*u l)) (hpp: pp D w u i j ≤ pairedWronskianRatio D w u)
    (hu: ∀ i, u i ≠ 0) :
    w ((∏ m, u m)*subringIdentity D (u i / u j)^7) / maxCoordinateValuation w u^4 ≤
      max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  rw [w647232 D w u i j k l hP]
  have hn := w361867 w u hu 0
  have hr: w (u k*u l) / maxCoordinateValuation w u^2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (w591030 w u k) (w591030 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)
theorem w712784 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (i j: Fin 4) :
    w ((∏ m, u m)*subringIdentity D (u i / u j)^7) / maxCoordinateValuation w u^4 ≤
      max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  have hL2: pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hL19: pp D w u 1 0 ≤ pairedWronskianRatio D w u := (w626788 D w u hu 1 0).trans_le hL2
  have h23: pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have h32: pp D w u 3 2 ≤ pairedWronskianRatio D w u := (w626788 D w u hu 3 2).trans_le h23
  have hL123 := w702189 w u hu 0 2 (by simp) (by simp)
  have hL128 := w702189 w u hu 0 3 (by simp) (by simp)
  have hL89 := w702189 w u hu 1 2 (by simp) (by simp)
  have hL74 := w702189 w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [subringIdentity])
    | (refine w939956 D w u _ _ 2 3 ?_ hL2 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 2 3 ?_ hL19 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 0 2 ?_ hL123; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 0 3 ?_ hL128; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 1 2 ?_ hL89; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 1 3 ?_ hL74; simp only [Fin.prod_univ_four]; ring1)
theorem w502425 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) :
    w (∏ m, u m)*(Finset.univ.sup fun c: Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))^7 /
      maxCoordinateValuation w u^4 ≤ max (smallerPairValuationRatio w u*maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ: Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (subringIdentity D (u c.1 / u c.2)))
  rw [hc]
  have := w712784 D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this
theorem w579910 {F: Type} [Field F] (w: Valuation F Γ) (P: F) (N T E: Γ) (x y ζ: F)
    (hζ: w ζ = 1) (h: w (x+ζ*y) ≤ E) (hE: w P*E^7 / N ≤ T) :
    max (w (P*x^7) / N) T = max (w (P*y^7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy: w x = w y
  · rw [hxy]
  · have hy' : w (ζ*y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax: w (x+ζ*y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx: w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy: w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono: ∀ t, t ≤ E → w P*t^7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]
theorem w973448 (e n s j t: Γ) (hn: n ≤ e) (ht: s^14 ≤ t) :
    max (max ((e*n)^7) t) (max (s^6*j^8) (j^14)) =
      max (max ((e*n)^7) t) (max j (max s n)^14) := by
  have hp: ∀ a b: Γ, max a b^14 = max (a^14) (b^14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn: n^14 ≤ (e*n)^7 := by
    rw [mul_pow, show n^14 = n^7*n^7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj: s^6*j^8 ≤ max (s^14) (j^14) := by
    rcases le_total s j with h | h
    · calc s^6*j^8 ≤ j^6*j^8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j^14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s^6*j^8 ≤ s^6*s^8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s^14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)
theorem w259497 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hu: ∀ i, u i ≠ 0): 0 < smallerPairValuationRatio w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold smallerPairValuationRatio
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (w361867 w u hu 0).ne')
theorem w519674 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (hs: min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0+u 1)) :
    (smallerPairValuationRatio w u*maxWronskianRatio D w u)^14 ≤
      ((w (u 0+u 1) / maxCoordinateValuation w u)^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 := by
  have hL1 := w259497 w u hu
  have h1: smallerPairValuationRatio w u ≤ w (u 0+u 1) / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1: smallerPairValuationRatio w u^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 = (smallerPairValuationRatio w u*maxWronskianRatio D w u)^2 := by
    rw [show smallerPairValuationRatio w u^7 = smallerPairValuationRatio w u^5*smallerPairValuationRatio w u^2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hL1.ne'), mul_pow]
  calc (smallerPairValuationRatio w u*maxWronskianRatio D w u)^14 = ((smallerPairValuationRatio w u*maxWronskianRatio D w u)^2)^7 := by rw [← pow_mul]
    _ = (smallerPairValuationRatio w u^7*maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7
theorem w031641 {F: Type} [Field F] (w: Valuation F Γ) (a b: F)
    (h: w b ≤ w (a+b)): max (w a) (w b) ≤ w (a+b) := by
  refine max_le ?_ h
  have := w.map_sub (a+b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)
theorem w185208 {F: Type} [Field F] (w: Valuation F Γ) (a b: F)
    (h: w (a+b) < w a): w b = w a := by
  by_contra hL0
  rcases lt_or_gt_of_ne hL0 with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)
theorem w676916 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (hn: pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0+u 1) := by
  have heq: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23: u 2+u 3 = -(u 0+u 1) := by linear_combination heq
  unfold CondSuccCondition at hN
  push Not at hN
  by_cases h1: w (u 0+u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := w031641 w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (w031641 w (u 0) (u 1) (not_lt.mp h1))
theorem w874490 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b c d: F} (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0) (hab: a+b ≠ 0)
    (hsum: a+b+c+d = 0) :
    subringIdentity D (a / c) = subringIdentity D (a / b)*(b / (a+b)) - subringIdentity D (c / d)*(d / (c+d)) := by
  rw [w060311 D ha hc, w060311 D ha hb, w060311 D hc hd]
  obtain rfl: d = -(a+b+c) := by linear_combination hsum
  rw [show c + -(a+b+c) = -(a+b) by ring]
  have hab' : -(a+b) ≠ 0 := neg_ne_zero.mpr hab
  have habc: a+b+c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab: c+a+b ≠ 0 := fun h => habc (by linear_combination h)
  unfold subringIdentity
  simp only [map_neg, map_add]
  field_simp
  ring
end w117286
end Arithmetic.LevelSeven
end
end
end
