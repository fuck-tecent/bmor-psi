import Conjectures.Goldbach.AlreadFourTerm.Geometry.CenterOrders1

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
namespace w335994
theorem w168480 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (W: Valuation F Γ) (u: Fin 4 → F) {x: F}
    (h: W x^7*W (∏ i, u i)^2 < maxWronskianRatio D W u^2*maxCoordinateValuation W u^8) :
    W x^14*W (∏ i, u i)^4 < w479638 D W u := by
  have e1: W x^14*W (∏ i, u i)^4 = (W x^7*W (∏ i, u i)^2)^2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2: w479638 D W u = (maxWronskianRatio D W u^2*maxCoordinateValuation W u^8)^2 := by
    rw [w479638, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)
theorem w189238 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hM: w357267 u S q0 I) (C: Choice u S q0 I) :
    S.finsuppStrictBound (gam D u^2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k*C.E k)^14*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (u k))
  have ha' : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u := ha.symm
  obtain ⟨A, hA, hL210⟩ := w840711 D S.finsuppStrictBound u hs.ne a ha'
  have hN: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := ha' ▸ S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne a)
  have hle: ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have he: maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    have hom: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp: pp D S.finsuppStrictBound u i j ≠ 0 := by
      rw [Arithmetic.LevelSeven.pp]
      exact div_ne_zero (S.finsuppStrictBound.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT: maxWronskianRatio D S.finsuppStrictBound u^2*maxCoordinateValuation S.finsuppStrictBound u^8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hQ: ∀ i j, w401350 S.finsuppStrictBound (S.finsuppStrictBound (∏ i, u i)^2)
      (S.finsuppStrictBound 2^7*(maxWronskianRatio D S.finsuppStrictBound u^2*maxCoordinateValuation S.finsuppStrictBound u^8)) (2*A i*A j) := fun i j => by
    unfold w401350
    rw [map_mul, map_mul]
    exact w944544 (hL210 i) (hL210 j) (w124834 _ _ i) (w124834 _ _ j)
  have hL63: gam D u = A 0 - A 1+(A 2 - A 3) := by
    simp only [gam, hA]
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply w168480
  rw [hL63]
  by_cases h4: ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := w235057 hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := w235057 hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have hL223 := w235057 hS hM C hA (swap 1 3*swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have hL350 := w235057 hS hM C hA (swap 0 1*swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have hL357 := w235057 hS hM C hA (swap 0 1*swap 1 3*swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have hL358 := w235057 hS hM C hA (swap 0 2*swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key: (A 0 - A 1+(A 2 - A 3))^2 +
        (u 0*C.E 0+u 1*C.E 1+u 2*C.E 2+u 3*C.E 3) =
        (-(2*A 0*A 0) - 2*A 0*A 1 - 2*A 0*A 1+2*A 0*A 2+2*A 0*A 2
         + 2*A 0*A 3+2*A 0*A 3 - 2*A 1*A 1+2*A 1*A 2+2*A 1*A 2
         + 2*A 1*A 3+2*A 1*A 3 - 2*A 2*A 2 - 2*A 2*A 3 - 2*A 2*A 3
         - 2*A 3*A 3) - (
        (u 1*C.E 0+u 0*C.E 1
          - (A 2 - A 3)*(A 0 - A 1+A 2 - A 3)) +
        (u 2*C.E 0+u 0*C.E 2
          - (A 1 - A 3)*(A 0 - A 2+A 1 - A 3)) +
        (u 3*C.E 0+u 0*C.E 3
          - (A 1 - A 2)*(A 0 - A 3+A 1 - A 2)) +
        (u 2*C.E 1+u 1*C.E 2
          - (A 0 - A 3)*(A 1 - A 2+A 0 - A 3)) +
        (u 3*C.E 1+u 1*C.E 3
          - (A 0 - A 2)*(A 1 - A 3+A 0 - A 2)) +
        (u 3*C.E 2+u 2*C.E 3
          - (A 0 - A 1)*(A 2 - A 3+A 0 - A 1))) := by
      linear_combination (C.E 0+C.E 1+C.E 2+C.E 3)*hsum
    rw [key]
    refine w625535 ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply w557010
      | apply w782841
      | apply w147799))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.finsuppStrictBound (u m) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_ne (hle m) hm
    set ρ: Perm (Fin 4) := swap 3 m with w782590
    have hL181: ρ 3 = m := swap_apply_left 3 m
    have w641148: ∀ i, i ≠ 3 → S.finsuppStrictBound (u (ρ i)) = maxCoordinateValuation S.finsuppStrictBound u := fun i hi =>
      w033151 hS m (ρ i) (fun h => hi (ρ.injective (h ▸ hL181).symm)) hm'
    have hL10 := w641148 0 (by decide)
    have w747348 := w641148 1 (by decide)
    have hL14 := w641148 2 (by decide)
    have hL75: S.finsuppStrictBound (u (ρ 3)) < maxCoordinateValuation S.finsuppStrictBound u := hL181 ▸ hm'
    have hf: ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u), u k*C.E k =
        u (ρ 0)*C.E (ρ 0)+u (ρ 1)*C.E (ρ 1)+u (ρ 2)*C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [hL10, w747348, hL14, ite_true, hL75.ne, ite_false, add_zero]
    rw [hf]
    have hsr: u (ρ 0)+u (ρ 1)+u (ρ 2)+u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG: A 0^2+A 1^2+A 2^2+A 3^2 =
        A (ρ 0)^2+A (ρ 1)^2+A (ρ 2)^2+A (ρ 3)^2 := by
      have := Equiv.sum_comp ρ (fun i => A i^2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := w235057 hS hM C hA (ρ*swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide: (swap 2 3: Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide: (swap 2 3: Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide: (swap 2 3: Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide: (swap 2 3: Perm (Fin 4)) 3 = 2))
      hL10 w747348 hL14
    have p2 := w235057 hS hM C hA (ρ*(swap 1 2*swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide: (swap 1 2*swap 2 3: Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide: (swap 1 2*swap 2 3: Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide: (swap 1 2*swap 2 3: Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide: (swap 1 2*swap 2 3: Perm (Fin 4)) 3 = 1))
      hL10 hL14 w747348
    have hL223 := w235057 hS hM C hA (ρ*(swap 0 1*swap 1 2*swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide: (swap 0 1*swap 1 2*swap 2 3: Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide: (swap 0 1*swap 1 2*swap 2 3: Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide: (swap 0 1*swap 1 2*swap 2 3: Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide: (swap 0 1*swap 1 2*swap 2 3: Perm (Fin 4)) 3 = 0))
      w747348 hL14 hL10
    have key: (A 0 - A 1+(A 2 - A 3))^2 +
        (u (ρ 0)*C.E (ρ 0)+u (ρ 1)*C.E (ρ 1)+u (ρ 2)*C.E (ρ 2)) =
        ((-(2*A 0*A 1)+2*A 0*A 2 - 2*A 0*A 3 - 2*A 1*A 2+2*A 1*A 3
          - 2*A 2*A 3) +
        (2*A (ρ 0)*A (ρ 1) - 2*A (ρ 1)*A (ρ 2)+2*A (ρ 1)*A (ρ 3)
          + 2*A (ρ 2)*A (ρ 3)
         + 2*A (ρ 2)*A (ρ 3) - 2*A (ρ 3)*A (ρ 3)) - (
        (u (ρ 1)*C.E (ρ 0)+u (ρ 0)*C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2))*(A (ρ 0) - A (ρ 1)+A (ρ 3) - A (ρ 2))) +
        (u (ρ 2)*C.E (ρ 0)+u (ρ 0)*C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1))*(A (ρ 0) - A (ρ 2)+A (ρ 3) - A (ρ 1))) +
        (u (ρ 2)*C.E (ρ 1)+u (ρ 1)*C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0))*(A (ρ 1) - A (ρ 2)+A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3)*C.E (ρ 0)+u (ρ 3)*C.E (ρ 1)+u (ρ 3)*C.E (ρ 2)) := by
      linear_combination hG+(C.E (ρ 0)+C.E (ρ 1)+C.E (ρ 2))*hsr
    rw [key]
    refine w938115 (w625535 ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply w557010
        | apply w782841
        | apply w147799))
    · exact w509434 (w509434
        (w530408 S.finsuppStrictBound hN he hL10 hL75 (w833847 hM C _))
        (w530408 S.finsuppStrictBound hN he w747348 hL75 (w833847 hM C _)))
        (w530408 S.finsuppStrictBound hN he hL14 hL75 (w833847 hM C _))
theorem w796430 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]
theorem w701766 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]
theorem w758322 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero =>
    simp [logLeNatAbs]
    rfl
  | succ n ih =>
    rw [pow_succ, w796430 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w981783 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero =>
    simp [primrecSucc]
    rfl
  | succ n ih =>
    rw [pow_succ, w701766 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w944040 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := w796430 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith
theorem w513911 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h
theorem w536753 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ho: primrecSucc a = primrecSucc b) (h: a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy: Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)
theorem w674278 {a b: Γ} (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (w513911 hb h') (not_le.mpr h)
theorem w616270 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {x y: F} (h: S.finsuppStrictBound (x - y) < S.finsuppStrictBound x)
    (d: S.Dir): S.w d x = S.w d y := by
  by_cases hxy: x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx: x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := w536753 ((S.finsuppStrictBound).ne_zero_iff.mpr hxy) ((S.finsuppStrictBound).ne_zero_iff.mpr hx)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt: S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (w513911 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e: y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
theorem w336982: ∀ a b c d: Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
theorem w932973 (k l m: Fin 4): ∃ n: Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h: (({k, l, m}: Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩
theorem w639681 (k l m: Fin 4) (hL15: k ≠ l) (hL200: k ≠ m) (hlm: l ≠ m) :
    ∃ σ: Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := w932973 k l m
  have hf: Function.Injective (![k, l, n, m]: Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩
theorem w615441 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) :
    ∃ i: Fin 3, pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (toFunInvFun i u) := by
  have t0: toFunInvFun 0 u = u := by
    funext x
    simp [toFunInvFun]
  have t1: ∀ j, toFunInvFun 1 u j = u ((swap (1: Fin 4) 2) j) := fun j => rfl
  have t2: ∀ j, toFunInvFun 2 u j = u ((swap (1: Fin 4) 3) j) := fun j => rfl
  have e: ∀ v: Fin 4 → F, pairedWronskianRatio D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ: ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := w336982 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1: (swap (1: Fin 4) 2) 0 = 0 ∧ (swap (1: Fin 4) 2) 1 = 2 ∧ (swap (1: Fin 4) 2) 2 = 1 ∧
      (swap (1: Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2: (swap (1: Fin 4) 3) 0 = 0 ∧ (swap (1: Fin 4) 3) 1 = 3 ∧ (swap (1: Fin 4) 3) 2 = 2 ∧
      (swap (1: Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have hL20: ∀ v: Fin 4 → F, ∀ a b c d: Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact w407444 D w v _ _
  have n1: pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show toFunInvFun 1 u = u ∘ swap (1: Fin 4) 2 from rfl, w210832, w210832, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have w570428: pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show toFunInvFun 2 u = u ∘ swap (1: Fin 4) 3 from rfl, w210832, w210832, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0: pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have hL54: pairedWronskianRatio D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, w210832, w210832]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [hL54, n0, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [hL54, n0, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [hL54, n1, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [hL54, n1, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [hL54, w570428, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [hL54, w570428, hL20 u _ _ _ _ h1, hL20 u _ _ _ _ h2, max_comm]⟩
theorem w861093 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (τ: Perm (Fin 4)): ¬ CondSuccCondition D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := w615441 D w u τ
  rw [hi, w847387] at h
  exact hz ⟨i, h⟩
theorem w804345 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (τ: Perm (Fin 4)) (i: Fin 3): ¬ CondSuccCondition D w (toFunInvFun i (u ∘ τ)) :=
  w861093 D w u hz (τ*swap 1 i.succ)
theorem w757435 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {x y z t P o g e N: F}
    (hP: P = x*y*z*t) (hx: x ≠ 0) (hy: y ≠ 0) (hz: z ≠ 0) (ht: t ≠ 0) (he: e ≠ 0)
    (hN: N ≠ 0) (hom: S.finsuppStrictBound (x*y*o^7) ≤ S.finsuppStrictBound e*S.finsuppStrictBound N^2)
    (hg: S.finsuppStrictBound g^28*S.finsuppStrictBound P^4 < S.finsuppStrictBound e^4*S.finsuppStrictBound N^16) (hL70: S.finsuppStrictBound z = S.finsuppStrictBound N) :
    S.finsuppStrictBound (P^2*(o*g / z)^7 / t) < S.finsuppStrictBound (e^2) := by
  have hpos: 0 < S.finsuppStrictBound (e^2) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho: o = 0
  · simpa [ho] using hpos
  by_cases hg0: g = 0
  · simpa [hg0] using hpos
  have hP0: P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have hL83: S.finsuppStrictBound x ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hx
  have hL97: S.finsuppStrictBound y ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hy
  have wz: S.finsuppStrictBound z ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hz
  have wt: S.finsuppStrictBound t ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ht
  have hL88: S.finsuppStrictBound e ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr he
  have hL119: S.finsuppStrictBound N ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hN
  have wo: S.finsuppStrictBound o ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ho
  have w814908: S.finsuppStrictBound g ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hg0
  have hL192: S.finsuppStrictBound P ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hP0
  have h1 := w513911 (by simp [hL83, hL97, wo]) hom
  have h2 := w536753 (by simp [w814908, hL192]) (by simp [hL88, hL119])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hg
  have h3: logLeNatAbs (S.finsuppStrictBound P) = logLeNatAbs (S.finsuppStrictBound x)+logLeNatAbs (S.finsuppStrictBound y)+logLeNatAbs (S.finsuppStrictBound z)+logLeNatAbs (S.finsuppStrictBound t) := by
    rw [hP, map_mul, map_mul, map_mul, w796430 (by simp [hL83, hL97, wz]) wt,
      w796430 (by simp [hL83, hL97]) wz, w796430 hL83 hL97]
  apply w674278 (by simp [hL88])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [hL70] at h3 ⊢
  simp (disch := simp [*]) only [w796430, w758322, w944040]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith
theorem w181342 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {u: Fin 4 → F} (hs: SubMatrixRelEqCases D u) :
    ∃ e: F, e ≠ 0 ∧ maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound e ∧ ∃ a, maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
  have hna: maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := ha
  have hep: maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (u c.1*u c.2*subringIdentity D (u c.1 / u c.2)^7 / u a^2) := by
    have e1: maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  have hle: pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq: u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.finsuppStrictBound).zero_iff] at h
    simp [subringIdentity, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.finsuppStrictBound).zero_iff] at h
    exact hs.ne a h
theorem w272832 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (a b: Fin 4) :
    w (u a*u b*subringIdentity D (u a / u b)^7) ≤ maxWronskianRatio D w u*maxCoordinateValuation w u^2 := by
  have hle: pp D w u a b ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN: 0 < maxCoordinateValuation w u^2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle
theorem w660350 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w776774 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (σ: Perm (Fin 4)) :
    gam D (u ∘ σ) = gam D u+2*subringIdentity D (u (σ 0) / u 0)+2*subringIdentity D (u (σ 2) / u 2) := by
  have hsum: ∑ i, subringIdentity D (u (σ i)) = ∑ i, subringIdentity D (u i) := Equiv.sum_comp σ (fun i => subringIdentity D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [gam, Function.comp_apply]
  rw [w660350 D (hu _) (hu _), w660350 D (hu _) (hu _),
    w660350 D (hu _) (hu _), w660350 D (hu _) (hu _),
    w660350 D (hu _) (hu _), w660350 D (hu _) (hu _)]
  linear_combination (-1: F)*hsum
theorem w516817 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) {a b c d o e N P: F}
    (hP: P = a*b*c*d) (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hd: d ≠ 0) (he: e ≠ 0)
    (hN: N ≠ 0) (hom: S.finsuppStrictBound (a*b*o^7) ≤ S.finsuppStrictBound e*S.finsuppStrictBound N^2) (hL239: S.finsuppStrictBound c ≤ S.finsuppStrictBound N)
    (hL283: S.finsuppStrictBound d ≤ S.finsuppStrictBound N) (h2: S.finsuppStrictBound 2 < 1) :
    S.finsuppStrictBound (2*o)^28*S.finsuppStrictBound P^4 < S.finsuppStrictBound (e^4*N^16) := by
  have hpos: 0 < S.finsuppStrictBound (e^4*N^16) :=
    zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho: 2*o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have hL128: (2: F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0: P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have hL82: S.finsuppStrictBound a ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ha
  have hL93: S.finsuppStrictBound b ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hb
  have w127315: S.finsuppStrictBound c ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hc
  have wd: S.finsuppStrictBound d ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hd
  have hL88: S.finsuppStrictBound e ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr he
  have hL119: S.finsuppStrictBound N ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hN
  have wo: S.finsuppStrictBound o ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ho'
  have w187560: S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hL128
  have hL192: S.finsuppStrictBound P ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hP0
  have h1 := w513911 (by simp [hL82, hL93, wo]) hom
  have hc1 := w513911 w127315 hL239
  have hL349 := w513911 wd hL283
  have h21: logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := w536753 w187560 one_ne_zero (by rw [S.hPrimrecSuccEqZero, ← map_one S.finsuppStrictBound, S.hPrimrecSuccEqZero]) h2
    have l1: logLeNatAbs (1: Γ) = 0 := by
      simp [logLeNatAbs]
      rfl
    rwa [l1] at this
  have h3: logLeNatAbs (S.finsuppStrictBound P) = logLeNatAbs (S.finsuppStrictBound a)+logLeNatAbs (S.finsuppStrictBound b)+logLeNatAbs (S.finsuppStrictBound c)+logLeNatAbs (S.finsuppStrictBound d) := by
    rw [hP, map_mul, map_mul, map_mul, w796430 (by simp [hL82, hL93, w127315]) wd,
      w796430 (by simp [hL82, hL93]) w127315, w796430 hL82 hL93]
  apply w674278 (by simp [hL88, hL119])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [w796430, w758322] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith
theorem w591041 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {c s: Γ}
    (hx: w x^28*c < s) (hy: w y^28*c < s): w (x+y)^28*c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy
theorem w741425 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) :
    maxWronskianRatio D w u^14 ≤ dEqAdd D w δ u := by
  unfold dEqAdd
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14
theorem w407140 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hg: S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u ∨ gam D u = 0)
    (σ: Perm (Fin 4)): S.finsuppStrictBound (gam D (u ∘ σ))^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  have hL139: w479638 D S.finsuppStrictBound u = S.finsuppStrictBound (e^4*u a^16) := by
    rw [w479638, hep, hna, map_mul, map_pow, map_pow]
  have hpos: 0 < S.finsuppStrictBound (e^4*u a^16) :=
    zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
  have le: ∀ k, S.finsuppStrictBound (u k) ≤ S.finsuppStrictBound (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ k)
  have two: ∀ b c: Fin 4,
      S.finsuppStrictBound (2*subringIdentity D (u b / u c))^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u := by
    intro b c
    rw [hL139]
    by_cases hbc: b = c
    · subst hbc
      rw [div_self (hu b)]
      have: subringIdentity D (1: F) = 0 := by simp [subringIdentity]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, w171211, -⟩ := w932973 b c b
    obtain ⟨τ, h0, h1, -⟩ := w639681 b c m hbc (Ne.symm hmb) (Ne.symm w171211)
    have hP: ∏ i, u i = u b*u c*u (τ 2)*u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := w272832 D S.finsuppStrictBound u hu b c
    rw [hep, hna] at hom
    exact w516817 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [w776774 D u hu σ]
  refine w591041 S.finsuppStrictBound (w591041 S.finsuppStrictBound ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, hL139]
    exact hpos
theorem w211558 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (hL45: ∀ σ: Perm (Fin 4),
      S.finsuppStrictBound (gam D (u ∘ σ))^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    {k l: Fin 4} (hk: k ∈ I) (hL13: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (hL23: S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u)
    (hL15: k ≠ l): l ∈ I ∧ ∀ d, primrecSucc (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  have le: ∀ j, S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun j =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  obtain ⟨m, w062960, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.finsuppStrictBound (u m) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨a, hak, w789970, -⟩ := w932973 k l k
    obtain ⟨b, w051119, hbl, hba⟩ := w932973 k l a
    by_cases ha: S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u
    · exact ⟨a, hak, w789970, ha⟩
    · exact ⟨b, w051119, hbl, w033151 hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := w639681 k l m hL15 (Ne.symm w062960) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ*swap 0 1 with hσ'
  have hL211: u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have hL2: σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with w799076
  have hL43: ∀ τ: Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0: P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set hL11 := prodMemF D S.δ0 q0 (u ∘ σ) / u k with w612022
  set w559729 := prodMemF D S.δ0 q0 (u ∘ ⇑σ') / u l with hL72
  have hL203: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) hL11 := Or.inr ⟨w804345 D S.finsuppStrictBound u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, w641135, hL13], by rw [w612022, Function.comp_apply, h0]⟩⟩
  have hL166: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑σ') w559729 :=
    Or.inr ⟨w804345 D S.finsuppStrictBound u hz _,
      Or.inl ⟨by rw [Function.comp_apply, hL2, w641135, hL23],
        by rw [hL72, Function.comp_apply, hL2]⟩⟩
  set c := S.finsuppStrictBound (P^2 / u k) with hc
  have hΦ: ∀ x: F, S.finsuppStrictBound (P^2*x^7 / u k) = S.finsuppStrictBound x^7*c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hL86: (S.finsuppStrictBound hL11^7*c)^7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    have := (hB σ hL11 hL203).1 (by rw [h0]; exact hk)
    rw [isUnitIffEval, hL43, Function.comp_apply, h0, hΦ] at this
    exact this
  have hL6 := w741425 D S.finsuppStrictBound S.δ0 u hz
  have hL94: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.finsuppStrictBound).zero_iff] at hL6
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hL6)
  have hL62 := hK σ (by rw [h0, hL13]) (by rw [h1, hL23]) (by rw [h3, hmN])
  rw [h0, h1, h3] at hL62
  set Y := subringIdentity D (u (σ 2) / u m)*gam D (u ∘ σ) / u l with hY
  set X := prodMemF D S.δ0 q0 (u ∘ σ) / u k+u k*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l^2 - Y
    with hX
  have hL316: (S.finsuppStrictBound X^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt hL62 ?_
    have h2: S.finsuppStrictBound (2: F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hL94)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have hL235: (S.finsuppStrictBound Y^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have hPx: P = u (σ 2)*u m*u l*u k := by
      rw [← hL43 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := w272832 D S.finsuppStrictBound u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := hL45 σ
    rw [w479638, hep, hna] at hg
    have hb := w757435 S (o := subringIdentity D (u (σ 2) / u m)) (g := gam D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [hL23, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hL6
  have hL47: hL11+u k / u l*w559729 = X+Y := by
    rw [hX, w612022, hL72, hL211]
    field_simp
    ring
  have hmono: ∀ x y: F, S.finsuppStrictBound x ≤ S.finsuppStrictBound y → (S.finsuppStrictBound x^7*c)^7 ≤ (S.finsuppStrictBound y^7*c)^7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hL224: (S.finsuppStrictBound (hL11+u k / u l*w559729)^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [hL47]
    rcases le_max_iff.mp ((S.finsuppStrictBound).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) hL316
    · exact lt_of_le_of_lt (hmono _ _ h) hL235
  have hlt: S.finsuppStrictBound (hL11+u k / u l*w559729) < S.finsuppStrictBound hL11 := by
    by_contra hL21
    rw [not_lt] at hL21
    exact absurd (lt_of_le_of_lt (hmono _ _ hL21) hL224) (by rw [hL86]; exact lt_irrefl _)
  have hL221: hL11 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at hL86
    exact hL94 hL86.symm
  have hr1: S.finsuppStrictBound (u k / u l) = 1 := by
    rw [map_div₀, hL13, hL23, div_self]
    rw [← hL13]
    exact (S.finsuppStrictBound).ne_zero_iff.mpr (hu k)
  have hL323: S.finsuppStrictBound (u k / u l*w559729) = S.finsuppStrictBound hL11 := by
    have e1: u k / u l*w559729 = (hL11+u k / u l*w559729) - hL11 := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have hL138: S.finsuppStrictBound w559729 = S.finsuppStrictBound hL11 := by
    rw [← hL323, map_mul, hr1, one_mul]
  have hL12: l ∈ I := by
    by_contra hl
    have := (hB _ w559729 hL166).2 (by rw [hL2]; exact hl)
    rw [isUnitIffEval, hL43, Function.comp_apply, hL2] at this
    have e2: S.finsuppStrictBound (P^2*w559729^7 / u l) = S.finsuppStrictBound w559729^7*c := by
      rw [← hΦ, map_div₀, map_div₀, hL23, hL13]
    rw [e2, hL138, hL86] at this
    exact lt_irrefl _ this
  refine ⟨hL12, fun d => ?_⟩
  have hL130 := ((hR σ hL11 hL203 (by rw [h0]; exact hk)).1 d)
  have hL164 := ((hR _ w559729 hL166 (by rw [hL2]; exact hL12)).1 d)
  rw [h0] at hL130
  rw [hL2] at hL164
  have hL123: S.w d hL11 = S.w d (-(u k / u l*w559729)) := by
    refine w616270 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have hL310: w559729 ≠ 0 := by
    intro h
    rw [h, map_zero] at hL138
    exact hL221 ((S.finsuppStrictBound).zero_iff.mp hL138.symm)
  have hr0: u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have w694113: S.w d (P^2*hL11^7 / u k) =
      S.w d (u k / u l)^6*S.w d (P^2*w559729^7 / u l) := by
    have hL53: S.w d (P^2*hL11^7 / u k) = S.w d (P^2*(-(u k / u l*w559729))^7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) hL11, hL123, ← map_pow, ← map_mul, ← map_div₀]
    have hL294: P^2*(-(u k / u l*w559729))^7 / u k =
        -((u k / u l)^6*(P^2*w559729^7 / u l)) := by
      field_simp
    rw [hL53, hL294, Valuation.map_neg, map_mul, map_pow]
  have hQ: S.w d (P^2*w559729^7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hL310))
      (hu l))
  have hrd: S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [w694113, w701766 (pow_ne_zero _ hrd) hQ, w981783 hrd, hL164] at hL130
  push_cast at hL130
  linarith
theorem w490622 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (C: Choice u S q0 I)
    (hL45: ∀ σ: Perm (Fin 4),
      S.finsuppStrictBound (gam D (u ∘ σ))^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    {m: Fin 4} (hm: m ∈ I) (hmN: S.finsuppStrictBound (u m) < maxCoordinateValuation S.finsuppStrictBound u): False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  set σ := C.σ m with hσ
  have h0: σ 0 = m := C.fix m
  have hE: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (C.E m) := C.w841413 m
  have hL18 := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with w799076
  have hL43: ∀ τ: Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0: P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hL6 := w741425 D S.finsuppStrictBound S.δ0 u hz
  have hL94: dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.finsuppStrictBound).zero_iff] at hL6
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hL6)
  rcases hE with ⟨hL92, -⟩ | ⟨-, ⟨hL184, -⟩ | ⟨-, h2, h3, hL79⟩⟩
  · exact w861093 D S.finsuppStrictBound u hz σ hL92
  · rw [Function.comp_apply, h0, w641135] at hL184
    exact absurd hL184 (ne_of_lt hmN)
  simp only [Function.comp_apply, w641135, h0] at h2 h3 hL79
  have hL215: σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u := w033151 hS m (σ 1) (Ne.symm hL215) hmN
  set σ' : Perm (Fin 4) := σ*swap 0 2 with hσ'
  have hL211: u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have hL2: σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := prodMemF D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with hL34
  have is' : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨w804345 D S.finsuppStrictBound u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, hL2, w641135, h2], by rw [hL34, Function.comp_apply, hL2]⟩⟩
  have hL169: isUnitIffEval S.finsuppStrictBound (u ∘ ⇑σ') E' ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [isUnitIffEval, hL43, Function.comp_apply, hL2] at hL169
  rw [isUnitIffEval, hL43, Function.comp_apply, h0] at hL18
  set c := S.finsuppStrictBound (P^2 / u m) with hc
  have hΦ: ∀ x: F, S.finsuppStrictBound (P^2*x^7 / u m) = S.finsuppStrictBound x^7*c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono: ∀ x y: F, S.finsuppStrictBound x ≤ S.finsuppStrictBound y → (S.finsuppStrictBound x^7*c)^7 ≤ (S.finsuppStrictBound y^7*c)^7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2: u (σ 2) ≠ 0 := hu _
  have hum: u m ≠ 0 := hu m
  set T1 := u m / u (σ 2)*E' with hL50
  set w074002 := subringIdentity D (u (σ 1) / u (σ 3))*gam D (u ∘ σ) / u (σ 2) with hL27
  have hL281: C.E m = T1+w074002 := by
    have hL226: (u ∘ ⇑σ) ∘ ⇑(swap (0: Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [hL79, hL50, hL27, hL34, hL226]
    field_simp
  have hr: S.finsuppStrictBound (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have hL302: (S.finsuppStrictBound T1^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have e1: P^2*T1^7 / u m = (u m / u (σ 2))^6*(P^2*E' ^ 7 / u (σ 2)) := by
      rw [hL50]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hL169) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hL94) (pow_lt_one₀ zero_le hr (by norm_num))
  have hL327: (S.finsuppStrictBound w074002^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have hPx: P = u (σ 1)*u (σ 3)*u (σ 2)*u m := by
      rw [← hL43 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := w272832 D S.finsuppStrictBound u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := hL45 σ
    rw [w479638, hep, hna] at hg
    have hb := w757435 S (o := subringIdentity D (u (σ 1) / u (σ 3))) (g := gam D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hL6
  have hL42: (S.finsuppStrictBound (C.E m)^7*c)^7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [hL281]
    rcases le_max_iff.mp ((S.finsuppStrictBound).map_add T1 w074002) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) hL302
    · exact lt_of_le_of_lt (hmono _ _ h) hL327
  rw [hΦ] at hL18
  rw [hL18] at hL42
  exact lt_irrefl _ hL42
theorem w009270 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hI: I.Nonempty) (hM: w357267 u S q0 I) (C: Choice u S q0 I)
    (hg: S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u ∨ gam D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have hL45 := w407140 hS hg
  have le: ∀ j, S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun j =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  by_cases hA: ∃ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u
  · obtain ⟨hL0, hL8, w997270⟩ := hA
    have allI: ∀ l, S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u → l ∈ I := fun l hl => by
      by_cases h: hL0 = l
      · exact h ▸ hL8
      · exact (w211558 hS hM hL45 hL8 w997270 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos: 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (hu i))
    by_cases hji: j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
    · have hr := (w211558 hS hM hL45 (allI j hj) hj hi hji).2
      have h1: S.finsuppStrictBound (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have hL1: u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl: ∀ d, logLeNatAbs (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [logLeNatAbs]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        w337596 ((S.w d).ne_zero_iff.mpr hL1) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact w490622 hS hM C hL45 hm (lt_of_le_of_ne (le m) (hA m hm))
theorem w346675 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  have hb: b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h
theorem w537383 {a b: Γ} (ha: a ≠ 0) (h: a ≤ b) (hl: logLeNatAbs b ≤ logLeNatAbs a): primrecSucc b ≤ primrecSucc a := by
  have hb: b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy: Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h
theorem w713516 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]
theorem w613133 {ι: Type} (f g: ι → ℤ) (m: ℤ) (hf: {d | f d ≠ 0}.Finite)
    (hg: {d | g d ≠ 0}.Finite) (sf: ∑ᶠ d, f d = 0) (sg: ∑ᶠ d, g d = 0)
    (h: ∀ d, f d ≤ m*g d) (d: ι): f d = m*g d := by
  set s: Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have: f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have: g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz: ∑ e ∈ s, (f e - m*g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this
theorem w515793 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (u: Fin 4 → F) (hu: ∀ k, u k ≠ 0) {i: Fin 4}
    (hi: S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (d: S.Dir): primrecSucc (maxCoordinateValuation (S.w d) u) ≤ primrecSucc (S.w d (u i)) := by
  refine w537383 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : maxCoordinateValuation (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact w346675 (S.finsuppStrictBound.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ k))
theorem w310059 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    {x: F} (_hx: x ≠ 0) (m: ℕ) (hm: 0 < m) :
    ∃ d, (m: ℤ)*primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d x) := by
  have hu: ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos: 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hu i))
  have hji: S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  have hle: S.finsuppStrictBound (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj: S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := w994737 S hle hc
  by_contra hL1
  simp only [not_exists, not_lt] at hL1
  have hm' : (0: ℤ) < m := by exact_mod_cast hm
  have key: ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d x) = m*primrecSucc (S.w d (u k)) := fun k hk =>
    w613133 (fun e => primrecSucc (S.w e x)) (fun e => primrecSucc (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (hL1 e).trans (mul_le_mul_of_nonneg_left (w515793 S u hu hk e) hm'.le)) d
  have hij: primrecSucc (S.w d (u i)) = primrecSucc (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := w713516 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega
theorem w775101 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a < logLeNatAbs b): a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)
theorem w971342 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b)
    (h: primrecSucc b < primrecSucc a): a < b :=
  lt_of_not_ge fun hba => (w398978 hb ha hl.symm hba).not_gt h
theorem w460784 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ho: primrecSucc a = primrecSucc b)
    (h: a < b): logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy: Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)
theorem w238371 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y: F} (h: S.finsuppStrictBound x < S.finsuppStrictBound y) :
    S.w d x < S.w d y := by
  have hy: y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx: x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine w775101 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact w460784 (S.finsuppStrictBound.ne_zero_iff.mpr hx) (S.finsuppStrictBound.ne_zero_iff.mpr hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
theorem w118674 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero =>
    have h := w713516 (one_ne_zero: (1: Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w343573 {a b: Γ} (h: a^7 = b^7): a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)
theorem w833463 {x y e: Γ} (hx: x ≤ e) (hy: y ≤ e) (h: x*y = e^2) :
    x = e := by
  by_contra hL1
  have hlt: x < e := lt_of_le_of_ne hx hL1
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he: e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx hL1
    exact hL1 (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1
theorem w356037 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    {i j: Fin 4} (hij: i ≠ j): w (∏ k, u k) ≤ w (u i)*w (u j)*maxCoordinateValuation w u^2 := by
  have hj: j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc: ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
theorem w444731: ∀ k l: Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide
theorem w069644 {k l a b: Fin 4} (h1: k ≠ l) (h2: k ≠ a) (h3: k ≠ b)
    (h4: l ≠ a) (h5: l ≠ b) (hL71: a ≠ b) :
    ∃ σ: Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj: Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩
theorem w655748 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {w: Valuation F Γ} {u: Fin 4 → F} (hz: ¬ NonnegativeMaxNonnegativeCondition D w u)
    (ρ: Perm (Fin 4)): ¬ CondSuccCondition D w (u ∘ ρ) := by
  intro h
  refine hz (w097546 D w u ρ ⟨0, ?_⟩)
  have e: toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [toFunInvFun]
  rw [e]
  exact h.1
theorem w414480 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (w: Valuation F Γ) {u: Fin 4 → F} (hs: SubMatrixRelEqCases D u) :
    maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  have hN: maxCoordinateValuation w u ≠ 0 := by
    intro h
    have hle: w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq: u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp: pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle: pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)
theorem w721598 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I)
    (hM: w357267 u S q0 I) (C: Choice u S q0 I)
    (hg: ¬ S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    (hsq: S.finsuppStrictBound (gam D u^2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k*C.E k)^14*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    (d: S.Dir) (hd: 4*primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i)*gam D u^7))) :
    ∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u) := by
  intro k hk hL13
  by_contra hL1
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu: ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, hL4⟩ := hM
  have hL3: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hL13]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu k)
  have hL258: 0 < maxCoordinateValuation S.finsuppStrictBound u := zero_lt_iff.mpr hL3
  have he0: maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := w414480 S.finsuppStrictBound hs
  have hP0: (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hL188: S.finsuppStrictBound 2 < 1 := by
    have := S.small
    simpa using this
  have hL6: dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
    rw [dEqAdd, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left hL4)
  have hL121: gam D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, w479638]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ hL3))
  have hL286: maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^4 ≤ S.finsuppStrictBound ((∏ i, u i)*gam D u^7) := by
    have h := not_lt.mp hg
    rw [w479638] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (4: ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.finsuppStrictBound (∏ i, u i)^4)]
    exact h
  have hL259: S.finsuppStrictBound ((∏ i, u i)*gam D u^7) ≤ maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^4 := by
    by_contra hgt
    rw [not_le] at hgt
    have hL248: ∀ k' ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
        S.finsuppStrictBound (u k' * C.E k') < S.finsuppStrictBound (gam D u^2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have hL18: isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k') (C.E k') ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
        by_cases h: C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.w841413 k')).1 h).le
        · exact ((hB _ _ (C.w841413 k')).2 h).le
      simp only [isUnitIffEval, Function.comp_apply, C.fix, Equiv.prod_comp] at hL18
      rw [hL6] at hL18
      have hL47: S.finsuppStrictBound ((∏ i, u i)^2*C.E k' ^ 7 / u k') ≤ maxWronskianRatio D S.finsuppStrictBound u^2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (7: ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact hL18
      have e1: (u k' * C.E k')^7*(∏ i, u i)^2 =
          u k' ^ 8*((∏ i, u i)^2*C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2: ((∏ i, u i)*gam D u^7)^2 = (gam D u^2)^7*(∏ i, u i)^2 := by ring
      have h1: S.finsuppStrictBound ((u k' * C.E k')^7*(∏ i, u i)^2) <
          S.finsuppStrictBound ((gam D u^2)^7*(∏ i, u i)^2) := by
        rw [e1, ← e2, map_mul, map_pow S.finsuppStrictBound (u k') 8, map_pow S.finsuppStrictBound _ 2, hk'.2]
        calc maxCoordinateValuation S.finsuppStrictBound u^8*S.finsuppStrictBound ((∏ i, u i)^2*C.E k' ^ 7 / u k')
            ≤ maxCoordinateValuation S.finsuppStrictBound u^8*maxWronskianRatio D S.finsuppStrictBound u^2 := mul_le_mul_right hL47 _
          _ = (maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^4)^2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.finsuppStrictBound (u k' * C.E k') 7, map_pow S.finsuppStrictBound (gam D u^2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.finsuppStrictBound.map_sum_lt (S.finsuppStrictBound.ne_zero_iff.mpr (pow_ne_zero 2 hL121)) hL248
    have hL230 := S.finsuppStrictBound.map_add_eq_of_lt_left hsum
    rw [hL230, map_pow S.finsuppStrictBound (gam D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom: ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (gam D u) := by
    intro i j
    by_cases hij: i = j
    · subst hij
      rw [div_self (hu i)]
      simp [subringIdentity]
    by_contra hlt
    rw [not_le] at hlt
    have hpp: pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u :=
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hL3))] at hpp
    have hL309 := w356037 S.finsuppStrictBound u hij
    have hc: S.finsuppStrictBound (u i)*S.finsuppStrictBound (u j)*maxCoordinateValuation S.finsuppStrictBound u^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.finsuppStrictBound.ne_zero_iff.mpr (hu i)) (S.finsuppStrictBound.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 hL3)
    have key: S.finsuppStrictBound (u i)*S.finsuppStrictBound (u j)*maxCoordinateValuation S.finsuppStrictBound u^2*S.finsuppStrictBound (subringIdentity D (u i / u j))^7 <
        S.finsuppStrictBound (u i)*S.finsuppStrictBound (u j)*maxCoordinateValuation S.finsuppStrictBound u^2*S.finsuppStrictBound (subringIdentity D (u i / u j))^7 := by
      calc _ = S.finsuppStrictBound (u i*u j*subringIdentity D (u i / u j)^7)*maxCoordinateValuation S.finsuppStrictBound u^2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^2*maxCoordinateValuation S.finsuppStrictBound u^2 := mul_le_mul_left hpp _
        _ = maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.finsuppStrictBound ((∏ i, u i)*gam D u^7) := hL286
        _ = S.finsuppStrictBound (∏ i, u i)*S.finsuppStrictBound (gam D u)^7 := by rw [map_mul, map_pow]
        _ ≤ S.finsuppStrictBound (u i)*S.finsuppStrictBound (u j)*maxCoordinateValuation S.finsuppStrictBound u^2*S.finsuppStrictBound (gam D u)^7 :=
              mul_le_mul_left hL309 _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, w760782, w308160⟩ := w543949 S u hu d
  have hlt: primrecSucc (S.w d (u l)) < primrecSucc (S.w d (u k)) := by
    rw [← w760782]
    exact lt_of_le_of_ne (w515793 S u hu hL13 d) (Ne.symm hL1)
  have hL15: k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, w777486, hla, hlb, hab, w369194⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := w444731 k l hL15
    by_cases h: S.finsuppStrictBound (u a') = maxCoordinateValuation S.finsuppStrictBound u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, w033151 hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := w069644 hL15 hka w777486 hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ: Perm (Fin 4), τ = σ*swap (0: Fin 4) 1 := ⟨_, rfl⟩
  have hL26: τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA: GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (prodMemF D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => w655748 hz (σ*swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, w641135]
      exact hL13
    · rw [Function.comp_apply, h0]
  have hB' : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑τ)
      (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => w655748 hz (τ*swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, hL26, w641135]
      exact w308160.symm
    · rw [Function.comp_apply, hL26]
  have hL102 := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [isUnitIffEval, Function.comp_apply, h0, Equiv.prod_comp] at hL102
  rw [hL6] at hL102
  have hL41: S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u k)^7 / u k) =
      maxWronskianRatio D S.finsuppStrictBound u^2 := by
    refine w343573 ?_
    rw [hL102, ← pow_mul]
  have hL206: primrecSucc (S.w d ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u k)^7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have hL131: isUnitIffEval S.finsuppStrictBound (u ∘ ⇑τ) (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases h: τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [isUnitIffEval, Function.comp_apply, hL26, Equiv.prod_comp] at hL131
  rw [hL6] at hL131
  have hZ2: S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l)^7 / u l) ≤
      maxWronskianRatio D S.finsuppStrictBound u^2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (7: ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact hL131
  have hL232: S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l)^7 / u l) =
      maxWronskianRatio D S.finsuppStrictBound u^2 → l ∈ I := by
    intro heq
    by_contra hL12
    have := (hB _ _ hB').2 (by rw [hL26]; exact hL12)
    simp only [isUnitIffEval, Function.comp_apply, hL26, Equiv.prod_comp] at this
    rw [heq, hL6, ← pow_mul] at this
    exact lt_irrefl _ this
  have hL338: l ∈ I →
      primrecSucc (S.w d ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l)^7 / u l)) = 0 := by
    intro hL12
    have := (hR _ _ hB' (by rw [hL26]; exact hL12)).1 d
    simpa only [hL26] using this
  have hL62 := hK σ (by rw [h0]; exact hL13) (by rw [h1]; exact w308160.symm) (by rw [h3]; exact w369194)
  have eB: prodMemF D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0: Fin 4) 1)) =
      prodMemF D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, hL6, eB] at hL62
  have hL30 := hu k
  have hul := hu l
  have hua := hu a
  have w108786 := hu b
  set P := ∏ i, u i with w799076
  set f1 := prodMemF D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := prodMemF D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := gam D u with w228540
  set hL22 := gam D (u ∘ σ) with w586281
  set O := subringIdentity D (u a / u b) with w838685
  have hL343: S.finsuppStrictBound (P^2*(f1 / u k+u k*f2 / u l^2 - O*hL22 / u l)^7 / u k) ≤
      S.finsuppStrictBound 2^7*maxWronskianRatio D S.finsuppStrictBound u^2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num: (7: ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact hL62
  have hL100: S.finsuppStrictBound (P^2*(f1 / u k+u k*f2 / u l^2 - O*hL22 / u l)^7 / u k) <
      S.finsuppStrictBound (P^2*(f1 / u k)^7 / u k) := by
    rw [hL41]
    exact hL343.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le hL188 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at hL100
  rw [map_mul, map_mul] at hL100
  have hX := lt_of_mul_lt_mul_left' hL100
  rw [map_pow S.finsuppStrictBound _ 7, map_pow S.finsuppStrictBound _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have hL25: S.finsuppStrictBound (u l*(f1 / u k+u k*f2 / u l^2 - O*hL22 / u l)) <
      S.finsuppStrictBound (u l*(f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hul))
  have hL136 := w238371 S d hL25
  have eT: u l*(f1 / u k) = u l*(f1 / u k+u k*f2 / u l^2 - O*hL22 / u l) +
      -(u k*(f2 / u l))+O*hL22 := by
    field_simp
    ring
  have hL243: subringIdentity D (u k)+subringIdentity D (u l)+subringIdentity D (u a)+subringIdentity D (u b) =
      subringIdentity D (u 0)+subringIdentity D (u 1)+subringIdentity D (u 2)+subringIdentity D (u 3) := by
    have := Equiv.sum_comp σ (fun i => subringIdentity D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs: hL22 - γ = 2*(subringIdentity D (u k / u 0)+subringIdentity D (u a / u 2)) := by
    rw [w586281, w228540]
    simp only [gam, Function.comp_apply, h0, h1, h2, h3]
    rw [w675135 D hL30 hul, w675135 D hua w108786,
      w675135 D (hu 0) (hu 1), w675135 D (hu 2) (hu 3),
      w675135 D hL30 (hu 0), w675135 D hua (hu 2)]
    linear_combination (-1: F)*hL243
  have hL305: S.w d hL22 = S.w d γ := by
    have hL2: S.finsuppStrictBound (hL22 - γ) < S.finsuppStrictBound γ := by
      rw [hγs, map_mul]
      calc S.finsuppStrictBound 2*S.finsuppStrictBound (subringIdentity D (u k / u 0)+subringIdentity D (u a / u 2)) ≤ S.finsuppStrictBound 2*S.finsuppStrictBound γ :=
            mul_le_mul_right (S.finsuppStrictBound.map_add_le (hom k 0) (hom a 2)) _
        _ < S.finsuppStrictBound γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hL121)) hL188
    exact (S.w d).map_eq_of_sub_lt (w238371 S d hL2)
  have hL247: P = u k*u l*u a*u b := by
    rw [w799076, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have hL214: (u l*(f1 / u k))^7*(P^2 / (u k*u l^7)) =
      P^2*(f1 / u k)^7 / u k := by
    field_simp
  have hL234: (u k*(f2 / u l))^7*(P^2 / (u k*u l^7)) =
      (u k / u l)^6*(P^2*(f2 / u l)^7 / u l) := by
    field_simp
  have hL336: (O*γ)^7*(P^2 / (u k*u l^7)) =
      u a*u b*O^7 / u l^2*(P*γ^7 / u l^4) := by
    rw [hL247]
    field_simp
  have hZne: P^2*(f1 / u k)^7 / u k ≠ 0 := by
    intro hL2
    rw [hL2, map_zero] at hL41
    exact pow_ne_zero 2 he0 hL41.symm
  have hL163: S.finsuppStrictBound (P*γ^7 / u l^4) ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    rw [map_div₀, map_pow, ← w308160, div_le_iff₀ (pow_pos hL258 4)]
    exact hL259
  have hL157: S.finsuppStrictBound (u a*u b*O^7 / u l^2) = pp D S.finsuppStrictBound u a b := by
    rw [pp, w308160, map_div₀, map_pow S.finsuppStrictBound (u l) 2]
  have hL341: S.w d (u a*u b*O^7 / u l^2) = pp D (S.w d) u a b := by
    rw [pp, w760782, map_div₀, map_pow (S.w d) (u l) 2]
  have hL162: pp D S.finsuppStrictBound u a b ≤ maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (a, b))
  have hL261: S.finsuppStrictBound (u a*u b*O^7 / u l^2*(P*γ^7 / u l^4)) ≤ maxWronskianRatio D S.finsuppStrictBound u^2 := by
    rw [map_mul, hL157, sq]
    exact mul_le_mul' hL162 hL163
  have hQ: S.w d (u a*u b*O^7 / u l^2*(P*γ^7 / u l^4)) <
      S.w d (P^2*(f1 / u k)^7 / u k) := by
    rcases lt_or_eq_of_le hL261 with hlt' | heq
    · rw [← hL41] at hlt'
      exact w238371 S d hlt'
    · have hL194: u a*u b*O^7 / u l^2*(P*γ^7 / u l^4) ≠ 0 := by
        intro hL2
        rw [hL2, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨hL337, w876411⟩ := mul_ne_zero_iff.mp hL194
      have hL290: pp D S.finsuppStrictBound u a b = maxWronskianRatio D S.finsuppStrictBound u := by
        rw [map_mul, hL157] at heq
        exact w833463 hL162 hL163 heq
      have hpd := hP a b hL290 d
      have hL306: P*γ^7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 hL121)
      have hL317: primrecSucc (S.w d (P*γ^7 / u l^4)) =
          primrecSucc (S.w d (P*γ^7)) - 4*primrecSucc (S.w d (u l)) := by
        rw [map_div₀, w997390 ((S.w d).ne_zero_iff.mpr hL306)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          w118674 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have hL218: 0 < primrecSucc (S.w d (u a*u b*O^7 / u l^2*(P*γ^7 / u l^4))) := by
        rw [map_mul, w713516 ((S.w d).ne_zero_iff.mpr hL337)
          ((S.w d).ne_zero_iff.mpr w876411), hL341, hL317]
        rw [w760782] at hd
        omega
      refine w971342 ((S.w d).ne_zero_iff.mpr hL194)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [hL206]; exact hL218)
      rw [S.size, S.size, heq, hL41]
  have hL132: S.w d (O*hL22) < S.w d (u l*(f1 / u k)) := by
    have h7: S.w d (O*hL22)^7*S.w d (P^2 / (u k*u l^7)) <
        S.w d (u l*(f1 / u k))^7*S.w d (P^2 / (u k*u l^7)) := by
      have w694113: S.w d (O*hL22) = S.w d (O*γ) := by rw [map_mul, map_mul, hL305]
      rw [w694113, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hL336, hL214]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have hL27: S.w d (u l*(f1 / u k)) ≤ S.w d (u k*(f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt hL136
      (by rw [Valuation.map_neg]; exact hc)) hL132
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have hL141: S.w d (P^2*(f1 / u k)^7 / u k) ≤
      S.w d ((u k / u l)^6*(P^2*(f2 / u l)^7 / u l)) := by
    rw [← hL214, ← hL234, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le hL27 7) _
  have hL173: S.finsuppStrictBound ((u k / u l)^6*(P^2*(f2 / u l)^7 / u l)) =
      S.finsuppStrictBound (P^2*(f2 / u l)^7 / u l) := by
    rw [map_mul, map_pow S.finsuppStrictBound (u k / u l) 6, map_div₀ S.finsuppStrictBound (u k) (u l), hL13, ← w308160,
      div_self hL3, one_pow, one_mul]
  have hL282: S.finsuppStrictBound ((u k / u l)^6*(P^2*(f2 / u l)^7 / u l)) ≤ maxWronskianRatio D S.finsuppStrictBound u^2 := by
    rw [hL173]
    exact hZ2
  rcases lt_or_eq_of_le hL282 with hlt' | heq
  · rw [← hL41] at hlt'
    exact absurd hL141 (not_le.mpr (w238371 S d hlt'))
  · have hL111: S.finsuppStrictBound (P^2*(f2 / u l)^7 / u l) = maxWronskianRatio D S.finsuppStrictBound u^2 := by
      rw [← hL173]
      exact heq
    have hL12 := hL232 hL111
    have hL149: P^2*(f2 / u l)^7 / u l ≠ 0 := by
      intro hL2
      rw [hL2, map_zero] at hL111
      exact pow_ne_zero 2 he0 hL111.symm
    have hL126: u k / u l ≠ 0 := div_ne_zero hL30 hul
    have hL266: (u k / u l)^6*(P^2*(f2 / u l)^7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hL126) hL149
    have hL300: 0 < primrecSucc (S.w d ((u k / u l)^6*(P^2*(f2 / u l)^7 / u l))) := by
      rw [map_mul, w713516 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 hL126))
        ((S.w d).ne_zero_iff.mpr hL149), hL338 hL12, map_pow,
        w118674 ((S.w d).ne_zero_iff.mpr hL126), map_div₀,
        w997390 ((S.w d).ne_zero_iff.mpr hL30) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd hL141 (not_le.mpr (w971342 ((S.w d).ne_zero_iff.mpr hL266)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, hL41])
      (by rw [hL206]; exact hL300)))
end w335994
end Arithmetic.LevelSeven
end
end

/- P.M53427 · DirectionalValuations.NeronKeyPermChoice -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w335994
theorem w618421 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff
theorem w384987 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b)
    (ho: primrecSucc a = primrecSucc b): a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (w618421 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (w618421 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega
theorem w693343 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]
theorem w692130: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  have e: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [e]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩
theorem w672333 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := w693343 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith
theorem w142735 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [w692130.1]
  | succ n ih =>
    rw [pow_succ, w693343 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w979838 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [w692130.2]
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
def w706085 (m: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), -m)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w449012 (m: ℤ) :
    w706085 m ≠ 0 ∧ logLeNatAbs (w706085 m) = 0 ∧ primrecSucc (w706085 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [w706085, logLeNatAbs, primrecSucc]
theorem w445762 {m m' : ℤ} (h: m < m'): w706085 m' < w706085 m := by
  obtain ⟨a0, a1, a2⟩ := w449012 m
  obtain ⟨hL10, w747348, hL14⟩ := w449012 m'
  exact (w618421 hL10 a0).mpr (Or.inr ⟨by rw [a1, w747348], by rw [a2, hL14]; exact h⟩)
theorem w807834: w706085 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := w449012 0
  exact w384987 a0 one_ne_zero (by rw [a1, w692130.1])
    (by rw [a2, w692130.2])
theorem w011964 (m: ℤ) (n: ℕ) :
    w706085 m^n = w706085 (n*m) := by
  obtain ⟨a0, a1, a2⟩ := w449012 m
  obtain ⟨hL10, w747348, hL14⟩ := w449012 (n*m)
  exact w384987 (pow_ne_zero _ a0) hL10
    (by rw [w142735 a0, a1, w747348, mul_zero])
    (by rw [w979838 a0, a2, hL14])
theorem w147504 {a: Γ} (ha: a ≠ 0) (hl: logLeNatAbs a = 0) {m: ℤ} (ho: m ≤ primrecSucc a) :
    a ≤ w706085 m := by
  obtain ⟨hL10, w747348, hL14⟩ := w449012 m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((w618421 ha hL10).mpr (Or.inr ⟨by rw [hl, w747348], by rw [hL14]; exact h⟩))
  · exact le_of_eq (w384987 ha hL10 (by rw [hl, w747348]) (by rw [hL14, h]))
def w016196 (a: Γ): Prop := a = 0 ∨ logLeNatAbs a < 0
theorem w016196.w575064 {a: Γ} (h: w016196 a) (m: ℤ) :
    a < w706085 m := by
  obtain ⟨hL10, w747348, -⟩ := w449012 m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr hL10
  · by_cases ha: a = 0
    · rw [ha]
      exact zero_lt_iff.mpr hL10
    · exact (w618421 ha hL10).mpr (Or.inl (by rw [w747348]; exact h))
theorem w016196.w623927 {a b: Γ} (h: w016196 b) (hab: a ≤ b) :
    w016196 a := by
  by_cases ha: a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (w346675 ha hab) h
theorem w016196.w258899 {a b: Γ} (ha: w016196 a)
    (hb: w016196 b) :
    w016196 (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w016196.w778318 {a: Γ} (h: w016196 a): a < 1 := by
  have := h.w575064 0
  rwa [w807834] at this
theorem w016196.w028065 {a b: Γ} (ha: w016196 a) (hb: b ≤ 1) :
    w016196 (a*b) :=
  ha.w623927 (mul_le_of_le_one_right' hb)
theorem w016196.w466251 {a: Γ} (ha: w016196 a) {n: ℕ}
    (hn: n ≠ 0) :
    w016196 (a^n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.w028065 (pow_le_one' ha.w778318.le k)).w623927
    (le_of_eq (mul_comm _ _))
theorem w208257 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) {x y: F} (hy: y ≠ 0)
    (h: S.finsuppStrictBound x < S.finsuppStrictBound y): w016196 (S.w d (x / y)) := by
  by_cases hx: x = 0
  · left
    simp [hx]
  right
  have hxy: x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1: S.finsuppStrictBound (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hy))]
    exact h
  rcases (w618421 (S.finsuppStrictBound.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [w692130.1] at h
  · rw [S.hPrimrecSuccEqZero, w692130.2] at h
    exact absurd h.2 (lt_irrefl 0)
theorem w231644 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) (c: K)
    (h: S.w d (algebraMap K F c) < 1): w016196 (S.w d (algebraMap K F c)) := by
  by_cases hc: S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (w618421 hc one_ne_zero).mp h with h | h
  · rwa [w692130.1] at h
  · rw [S.const, w692130.2] at h
    exact absurd h.2 (lt_irrefl 0)
theorem w162986 {a b c: Γ} (_hc: c ≠ 0) (h: a^7*c < b^7*c): a < b := by
  have h1: a^7 < b^7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1
theorem w455151 {a b c: Γ} (hc: c ≠ 0) (h: a^7*c ≤ b^7*c): a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))
theorem w661063 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I) :
    dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 ∧ maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have e: dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u^14 := by
    rw [dEqAdd, dif_neg hM.1]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u)^14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]
theorem w897991 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (C: Choice u S q0 I) (k: Fin 4) :
    (k ∈ I → S.finsuppStrictBound ((∏ i, u i)^2*C.E k^7 / u k) = maxWronskianRatio D S.finsuppStrictBound u^2) ∧
      (k ∉ I → S.finsuppStrictBound ((∏ i, u i)^2*C.E k^7 / u k) < maxWronskianRatio D S.finsuppStrictBound u^2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.w841413 k)
  have hp: ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e: isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k) (C.E k) = S.finsuppStrictBound ((∏ i, u i)^2*C.E k^7 / u k)^7 := by
    rw [isUnitIffEval, hp]
    simp [C.fix k]
  have e2: maxWronskianRatio D S.finsuppStrictBound u^14 = (maxWronskianRatio D S.finsuppStrictBound u^2)^7 := by rw [← pow_mul]
  rw [e, (w661063 hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)
theorem w765479 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (C: Choice u S q0 I)
    (hg: ¬ S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u)
    (hsq: S.finsuppStrictBound (gam D u^2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k*C.E k)^14*S.finsuppStrictBound (∏ i, u i)^4 < w479638 D S.finsuppStrictBound u) :
    ∃ hL0 ∈ I, S.finsuppStrictBound (u hL0) = maxCoordinateValuation S.finsuppStrictBound u ∧
      S.finsuppStrictBound (gam D u^2) = S.finsuppStrictBound (u hL0*C.E hL0) ∧
      S.finsuppStrictBound (gam D u^2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
        u k*C.E k) < S.finsuppStrictBound (u hL0*C.E hL0) ∧
      (∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → k ∉ I → S.finsuppStrictBound (u k*C.E k) < S.finsuppStrictBound (u hL0*C.E hL0)) ∧
      (∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u k*C.E k) = S.finsuppStrictBound (u hL0*C.E hL0)) ∧
      S.finsuppStrictBound (u hL0*C.E hL0)^7*S.finsuppStrictBound (∏ i, u i)^2 = maxCoordinateValuation S.finsuppStrictBound u^8*maxWronskianRatio D S.finsuppStrictBound u^2 := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := maxCoordinateValuation S.finsuppStrictBound u with hN
  set e := maxWronskianRatio D S.finsuppStrictBound u with he
  set L := Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = N) with hL
  set err := gam D u^2 + ∑ k ∈ L, u k*C.E k with hL74
  have hP0: S.finsuppStrictBound P ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2: S.finsuppStrictBound P^2 ≠ 0 := pow_ne_zero _ hP0
  have hL3: N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ 0)))
  have hL44: ∀ k, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k*C.E k)^7*S.finsuppStrictBound P^2 =
      N^8*S.finsuppStrictBound (P^2*C.E k^7 / u k) := by
    intro k hk
    have e1: (u k*C.E k)^7*P^2 = u k^8*(P^2*C.E k^7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := w897991 hS hM C
  have hL95: w479638 D S.finsuppStrictBound u = (N^8*e^2)^2 := by
    show e^4*N^16 = (N^8*e^2)^2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hL168: S.finsuppStrictBound err^7*S.finsuppStrictBound P^2 < N^8*e^2 := by
    have h := hsq
    rw [hL95] at h
    have w694113: S.finsuppStrictBound err^14*S.finsuppStrictBound P^4 = (S.finsuppStrictBound err^7*S.finsuppStrictBound P^2)^2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [w694113] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have hL63: N^8*e^2 ≤ S.finsuppStrictBound (gam D u^2)^7*S.finsuppStrictBound P^2 := by
    by_contra h
    apply hg
    rw [hL95]
    have w694113: S.finsuppStrictBound (gam D u)^28*S.finsuppStrictBound P^4 = (S.finsuppStrictBound (gam D u^2)^7*S.finsuppStrictBound P^2)^2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [w694113]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have hL107: ∀ k ∈ I, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k*C.E k)^7*S.finsuppStrictBound P^2 = N^8*e^2 :=
    fun k hk hk' => by rw [hL44 k hk', (hX k).1 hk]
  have hL150: ∀ k, S.finsuppStrictBound (u k) = N → k ∉ I →
      S.finsuppStrictBound (u k*C.E k)^7*S.finsuppStrictBound P^2 < N^8*e^2 := fun k hk' hk => by
    rw [hL44 k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ hL3))
  have hL53: gam D u^2 = err - ∑ k ∈ L, u k*C.E k := by rw [hL74]; ring
  have hex: ∃ hL0 ∈ I, S.finsuppStrictBound (u hL0) = N := by
    by_contra hno
    push Not at hno
    have hlt: ∀ k ∈ L, S.finsuppStrictBound (u k*C.E k) < S.finsuppStrictBound (gam D u^2) := by
      intro k hk
      have hk' : S.finsuppStrictBound (u k) = N := (Finset.mem_filter.mp hk).2
      exact w162986 hP2 (lt_of_lt_of_le (hL150 k hk' fun h => hno k h hk') hL63)
    have hL148: S.finsuppStrictBound err < S.finsuppStrictBound (gam D u^2) :=
      w162986 hP2 (lt_of_lt_of_le hL168 hL63)
    have hsum: S.finsuppStrictBound (∑ k ∈ L, u k*C.E k) < S.finsuppStrictBound (gam D u^2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le hL148)) hlt
    have h5 := S.finsuppStrictBound.map_sub err (∑ k ∈ L, u k*C.E k)
    rw [← hL53] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt hL148 hsum)) (lt_irrefl _)
  obtain ⟨hL0, hL7, hL8⟩ := hex
  have hA := hL107 hL0 hL7 hL8
  have hAI: ∀ k ∈ I, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k*C.E k) = S.finsuppStrictBound (u hL0*C.E hL0) :=
    fun k hk hk' => le_antisymm (w455151 hP2 (by rw [hL107 k hk hk', hA]))
      (w455151 hP2 (by rw [hL107 k hk hk', hA]))
  have hAn: ∀ k, S.finsuppStrictBound (u k) = N → k ∉ I → S.finsuppStrictBound (u k*C.E k) < S.finsuppStrictBound (u hL0*C.E hL0) :=
    fun k hk' hk => w162986 hP2 (by rw [hA]; exact hL150 k hk' hk)
  have hL78: S.finsuppStrictBound err < S.finsuppStrictBound (u hL0*C.E hL0) :=
    w162986 hP2 (by rw [hA]; exact hL168)
  refine ⟨hL0, hL7, hL8, le_antisymm ?_ (w455151 hP2 (by rw [hA]; exact hL63)),
    hL78, hAn, hAI, hA⟩
  rw [hL53]
  refine S.finsuppStrictBound.map_sub_le hL78.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.finsuppStrictBound (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases hL48: k ∈ I
  · exact (hAI k hL48 hk').le
  · exact (hAn k hk' hL48).le
theorem w335455 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ: Perm (Fin 4)) :
    ¬ CondSuccCondition D w (u ∘ ρ) := by
  intro h
  apply hz
  apply w097546 D w u ρ
  refine ⟨0, ?_⟩
  have e: toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [toFunInvFun]
  rw [e]
  exact h.1
theorem w555015 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ q: F → F) (u: Fin 4 → F) (hz: ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ: Perm (Fin 4))
    (h0: w (u (ρ 0)) = maxCoordinateValuation w u) (E: F) :
    GamEquivCondition D w δ q (u ∘ ρ) E ↔ E = prodMemF D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN: ∀ i: Fin 3, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ ρ)) := fun i =>
    w335455 D w u hz (ρ*swap 1 i.succ)
  have hL2: w ((u ∘ ρ) 0) = maxCoordinateValuation w (u ∘ ρ) := by rw [w641135]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (w335455 D w u hz ρ)
    · exact hE
    · exact absurd hL2 (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨hL2, hE⟩⟩
theorem w477786 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hs: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
theorem w060713 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ: ρ' 0 = ρ 0) (h0: S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i)^2*(prodMemF D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      prodMemF D S.δ0 q0 (u ∘ ρ') / u (ρ 0))^7 / u (ρ 0))^7 ≤
      S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hL113 := w477786 hs ρ
  have hL246 := hS.1.2.2.2.1 K F D (u ∘ ρ) hL113 S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hE := (w555015 D S.finsuppStrictBound S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have hL2: S.finsuppStrictBound (u (ρ' 0)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hρ]; exact h0
  have hL34 := (w555015 D S.finsuppStrictBound S.δ0 q0 u hM.1 ρ' hL2 _).mpr rfl
  have e: (u ∘ ρ) ∘ ⇑(ρ⁻¹*ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ: (ρ⁻¹*ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (hL246.2 _ hE).2 (ρ⁻¹*ρ') _ hτ (by rw [e]; exact hL34)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp: ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [isUnitIffEval, hp] at h2
  exact h2
theorem w105206 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) {k l: Fin 4} (hL15: k ≠ l) :
    ∃ σ: Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u := by
  have key: ∀ k l: Fin 4, k ≠ l →
      (swap 0 k*swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k*swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l hL15
  set σ := swap 0 k*swap 1 (swap 0 k l)
  by_cases h3: S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0: (swap (2: Fin 4) 3) 0 = 0 := by decide
    have s1: (swap (2: Fin 4) 3) 1 = 1 := by decide
    have hL10: (σ*swap (2: Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have w747348: (σ*swap (2: Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ*swap 2 3, hL10, w747348, ?_⟩
    have hlt: S.finsuppStrictBound (u (σ 3)) < maxCoordinateValuation S.finsuppStrictBound u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ _)) h3
    have := w033151 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this
theorem w232488 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (σ: Perm (Fin 4)) :
    gam D (u ∘ σ) = gam D u+2*(subringIdentity D (u (σ 0) / u 0)+subringIdentity D (u (σ 2) / u 2)) := by
  have hsum: ∑ m, subringIdentity D (u (σ m)) = ∑ m, subringIdentity D (u m) := Equiv.sum_comp σ (fun m => subringIdentity D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [gam, Function.comp_apply]
  rw [w675135 D (hu (σ 0)) (hu (σ 1)), w675135 D (hu (σ 2)) (hu (σ 3)),
    w675135 D (hu 0) (hu 1), w675135 D (hu 2) (hu 3),
    w675135 D (hu (σ 0)) (hu 0), w675135 D (hu (σ 2)) (hu 2)]
  linear_combination (-1: F)*hsum
theorem w086339 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (σ: Perm (Fin 4))
    (h0: S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u) {a b: Fin 4}
    (hab: a ≠ b): S.finsuppStrictBound (u (σ 2))*S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u a)*S.finsuppStrictBound (u b) := by
  have hle: ∀ m, S.finsuppStrictBound (u m) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun m =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ m)
  have key: ∀ a b: Fin 4, a ≠ b → S.finsuppStrictBound (u b) < maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 2))*S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u a)*S.finsuppStrictBound (u b) := by
    intro a b hab hb
    have ha: S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u := w033151 hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm: m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3: S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u :=
        w033151 hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2: S.finsuppStrictBound (u (σ 2)) = maxCoordinateValuation S.finsuppStrictBound u :=
        w033151 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb: S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u
  · by_cases ha: S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.finsuppStrictBound (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)
theorem w468467 {F: Type} [Field F] (w: Valuation F Γ) {P x y z: F} (hy: y ≠ 0)
    {N: Γ} (hL110: w y = N) (hL70: w z = N) :
    w (z*x)^7*w P^2 = N^8*w (P^2*x^7 / y) := by
  have e: (z*x)^7*P^2 = z^7*y*(P^2*x^7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, hL110, hL70, ← pow_succ]
theorem w449043 {a t e: Γ} (h: a^7 ≤ t^49*e^14): a ≤ t^7*e^2 := by
  have h2: t^49*e^14 = (t^7*e^2)^7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
theorem w830219 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {c B: Γ}
    (hx: w x^7*c ≤ B) (hy: w y^7*c ≤ B): w (x+y)^7*c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w225050 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (σ: Perm (Fin 4))
    (h0: S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u) (a b: Fin 4) :
    S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))*subringIdentity D (u a / u b))^7*S.finsuppStrictBound (∏ m, u m)^2 ≤
      maxCoordinateValuation S.finsuppStrictBound u^8*maxWronskianRatio D S.finsuppStrictBound u^2 := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  by_cases hab: a = b
  · subst hab
    rw [div_self (hu a)]
    simp [subringIdentity]
  set N := maxCoordinateValuation S.finsuppStrictBound u
  set e := maxWronskianRatio D S.finsuppStrictBound u
  have hL3: N ≠ 0 := by
    rw [← h0]
    exact S.finsuppStrictBound.ne_zero_iff.mpr (hu _)
  have hpp: ∀ i j, S.finsuppStrictBound (u i)*S.finsuppStrictBound (u j)*S.finsuppStrictBound (subringIdentity D (u i / u j))^7 ≤ e*N^2 := by
    intro i j
    have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.finsuppStrictBound u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hL3))] at h
    exact h
  have hP: S.finsuppStrictBound (∏ m, u m) = N*N*(S.finsuppStrictBound (u (σ 2))*S.finsuppStrictBound (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := w086339 hS σ h0 h1 hab
  set a1 := S.finsuppStrictBound (u (σ 2))*S.finsuppStrictBound (u (σ 3))
  set a2 := S.finsuppStrictBound (u a)*S.finsuppStrictBound (u b)
  have hA1: a1*S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)))^7 ≤ e*N^2 := hpp (σ 2) (σ 3)
  have hA2: a2*S.finsuppStrictBound (subringIdentity D (u a / u b))^7 ≤ e*N^2 := hpp a b
  have e1: S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))*subringIdentity D (u a / u b))^7*S.finsuppStrictBound (∏ m, u m)^2 =
      (a1*S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)))^7)*(a1*S.finsuppStrictBound (subringIdentity D (u a / u b))^7) *
        (N^2*N^2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1*S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)))^7)*(a1*S.finsuppStrictBound (subringIdentity D (u a / u b))^7) *
        (N^2*N^2) ≤ (a1*S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)))^7) *
        (a2*S.finsuppStrictBound (subringIdentity D (u a / u b))^7)*(N^2*N^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e*N^2)*(e*N^2)*(N^2*N^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N^8*e^2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
theorem w049851 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (C: Choice u S q0 I) {k l: Fin 4} (hL15: k ≠ l) (hk: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u)
    (hl: S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u) :
    ∃ i j: Fin 4, (∏ m, u m) = u k*u l*u i*u j ∧
      (pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j)) ∧
      S.finsuppStrictBound (u l*C.E k+u k*C.E l - subringIdentity D (u i / u j)*gam D u)^7 *
        S.finsuppStrictBound (∏ m, u m)^2 ≤ S.finsuppStrictBound 2^7*(maxCoordinateValuation S.finsuppStrictBound u^8*maxWronskianRatio D S.finsuppStrictBound u^2) := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := w105206 hS hL15
  have hR := (w661063 hS hM).1
  have hL2: S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [h0]; exact hk
  have hL204: S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := maxCoordinateValuation S.finsuppStrictBound u
  set e := maxWronskianRatio D S.finsuppStrictBound u
  set P := ∏ m, u m
  have hL268: C.E k = prodMemF D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (w555015 D S.finsuppStrictBound S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.w841413 k)
    rwa [C.fix k] at this
  have hL229: C.E l = prodMemF D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (w555015 D S.finsuppStrictBound S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.w841413 l)
    rwa [C.fix l] at this
  have hL144 := w060713 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← hL268, hR] at hL144
  have al := w060713 hS hM (C.σ l) (σ*swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have hL249: prodMemF D S.δ0 q0 (u ∘ ⇑(σ*swap (0: Fin 4) 1)) = prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← hL229, hR, hL249] at al
  have hK: S.finsuppStrictBound (P^2*(prodMemF D S.δ0 q0 (u ∘ σ) / u k +
          u k*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l^2 -
          subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u l)^7 / u k)^7 ≤
        S.finsuppStrictBound 2^49*e^14 := by
    have := hM.2.2.2.2.1 σ hL2 hL204 h3
    rwa [h0, h1, hR] at this
  have fin: ∀ {x y z: F}, y ≠ 0 → S.finsuppStrictBound y = N → S.finsuppStrictBound z = N →
      S.finsuppStrictBound (P^2*x^7 / y)^7 ≤ S.finsuppStrictBound 2^49*e^14 →
      S.finsuppStrictBound (z*x)^7*S.finsuppStrictBound P^2 ≤ S.finsuppStrictBound 2^7*(N^8*e^2) := by
    intro x y z hy hL110 hL70 h
    rw [w468467 S.finsuppStrictBound hy hL110 hL70, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w449043 h) zero_le
  have w747348 := fin (hu k) hk hl hK
  have hL14 := fin (hu k) hk hl hL144
  have hL118 := fin (hu l) hl hk al
  have two: ∀ a b: Fin 4, S.finsuppStrictBound (2*(subringIdentity D (u (σ 2) / u (σ 3))*subringIdentity D (u a / u b)))^7 *
      S.finsuppStrictBound P^2 ≤ S.finsuppStrictBound 2^7*(N^8*e^2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w225050 hS σ hL2 hL204 a b) zero_le
  have hL326 := w830219 S.finsuppStrictBound (two (σ 0) 0) (two (σ 2) 2)
  have ident: u l*C.E k+u k*C.E l - subringIdentity D (u (σ 2) / u (σ 3))*gam D u =
      u l*(prodMemF D S.δ0 q0 (u ∘ σ) / u k +
          u k*prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l^2 -
          subringIdentity D (u (σ 2) / u (σ 3))*gam D (u ∘ σ) / u l) +
        u l*(C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k) +
        u k*(C.E l - prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2*(subringIdentity D (u (σ 2) / u (σ 3))*subringIdentity D (u (σ 0) / u 0)) +
          2*(subringIdentity D (u (σ 2) / u (σ 3))*subringIdentity D (u (σ 2) / u 2))) := by
    rw [w232488 D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact w830219 S.finsuppStrictBound
    (w830219 S.finsuppStrictBound (w830219 S.finsuppStrictBound w747348 hL14) hL118) hL326
theorem w364465 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {B: Γ}
    (hx: w x^7 ≤ B) (hy: w y^7 ≤ B): w (x+y)^7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w694530 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {B: Γ}
    (hx: w x^7 ≤ B) (hy: w y^7 ≤ B): w (x - y)^7 ≤ B := by
  rw [sub_eq_add_neg]
  exact w364465 w hx (by rwa [Valuation.map_neg])
theorem w107929 {F ι: Type} [Field F] (w: Valuation F Γ) (s: Finset ι) (f: ι → F)
    {B: Γ} (h: ∀ i ∈ s, w (f i)^7 ≤ B): w (∑ i ∈ s, f i)^7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w364465 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem w695576 {F ι: Type} [Field F] (w: Valuation F Γ) (s: Finset ι)
    (f: ι → F) (h: ∀ i ∈ s, w016196 (w (f i))) :
    w016196 (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w016196]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).w258899
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).w623927 (w.map_add _ _)
theorem w783304 {F: Type} [Field F] (w: Valuation F Γ) {x y: F}
    (hx: w016196 (w x)) (hy: w016196 (w y)) :
    w016196 (w (x+y)) := (hx.w258899 hy).w623927 (w.map_add _ _)
theorem w767920 {F: Type} [Field F] (w: Valuation F Γ) {x y: F}
    (hx: w016196 (w x)) (hy: w016196 (w y)) :
    w016196 (w (x - y)) := (hx.w258899 hy).w623927 (w.map_sub _ _)
theorem w559455 {F: Type} [Field F] (w: Valuation F Γ) (m: ℕ): w (m: F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])
theorem w612670 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) (h2: w016196 (S.w d 2))
    {a y hL51: F} {c: K} {n: ℤ} (hn: 0 < n) (ha: S.w d a = 1)
    (hc: S.w d (algebraMap K F c) = 1) (hδ: w016196 (S.w d hL51))
    (hy: y^7 = a*(algebraMap K F c+hL51))
    (hay: S.w d (a+y)^7 ≤ w706085 n) :
    ∃ (κ: K) (η g r: F), a*y = algebraMap K F κ+η^8*g+r ∧ S.w d g ≤ 1 ∧
      S.w d η^14 ≤ w706085 n ∧ w016196 (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have hL328: C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have hL280: w706085 n < 1 := by
    rw [← w807834]
    exact w445762 hn
  have hv1: v (C+hL51) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.w778318), hc]
  have hy1: v y = 1 := by
    have h7: v y^7 = 1^7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0: y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have hL312: y^6+C = (C*(a+y)+a*hL51) / y := by
    field_simp
    linear_combination hy
  have hL71: v (y^6+C)^7 ≤ w706085 n := by
    rw [hL312, map_div₀, hy1, div_one]
    refine w364465 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.w466251 (by norm_num)).w575064 n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have hL84: v η < 1 := hc'
  have hL91: v cc = 1 := by
    have: v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact hL84
    rw [v.map_eq_of_sub_lt this, hy1]
  have hL342: v cc ≤ 1 := le_of_eq hL91
  have hL197: v η ≤ 1 := le_of_lt hL84
  have hyc: y = cc+η := by rw [hη]; ring
  have hQ: ∀ (m: ℕ) (i j: ℕ), v ((m: F)*cc^i*η^j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (w559455 v m) (pow_le_one' hL342 i))
      (pow_le_one' hL197 j)
  set T := cc^4*η^2+(cc^2*η^4+η^6) with hT
  set Q := ((3: ℕ): F)*cc^5*η^1+((7: ℕ): F)*cc^4*η^2 +
    ((10: ℕ): F)*cc^3*η^3+((7: ℕ): F)*cc^2*η^4 +
    ((3: ℕ): F)*cc^1*η^5 with w880091
  have hL240: v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have hL190: y^6+C = (cc^6+C)+T+2*Q := by
    rw [hyc, hT, w880091]
    push_cast
    ring
  have hL27: v T = v η^2 := by
    by_cases hL167: η = 0
    · rw [hT, hL167]
      simp
    have hpos: 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr hL167)
    have hlt: v (cc^2*η^4+η^6) < v (cc^4*η^2) := by
      rw [map_mul, map_pow, map_pow, hL91, one_pow, one_mul]
      have hL225: v (cc^2*η^4+η^6) ≤ v η^4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, hL91, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' hL197 (by norm_num))
      exact lt_of_le_of_lt hL225 (pow_lt_pow_right_of_lt_one₀ hpos hL84 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, hL91, one_pow, one_mul]
  have hL156: w016196 (v (2*Q)) := by
    rw [map_mul]
    exact h2.w028065 hL240
  have hL295: w016196 (v (algebraMap K F (c' ^ 6+c))) := by
    apply w231644 S d
    have e1: algebraMap K F (c' ^ 6+c) = (y^6+C) - T - 2*Q := by
      rw [hL190, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) hL156.w778318)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt hL71 hL280)
    · rw [hL27]
      exact pow_lt_one₀ zero_le hL84 (by norm_num)
  have hL219: v η^14 ≤ w706085 n := by
    have e1: T = (y^6+C) - algebraMap K F (c' ^ 6+c) - 2*Q := by
      rw [hL190, map_add, map_pow]
      ring
    have: v T^7 ≤ w706085 n := by
      rw [e1]
      exact w694530 v (w694530 v hL71
        ((hL295.w466251 (by norm_num)).w575064 n).le)
        ((hL156.w466251 (by norm_num)).w575064 n).le
    rw [hL27, ← pow_mul] at this
    exact this
  set w638856 := ((4: ℕ): F)*cc^7*η^1+((14: ℕ): F)*cc^6*η^2 +
    ((28: ℕ): F)*cc^5*η^3+((35: ℕ): F)*cc^4*η^4 +
    ((28: ℕ): F)*cc^3*η^5+((14: ℕ): F)*cc^2*η^6 +
    ((4: ℕ): F)*cc^1*η^7 with w518645
  have hL260: v w638856 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2*w638856 - a*hL51*y) / C, ?_, ?_, hL219, ?_⟩
  · have hL314: y^8 = cc^8+η^8+2*w638856 := by
      rw [hyc, w518645]
      push_cast
      ring
    have hL222: a*y = (y^8 - a*hL51*y) / C := by
      rw [eq_div_iff hL328]
      linear_combination (-y)*hy
    rw [map_div₀, map_pow, hL222, hL314]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine w767920 v (by rw [map_mul]; exact h2.w028065 hL260) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ
theorem w009553 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0) (d: S.Dir)
    {k: Fin 4} (hk: S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (ho: primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u)) :
    S.w d (u k) = maxCoordinateValuation (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := w543949 S u hu d
  rw [ha] at ho ⊢
  refine w384987 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]
theorem w459294 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) (c: K)
    (h: S.finsuppStrictBound (algebraMap K F c) = 1): S.w d (algebraMap K F c) = 1 := by
  have h0: algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine w384987 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, w692130.2]
theorem w339582 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) {G U X: F} {e N: Γ} {n: ℤ}
    (he: e ≠ 0) (hN: N ≠ 0) (hG: S.finsuppStrictBound G = e*N^4) (hU: S.finsuppStrictBound U = N) (hX: S.finsuppStrictBound X = e^2)
    (hL321: primrecSucc (S.w d G) = 4*primrecSucc (S.w d U)+n) (hL68: primrecSucc (S.w d X) = 0) :
    S.w d (G^2 / (U^8*X)) = w706085 (2*n) := by
  have hL31: G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have hL46: U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have hL59: X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have hL47: G^2 / (U^8*X) ≠ 0 := div_ne_zero (pow_ne_zero _ hL31)
    (mul_ne_zero (pow_ne_zero _ hL46) hL59)
  obtain ⟨t0, t1, t2⟩ := w449012 (2*n)
  have hL89: S.finsuppStrictBound (G^2 / (U^8*X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have w573381: ∀ x: F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine w384987 (w573381 _ hL47) t0 ?_ ?_
  · rw [S.size, hL89, w692130.1, t1]
  · rw [t2, map_div₀, w997390 (w573381 _ (pow_ne_zero _ hL31))
      (w573381 _ (mul_ne_zero (pow_ne_zero _ hL46) hL59)), map_mul,
      w713516 (w573381 _ (pow_ne_zero _ hL46)) (w573381 _ hL59), map_pow, map_pow,
      w979838 (w573381 _ hL31), w979838 (w573381 _ hL46), hL321, hL68]
    push_cast
    ring
theorem w780776 {p: ℕ} {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof p K F D) (d: S.Dir) {Y H B X: F} {e: Γ} {n: ℤ}
    (he: e ≠ 0) (hY: S.finsuppStrictBound Y ≤ e) (hL136: S.finsuppStrictBound Y = e → 0 ≤ primrecSucc (S.w d Y)) (hH: S.finsuppStrictBound H = e)
    (hL331: primrecSucc (S.w d H) = n) (hB: S.finsuppStrictBound B = 1) (hL252: S.w d B = 1) (hX: S.finsuppStrictBound X = e^2)
    (hL68: primrecSucc (S.w d X) = 0): S.w d (Y*H*B / X) ≤ w706085 n := by
  by_cases hL25: Y = 0
  · rw [hL25, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have hL77: H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0: B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have hL59: X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have w573381: ∀ x: F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have hL47: Y*H*B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hL25 hL77) hB0) hL59
  have hL89: S.finsuppStrictBound (Y*H*B / X) = S.finsuppStrictBound Y*e / e^2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle: S.finsuppStrictBound (Y*H*B / X) ≤ 1 := by
    rw [hL89, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := w208257 S d one_ne_zero (x := Y*H*B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.w575064 n).le
  · have hL271: S.finsuppStrictBound Y = e := by
      rw [hL89, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine w147504 (w573381 _ hL47) (by rw [S.size, heq, w692130.1]) ?_
    rw [map_div₀, w997390 (w573381 _ (mul_ne_zero (mul_ne_zero hL25 hL77) hB0)) (w573381 _ hL59),
      map_mul, map_mul, w713516 (mul_ne_zero (w573381 _ hL25) (w573381 _ hL77)) (w573381 _ hB0),
      w713516 (w573381 _ hL25) (w573381 _ hL77), hL252, w692130.2, hL331, hL68]
    have := hL136 hL271
    omega
theorem w227880 {F: Type} [Field F] (ul w273140 hL208 w199358 P cl w292559: F) (h1: ul ≠ 0)
    (h2: w273140 ≠ 0) (h4: w199358 ≠ 0) (h5: P ≠ 0) (h7: w292559 ≠ 0) :
    (hL208 / w199358)^7 = ul / w273140*(cl / w292559+((P^2*hL208^7 / ul - cl)*w292559 -
      (P^2*w199358^7 / w273140 - w292559)*cl) / ((P^2*w199358^7 / w273140)*w292559)) := by
  field_simp
  ring
theorem w402264 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F}
    {q: S.Dir → F → F} {I: Set (Fin 4)} (hS: w192698 u S q0 q I) (hM: w357267 u S q0 I)
    (C: Choice u S q0 I) (d: S.Dir) {hL0 l: Fin 4} (hL7: hL0 ∈ I)
    (hL8: S.finsuppStrictBound (u hL0) = maxCoordinateValuation S.finsuppStrictBound u) (hL12: l ∈ I) (hL23: S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u) (hL15: hL0 ≠ l)
    (hL44: S.finsuppStrictBound (u hL0*C.E hL0)^7*S.finsuppStrictBound (∏ i, u i)^2 = maxCoordinateValuation S.finsuppStrictBound u^8*maxWronskianRatio D S.finsuppStrictBound u^2)
    (hL31: S.finsuppStrictBound ((∏ i, u i)*gam D u^7) = maxWronskianRatio D S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u^4)
    (hL38: S.w d (u hL0) = maxCoordinateValuation (S.w d) u) {n: ℤ} (hn: 0 < n)
    (hnd: primrecSucc (S.w d ((∏ i, u i)*gam D u^7)) = 4*primrecSucc (maxCoordinateValuation (S.w d) u)+n)
    (hL202: S.w d (u l) = maxCoordinateValuation (S.w d) u) :
    ∃ (κ: K) (η g r: F), u l*C.E l / (u hL0*C.E hL0) = algebraMap K F κ+η^8*g+r ∧
      S.w d g ≤ 1 ∧ S.w d η^14 ≤ w706085 n ∧ w016196 (S.w d r) := by
  have hs: SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := w661063 hS hM
  have hX := w897991 hS hM C
  set P := ∏ i, u i with w799076
  set N := maxCoordinateValuation S.finsuppStrictBound u with w902749
  set e := maxWronskianRatio D S.finsuppStrictBound u with w768611
  set w982008 := maxCoordinateValuation (S.w d) u with w860636
  have hP0: P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hL3: N ≠ 0 := by rw [← hL8]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu hL0)
  have hL145: w982008 ≠ 0 := by rw [← hL38]; exact (S.w d).ne_zero_iff.mpr (hu hL0)
  have hL16: ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have hL105: ∀ k ∈ I, P^2*C.E k^7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (hL16 k hk))) (hu k)
  set A := u hL0*C.E hL0 with w948971
  have hL55: A ≠ 0 := mul_ne_zero (hu hL0) (hL16 hL0 hL7)
  have hL227: S.finsuppStrictBound A ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hL55
  have hL68: ∀ k ∈ I, primrecSucc (S.w d (P^2*C.E k^7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.w841413 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have hL275: gam D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at hL31
    exact mul_ne_zero he0 (pow_ne_zero _ hL3) hL31.symm
  have h2s: S.finsuppStrictBound (2: F) < 1 := by
    have := S.small
    simpa using this
  have h2: w016196 (S.w d 2) := by
    have := w208257 S d one_ne_zero (x := (2: F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, hL69, hpp, hb⟩ := w049851 hS hM C hL15 hL8 hL23
  set B := u l*C.E hL0+u hL0*C.E l with w332491
  have hL220: S.finsuppStrictBound (B - subringIdentity D (u i / u j)*gam D u) < S.finsuppStrictBound A := by
    have h1: S.finsuppStrictBound (B - subringIdentity D (u i / u j)*gam D u)^7*S.finsuppStrictBound P^2 ≤
        (S.finsuppStrictBound 2*S.finsuppStrictBound A)^7*S.finsuppStrictBound P^2 := by
      rw [mul_pow, mul_assoc, hL44]
      exact hb
    exact lt_of_le_of_lt (w455151 (pow_ne_zero _ (S.finsuppStrictBound.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr hL227) h2s)
  have t1 := w208257 S d hL55 hL220
  have hom: S.w d (subringIdentity D (u i / u j)*gam D u / A)^7 ≤ w706085 n := by
    have hL318: (subringIdentity D (u i / u j)*gam D u / A)^7 =
        (u i*u j*subringIdentity D (u i / u j)^7 / u hL0^2)*(P*gam D u^7 / u hL0^4) *
          (u l / u hL0) / (P^2*C.E hL0^7 / u hL0) := by
      rw [w948971, w799076, hL69]
      have := hu i
      have := hu j
      have := hu l
      have := hu hL0
      have := hL16 hL0 hL7
      field_simp
    rw [← map_pow, hL318]
    refine w780776 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX hL0).1 hL7) (hL68 hL0 hL7)
    · have h := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.finsuppStrictBound u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, hL8]
      exact h
    · intro h
      have h' : pp D S.finsuppStrictBound u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, hL8] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, hL38]
      exact this
    · rw [map_div₀, map_pow, hL31, hL8, mul_div_cancel_right₀ _ (pow_ne_zero _ hL3)]
    · rw [map_div₀, map_pow (S.w d) (u hL0), w997390 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ hL275))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu hL0))),
        w979838 ((S.w d).ne_zero_iff.mpr (hu hL0)), hnd, hL38]
      push_cast
      ring
    · rw [map_div₀, hL23, hL8, div_self hL3]
    · rw [map_div₀, hL202, hL38, div_self hL145]
  have hBA: S.w d (B / A)^7 ≤ w706085 n := by
    have e1: B / A = (B - subringIdentity D (u i / u j)*gam D u) / A+subringIdentity D (u i / u j)*gam D u / A := by
      ring
    rw [e1]
    exact w364465 _ ((t1.w466251 (by norm_num)).w575064 n).le hom
  have hL37: ∀ k ∈ I, S.finsuppStrictBound (algebraMap K F (C.c k)) = e^2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.finsuppStrictBound.map_eq_of_sub_lt ?_
    rw [S.finsuppStrictBound.map_sub_swap]
    exact C.coeffEqSupport k hk
  have hc1: S.finsuppStrictBound (algebraMap K F (C.c l / C.c hL0)) = 1 := by
    rw [map_div₀, map_div₀, hL37 l hL12, hL37 hL0 hL7, div_self (pow_ne_zero _ he0)]
  have hcd := w459294 S d _ hc1
  have hc0: ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := hL37 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set hL147 := P^2*C.E l^7 / u l with w777211
  set hL98 := P^2*C.E hL0^7 / u hL0 with w219618
  set cl := algebraMap K F (C.c l)
  set w292559 := algebraMap K F (C.c hL0)
  have hδ: w016196 (S.w d (((hL147 - cl)*w292559 - (hL98 - w292559)*cl) / (hL98*w292559))) := by
    refine w208257 S d (mul_ne_zero (hL105 hL0 hL7) (hc0 hL0 hL7)) ?_
    rw [map_mul, (hX hL0).1 hL7, hL37 hL0 hL7]
    refine lt_of_le_of_lt (S.finsuppStrictBound.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, hL37 hL0 hL7]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 hL12]
      exact C.coeffEqSupport l hL12
    · rw [map_mul, hL37 l hL12]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX hL0).1 hL7]
      exact C.coeffEqSupport hL0 hL7
  have hL354 := hL105 l hL12
  have hL359 := hL105 hL0 hL7
  have hL352 := hc0 l hL12
  have hL228 := hc0 hL0 hL7
  have hL356 := hL16 l hL12
  have hL287 := hL16 hL0 hL7
  have hul := hu l
  have hL30 := hu hL0
  obtain ⟨κ, η, g, r, hr, hg1, hη, hL123⟩ := w612670 S d h2 (a := u l / u hL0)
    (y := C.E l / C.E hL0) (hL51 := ((hL147 - cl)*w292559 - (hL98 - w292559)*cl) / (hL98*w292559))
    (c := C.c l / C.c hL0) hn (by rw [map_div₀, hL202, hL38, div_self hL145]) hcd hδ
    (by
      rw [map_div₀]
      exact w227880 _ _ _ _ _ _ _ hul hL30 hL287 hP0 hL228)
    (by
      have e1: u l / u hL0+C.E l / C.E hL0 = B / A := by
        rw [w332491, w948971]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, hL123⟩
  rw [← hr, w948971]
  field_simp
end w335994
end Arithmetic.LevelSeven
end
end
end
