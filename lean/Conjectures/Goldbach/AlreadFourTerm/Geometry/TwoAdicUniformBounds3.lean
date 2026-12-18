import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Geometry.TwoAdicUniformBounds2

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
theorem w039084 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have h1: subringIdentity D (g / h*h) = subringIdentity D (g / h)+subringIdentity D h :=
    w177998 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring
theorem w476355 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (subringIdentity D (g / h)) = w (subringIdentity D (h / g)) := by
  rw [w039084 D hg hh, w039084 D hh hg, ← Valuation.map_neg, neg_sub]
theorem w341272 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {a b c: F} (ha: a ≠ 0) (hb: b ≠ 0)
    (hc: c ≠ 0): w (subringIdentity D (a / c)) ≤ max (w (subringIdentity D (a / b))) (w (subringIdentity D (b / c))) := by
  have e: subringIdentity D (a / c) = subringIdentity D (a / b)+subringIdentity D (b / c) := by
    rw [w039084 D ha hc, w039084 D ha hb, w039084 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _
theorem w355367 {a b c: Γ} (hc: c ≠ 0) (h: c*a ≤ c*b): a ≤ b := by
  have h' : c⁻¹*(c*a) ≤ c⁻¹*(c*b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'
theorem w989040 {a b c: Γ} (hc: c ≠ 0) (h: a < b): c*a < c*b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (w355367 hc e.le |>.antisymm (w355367 hc e.ge))
theorem w459990 {a b: Γ} (h: a < b) (n: ℕ): a^(n+1) < b^(n+1) := by
  have hb: b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a^(n+1+1) = a^(n+1)*a := pow_succ _ _
      _ ≤ b^(n+1)*a := by gcongr
      _ < b^(n+1)*b := w989040 (pow_ne_zero _ hb) h
      _ = b^(n+1+1) := (pow_succ _ _).symm
theorem w163525 {a b: Γ} (h: a^7 ≤ b^7): a ≤ b :=
  not_lt.1 fun hc => not_le.2 (w459990 hc 6) h
theorem w845544 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4): Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow, w476355 D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]
theorem w368871 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    (i: Fin 4): Arithmetic.LevelSeven.pp D w u i i = 0 := by
  unfold Arithmetic.LevelSeven.pp subringIdentity
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp
theorem w897403 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    {i j: Fin 4} (h: ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    Arithmetic.LevelSeven.pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [w368871 D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [w845544 D w hu]; exact le_max_left _ _)
    | (rw [w845544 D w hu]; exact le_max_right _ _)
theorem w364908 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {i k i' k' : Fin 4}
    (hi: w (u i) ≤ w (u i')) (hk: w (u k) ≤ w (u k'))
    (ho: w (subringIdentity D (u i / u k)) ≤ w (subringIdentity D (u i' / u k'))) :
    Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i' k' := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr
theorem w425816 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {i j k: Fin 4}
    (h: w (subringIdentity D (u i / u k)) ≤ w (subringIdentity D (u i / u j))) :
    Arithmetic.LevelSeven.pp D w u i k*w (u j) ≤ maxCoordinateValuation w u*Arithmetic.LevelSeven.pp D w u i j := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk: w (u k) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i)*w (u k)*w (subringIdentity D (u i / u k))^7*w (u j)
      = w (u k)*(w (u i)*w (u j)*w (subringIdentity D (u i / u k))^7) := by ac_rfl
    _ ≤ maxCoordinateValuation w u*(w (u i)*w (u j)*w (subringIdentity D (u i / u j))^7) := by gcongr
theorem w733049 {x p e s M a: Γ} (h1: x*a ≤ M*p) (h2: p < s^2*e)
    (h3: s*M ≤ a) (h4: s ≤ 1) (ha: a ≠ 0): x < e := by
  by_contra hx
  push Not at hx
  have he: e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae: a*e ≤ M*p := by
    rw [mul_comm a e]
    exact (by gcongr: e*a ≤ x*a).trans h1
  have hM: M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key: M*(s^2*e) ≤ M*p :=
    calc M*(s^2*e) = (s*M)*(s*e) := by rw [pow_two]; ac_rfl
      _ ≤ a*(1*e) := by gcongr
      _ ≤ M*p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (w355367 hM key)
theorem w338248 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {u: Fin 4 → F} (hu: ∀ i, u i ≠ 0)
    {i i0 k hL10: Fin 4} {s: Γ}
    (hpi: Arithmetic.LevelSeven.pp D w u i i0 < s^2*Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hpk: Arithmetic.LevelSeven.pp D w u k hL10 < s^2*Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hia: w (u i) ≤ w (u i0)) (hL184: w (u k) ≤ w (u hL10))
    (hsa: s*maxCoordinateValuation w u ≤ w (u i0)) (hL37: s*maxCoordinateValuation w u ≤ w (u hL10)) (hs1: s ≤ 1) :
    Arithmetic.LevelSeven.pp D w u i k < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
      Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i0 hL10 := by
  have t1 := w341272 D w (hu i) (hu i0) (hu k)
  have t2 := w341272 D w (hu i0) (hu hL10) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (w733049 (w425816 D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (w364908 D w u hia hL184 h2)
    · left
      rw [w845544 D w hu i k]
      have h3: w (subringIdentity D (u k / u i)) ≤ w (subringIdentity D (u k / u hL10)) := by
        rw [w476355 D w (hu k) (hu i), w476355 D w (hu k) (hu hL10)]
        exact h2
      exact w733049 (w425816 D w u h3) hpk hL37 hs1
        ((Valuation.ne_zero_iff w).2 (hu hL10))
theorem w137445 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) {j w271445: Fin 4} {s L: Γ}
    (hj: w (u j) = w (u w271445)) (hc: w (u w271445) ≠ 0) (hs: s*maxCoordinateValuation w u ≤ w (u w271445)) (hs1: s ≤ 1)
    (hlt: Arithmetic.LevelSeven.pp D w u w271445 j < s^2*(s*L^7)): w (subringIdentity D (u w271445 / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM: maxCoordinateValuation w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ w271445)).trans
      h.le) zero_le)
  have hpp: s^2*w (subringIdentity D (u w271445 / u j))^7 ≤ Arithmetic.LevelSeven.pp D w u w271445 j := by
    unfold Arithmetic.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s^2*w (subringIdentity D (u w271445 / u j))^7*maxCoordinateValuation w u^2
        = (s*maxCoordinateValuation w u)*(s*maxCoordinateValuation w u)*w (subringIdentity D (u w271445 / u j))^7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u w271445)*w (u w271445)*w (subringIdentity D (u w271445 / u j))^7 := by gcongr
  have h7: s^2*(s*L^7) ≤ s^2*w (subringIdentity D (u w271445 / u j))^7 := by
    gcongr
    calc s*L^7 ≤ 1*L^7 := by gcongr
      _ = L^7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)
theorem w476662 (a b L: Γ) :
    a*b*L^7 / max a b^2 = min a b / max a b*L^7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b*max a b*L^7 = (min a b / max a b*max a b)*(max a b*L^7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b*L^7*max a b^2 := by rw [pow_two]; ac_rfl
theorem w315268 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∃ i0: Fin 4, (i0 = 0 ∨ i0 = 1) ∧ w859662 w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h: w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [w859662, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [w859662, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
theorem w615643 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∃ hL10: Fin 4, (hL10 = 2 ∨ hL10 = 3) ∧ w859662 w u 3 = u hL10 ∧ w (u 2) ≤ w (u hL10) ∧
      w (u 3) ≤ w (u hL10) := by
  by_cases h: w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [w859662, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [w859662, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
theorem w693916: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u →
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    w (lam D (w859662 w u)) ≠ 0 ∧
    (∀ i k: Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (subringIdentity D (u i / u k)) = w (lam D (w859662 w u))) ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w u = smallerPairValuationRatio w u*w (lam D (w859662 w u))^7 ∧
    Arithmetic.LevelSeven.dEqAdd D w δ u ≤ smallerPairValuationRatio w u^28*w (lam D (w859662 w u))^98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hL176 hL175 hL73 hnn
  obtain ⟨hL48, hL103, w828013⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hL176 hL175 hL73 hnn
  have hL0 := hu.ne
  obtain ⟨i0, hL116, hs1, hL180, hA1⟩ := w315268 w u
  obtain ⟨hL10, hL171, hL54, hL58, w789047⟩ := w615643 w u
  have hL8: lam D (w859662 w u) = subringIdentity D (u i0 / u hL10) := by
    show subringIdentity D (w859662 w u 1 / w859662 w u 3) = _
    rw [hs1, hL54]
  rw [hL8]
  have ha0: w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 i0)
  have hL70: w (u hL10) ≠ 0 := (Valuation.ne_zero_iff w).2 (hL0 hL10)
  have hL283: max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le hL180 hA1) (by rcases hL116 with h | h <;> rw [h] <;> simp)
  have hL267: max (w (u 2)) (w (u 3)) = w (u hL10) :=
    le_antisymm (max_le hL58 w789047) (by rcases hL171 with h | h <;> rw [h] <;> simp)
  have hM: maxCoordinateValuation w u = max (w (u i0)) (w (u hL10)) := by
    rw [← hL283, ← hL267]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have hL196: maxCoordinateValuation w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hL11: smallerPairValuationRatio w u = min (w (u i0)) (w (u hL10)) / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [hL283, hL267]
  have hL440: min (w (u i0)) (w (u hL10)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u hL10)) with h | h <;> rw [h] <;> assumption
  have hsa: smallerPairValuationRatio w u*maxCoordinateValuation w u ≤ w (u i0) := by
    rw [hL11, div_mul_cancel₀ _ hL196]; exact min_le_left _ _
  have hL37: smallerPairValuationRatio w u*maxCoordinateValuation w u ≤ w (u hL10) := by
    rw [hL11, div_mul_cancel₀ _ hL196]; exact min_le_right _ _
  have hL38: smallerPairValuationRatio w u ≤ 1 := by
    rw [hL11, div_le_iff₀ (zero_lt_iff.2 hL196), one_mul, hM]; exact min_le_max
  have hsne: smallerPairValuationRatio w u ≠ 0 := by rw [hL11]; exact div_ne_zero hL440 hL196
  have hL339: ∀ i k, w (u i) = w (u i0) → w (u k) = w (u hL10) →
      Arithmetic.LevelSeven.pp D w u i k = smallerPairValuationRatio w u*w (subringIdentity D (u i / u k))^7 := by
    intro i k hi hk
    unfold Arithmetic.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [hL11, hM]
    exact w476662 _ _ _
  have hL263: ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have hL259: ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u hL10) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have hL318: ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      Arithmetic.LevelSeven.pp D w u i k < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
        Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i0 hL10 := fun i k hi hk =>
    w338248 D w hL0
      (lt_of_le_of_lt (w897403 D w hL0 (Or.inl ⟨hi, hL116⟩)) hL48)
      (lt_of_le_of_lt (w897403 D w hL0 (Or.inr ⟨hk, hL171⟩)) hL48)
      (hL263 i hi) (hL259 k hk) hsa hL37 hL38
  have hL281: ∀ j: Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have hL57: ∀ c: Fin 4 × Fin 4, Arithmetic.LevelSeven.pp D w u c.1 c.2 < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
      Arithmetic.LevelSeven.pp D w u c.1 c.2 ≤ Arithmetic.LevelSeven.pp D w u i0 hL10 := by
    rintro ⟨i, k⟩
    rcases hL281 i with hi | hi <;> rcases hL281 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (w897403 D w hL0 (Or.inl ⟨hi, hk⟩)) hnn)
    · exact hL318 i k hi hk
    · rw [w845544 D w hL0]; exact hL318 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (w897403 D w hL0 (Or.inr ⟨hi, hk⟩)) hnn)
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w u = Arithmetic.LevelSeven.pp D w u i0 hL10 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      have hc' : Arithmetic.LevelSeven.maxWronskianRatio D w u = Arithmetic.LevelSeven.pp D w u c.1 c.2 := hc
      rcases hL57 c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, hL10))
  have hL93: Arithmetic.LevelSeven.maxWronskianRatio D w u = smallerPairValuationRatio w u*w (subringIdentity D (u i0 / u hL10))^7 := by
    rw [hep]; exact hL339 i0 hL10 rfl rfl
  have hL: w (subringIdentity D (u i0 / u hL10)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at hL93
    rw [hL93] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, hL93, ?_⟩
  · intro i k hi hk h0 h1 h2' hL39
    have hia: w (u i) = w (u i0) :=
      le_antisymm (hL263 i hi) (by rcases hL116 with h | h <;> rw [h] <;> assumption)
    have hL184: w (u k) = w (u hL10) :=
      le_antisymm (hL259 k hk) (by rcases hL171 with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply w163525
      apply w355367 hsne
      rw [← hL339 i k hia hL184, ← hL93]
      exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx: w (subringIdentity D (u i0 / u i)) < w (subringIdentity D (u i0 / u hL10)) := by
        apply w137445 D w u hia ha0 hsa hL38
        rw [← hL93]
        exact lt_of_le_of_lt (w897403 D w hL0 (Or.inl ⟨hL116, hi⟩)) hL48
      have hy: w (subringIdentity D (u hL10 / u k)) < w (subringIdentity D (u i0 / u hL10)) := by
        apply w137445 D w u hL184 hL70 hL37 hL38
        rw [← hL93]
        exact lt_of_le_of_lt (w897403 D w hL0 (Or.inr ⟨hL171, hk⟩)) hL48
      have t1 := w341272 D w (hL0 i0) (hL0 i) (hL0 hL10)
      have t2 := w341272 D w (hL0 i) (hL0 k) (hL0 hL10)
      rw [w476355 D w (hL0 k) (hL0 hL10)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≤ (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^14 := by
      by_cases hN: Arithmetic.LevelSeven.CondSuccCondition D w u
      · obtain ⟨hR, hjs, -, -⟩ := w828013 hN
        rw [hR]
        calc (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^6*Arithmetic.LevelSeven.maxNonnegative D w δ u^8
            ≤ (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^6*(smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^8 := by
              gcongr
          _ = (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^14 := by rw [← pow_add]
      · exact ((hL103 hN).2).le
    rw [hL93] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]
theorem w428605 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) {a b: F} {s N L: Γ}
    (hab: w a = w b) (hs1: s ≤ 1) (hL37: s ≤ w b / N)
    (h: w (a*b*subringIdentity D (a / b)^7) / N^2 < s^2*(s*L^7)) :
    w (subringIdentity D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e: w (a*b*subringIdentity D (a / b)^7) / N^2 = (w b / N)^2*w (subringIdentity D (a / b))^7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1: s^2*(s*L^7) ≤ (w b / N)^2*L^7 :=
    mul_le_mul' (pow_le_pow_left' hL37 2) (mul_le_of_le_one_left' hs1)
  have h2: (w b / N)^2*L^7 ≤ (w b / N)^2*w (subringIdentity D (a / b))^7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)
theorem w121359 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) {a b: F} (ha: a ≠ 0) (hb: b ≠ 0)
    {X: Γ} (hX: X ≠ 0) (ht: S.finsuppStrictBound a = S.finsuppStrictBound b → S.finsuppStrictBound (subringIdentity D (a / b)) < X) :
    S.finsuppStrictBound (subringIdentity D ((if S.finsuppStrictBound b < S.finsuppStrictBound a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0: (0: Γ) < X := zero_lt_iff.2 hX
  have hL173: ∀ g: F, g ≠ 0 → S.finsuppStrictBound (subringIdentity D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [subringIdentity, h0]
  by_cases h1: S.finsuppStrictBound b < S.finsuppStrictBound a
  · rw [if_pos h1, if_pos (w217165.w484377 S d h1)]
    exact hL173 a ha
  · rw [if_neg h1]
    by_cases h2: S.w d b < S.w d a
    · rw [if_pos h2]
      have hab: S.finsuppStrictBound a = S.finsuppStrictBound b :=
        le_antisymm (not_lt.1 h1) (w008768 S d h2.le)
      have e: subringIdentity D (b / a) = -subringIdentity D (a / b) := by
        rw [w217165.w860598 hb ha, w217165.w860598 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact hL173 b hb
theorem w034625 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) (h0: u 0 ≠ 0) :
    smallerPairValuationRatio w u ≤ 1 ∧ smallerPairValuationRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u ∧
      smallerPairValuationRatio w u ≤ max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u := by
  have hN: maxCoordinateValuation w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ maxCoordinateValuation w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1: smallerPairValuationRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u :=
    w217165.w699676 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, w217165.w699676 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u ≤ maxCoordinateValuation w u / maxCoordinateValuation w u := by
        apply w217165.w699676
        rw [w217165.w842862]
        exact le_max_left _ _
    _ = 1 := div_self hN
theorem w152473 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} (S: DualNumberInProof 2 K F D) (d: S.Dir) (u: Fin 4 → F) (hL0: ∀ i, u i ≠ 0)
    (hL: S.finsuppStrictBound (lam D (w859662 S.finsuppStrictBound u)) ≠ 0)
    (hL2: S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) → S.finsuppStrictBound (subringIdentity D (u 0 / u 1)) < S.finsuppStrictBound (lam D (w859662 S.finsuppStrictBound u)))
    (h23: S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) → S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) < S.finsuppStrictBound (lam D (w859662 S.finsuppStrictBound u))) :
    S.w d (lam D (w859662 S.finsuppStrictBound u)) = S.w d (lam D (w859662 (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := w217165.w196783 S.finsuppStrictBound u
  obtain ⟨-, w747348, -, hL94⟩ := w217165.w196783 (S.w d) u
  have s1 := w121359 S d (hL0 0) (hL0 1) hL hL2
  have hL313 := w121359 S d (hL0 2) (hL0 3) hL h23
  rw [← a1, ← w747348] at s1
  rw [← a3, ← hL94] at hL313
  have nz := w217165.w071637 S.finsuppStrictBound u hL0
  have hL188 := w217165.w071637 (S.w d) u hL0
  have key: lam D (w859662 (S.w d) u) = lam D (w859662 S.finsuppStrictBound u) -
      (subringIdentity D (w859662 S.finsuppStrictBound u 1 / w859662 (S.w d) u 1) - subringIdentity D (w859662 S.finsuppStrictBound u 3 / w859662 (S.w d) u 3)) := by
    simp only [lam]
    rw [w217165.w860598 (hL188 1) (hL188 3),
      w217165.w860598 (nz 1) (nz 3),
      w217165.w860598 (nz 1) (hL188 1),
      w217165.w860598 (nz 3) (hL188 3)]
    ring
  have hE := w217165.w484377 S d (Valuation.map_sub_lt _ s1 hL313)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]
theorem w475684 {F: Type} [Field F] {w w' : Valuation F Γ} {T: Set F}
    (hT: ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b: F} (hb: b ≠ 0) (hm: a / b ∈ T)
    (h: w a ≤ w b): w' a ≤ w' b := by
  have h1: w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2
theorem w777117: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u)) = (C.S y).w d (lam D (w859662 ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (w859662 (C.S y').finsuppStrictBound u)) := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hz
  have hL0 := hL1.ne
  have hL77 := hG.1.2.2.2.2.2
  have first: ∀ y d, (C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u)) =
      (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, hL17⟩, hL30⟩ := w217165.w415805 hG hQ K F D u hL1 hL3 B hB C y
    have hL73 := (hL30 q0 hL17).1
    have hL15: (C.S y).finsuppStrictBound 2 < 1 := w217165.w139478 (C.S y)
    have hnn := (hz y).1
    have hT := (hL77 K F D u hL1 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hL15 (C.S y).subgroupEquivIdentity hL17 hL73 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      w693916 hG K F D u hL1 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hL15 (C.S y).subgroupEquivIdentity hL17 hL73 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, hL37⟩ := w034625 (C.S y).finsuppStrictBound u (hL0 0)
    apply w152473 (C.S y) d u hL0 hL
    · intro ht
      refine w428605 D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine w428605 D _ ht hs1 (hL37.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have hL327: ∀ y (d: (C.S y).Dir) (i k: Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (subringIdentity D (u i / u k)) = (C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u)) ∧
        (C.S y).w d (subringIdentity D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have hL15: (C.S y).w d 2 < 1 := by
      rw [w217165.w555615]
      exact w217165.w139478 _
    obtain ⟨hL, hom, -, -⟩ := w693916 hG K F D u hL1 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hL15 ((C.S y).ap d) (C.frob y d)
      (w217165.w819069 hG hQ K F D u hL1 hL3 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, w872162, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem: ∀ i j: Fin 4, u j / u i ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u := fun i j =>
    w434295 (w823056 (w692094 (w505528 D _ u j j j).2.1)
      (w692094 (w505528 D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (hL0 j) (hL0 i))
  have tr: ∀ i j: Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    w475684 (fun g hg => (hE g hg).2.2) (hL0 i) (mem i j) h
  have go: ∀ i k: Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (w859662 (C.S y').finsuppStrictBound u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := hL327 y d i k hi hk h0 h1 h2 h3
    refine ⟨subringIdentity D (u i / u k), w434295
      (w692094 (w505528 D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (hL327 y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with hL2 | hL2 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) hL2 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) hL2 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl hL2 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl hL2 le_rfl h23
def w414941 {F: Type} [Field F] (N: ℕ) (L: List F) (g: F): Prop :=
  ∃ e: Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i^e i
theorem w871173 {F: Type} [Field F] {N: ℕ} {L: List F} {g: F}
    (h: w414941 N L g): g ∈ univImage N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩
theorem w888967 {F: Type} [Field F] {a b: ℕ} {L: List F} {g: F} (hab: a ≤ b)
    (h: w414941 a L g): w414941 b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩
theorem w565538 {F: Type} [Field F] {L: List F} {x: F} (hx: x ∈ L) (h0: x ≠ 0) :
    w414941 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h: i = n
    · subst h; simp
    · simp [h]
  · by_cases h: i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp
theorem w220975 {F: Type} [Field F] {a b: ℕ} {L: List F} {g h: F}
    (hg: w414941 a L g) (hh: w414941 b L h): w414941 (a+b) L (g*h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e+f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0: L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]
theorem w037521 {F: Type} [Field F] {a: ℕ} {L: List F} {g: F}
    (hg: w414941 a L g): w414941 a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]
theorem w749102 {F: Type} [Field F] {a b: ℕ} {L: List F} {g h: F}
    (hg: w414941 a L g) (hh: w414941 b L h): w414941 (a+b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact w220975 hg (w037521 hh)
theorem w976821 {F: Type} [Field F] {a: ℕ} {L: List F} {g: F}
    (hg: w414941 a L g) (n: ℕ): w414941 (n*a) L (g^n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w220975 ih hg
theorem w543145 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (i: Fin 4): u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
theorem w175319 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F) (i j: Fin 4): subringIdentity D (u i / u j) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)
theorem w262048 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (u: Fin 4 → F): nonnegativeMaxNonnegative D δ u ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩
theorem w925671: primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w217165.w165922]
  simp
theorem w461629 {x: Γ} (hx: logLeNatAbs x = 0) (h: x ≤ 1): 0 ≤ primrecSucc x := by
  by_cases h0: x = 0
  · rw [h0]; simp [primrecSucc]
  unfold logLeNatAbs at hx
  unfold primrecSucc
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith
theorem w028924 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b :=
  (w217165.w576051 ha hb).2
theorem w317750 {a: Γ} (ha: a ≠ 0): primrecSucc a⁻¹ = -primrecSucc a := by
  have h := w028924 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w925671] at h
  linarith
theorem w319878 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, w028924 ha (inv_ne_zero hb), w317750 hb]
  ring
theorem w311758 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => rw [pow_zero, w925671]; simp
  | succ n ih =>
    rw [pow_succ, w028924 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w467638 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} {B: Set F} (hB: Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (S: DualNumberInProof 2 K F D)
    (hL509: F → F) (d: S.Dir) (h: SubalgebraBaseCondition S hL509 B d) (w' : Valuation F Γ) :
    0 ≤ primrecSucc (S.w d (lam D (w859662 w' u))) := by
  obtain ⟨R, hR, hL331⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, w859662 w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, w859662 w' u 3 = u i := ⟨_, rfl⟩
  have hl: lam D (w859662 w' u) = D (u a / u b)*(u b / u a) := by
    rw [show lam D (w859662 w' u) = D (w859662 w' u 1 / w859662 w' u 3) / (w859662 w' u 1 / w859662 w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem: ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU: u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have hL462: lam D (w859662 w' u) ∈ R := by rw [hl]; exact R.mul_mem (hL331 _ hU).1 hU'
  exact (hL331 _ hL462).2.2.2
theorem w636549 (hG: placeMax) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} (hL1: Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hL3: w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w: Valuation F Γ} {δ q: F → F}
    (h2: w 2 < 1) (hap: IsHomogeneousSubalgebraCondition 2 w δ) (hfr: BoundMaxOfFnData w δ q) (hL30: SubmoduleCondition D w δ q u)
    (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (hL83: primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) = 0)
    (v: Valuation F Γ) (w573381: PlaceImpl K v) (ht: ∃ t, primrecSucc (v t) = 1)
    (hD: ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hT: ∀ g ∈ univImageUniv D δ q u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ primrecSucc (w (lam D (w859662 w u))) := by
  have hL0 := hL1.ne
  have hQ: ∀ {N: ℕ} {g: F}, w414941 N (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ univImageUniv D δ q u := fun h hN => w871173 (w888967 hN h)
  have hL45: ∀ i, w414941 1 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ: Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) (u i) :=
    fun i => w565538 (List.mem_append_left _ (w543145 D δ u i)) (hL0 i)
  have hL257: ∀ i j, u i / u j ∈ univImageUniv D δ q u := fun i j =>
    hQ (w749102 (hL45 i) (hL45 j)) (by norm_num)
  have hL373: ∀ {x: F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have hL107: ∀ {x: F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, w859662 w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, w859662 w u 3 = u i := ⟨_, rfl⟩
  have hL8: lam D (w859662 w u) = subringIdentity D (u a / u b) := by
    rw [show lam D (w859662 w u) = subringIdentity D (w859662 w u 1 / w859662 w u 3) from rfl, ha, hb]
  obtain ⟨hL256, -, hep, -⟩ := w693916 hG K F D u hL1 w δ q h2 hap hfr hL30 hnn
  rw [hL8] at hL256 hep ⊢
  have hL497: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0 := (hG.1.2.1 K F D u hL1 w δ q h2 hap hfr).1
  have hL77 := hG.1.2.2.2.2.2 K F D u hL1 w δ q h2 hap hfr hL30 hnn
  have hnA: maxCoordinateValuation w u = max (w (u a)) (w (u b)) := by
    rw [w217165.w842862, ← w217165.w027096 w u,
      ← w217165.w221712 w u, ha, hb]
  have hL11: smallerPairValuationRatio w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold smallerPairValuationRatio
    rw [hnA, ← w217165.w027096 w u, ← w217165.w221712 w u,
      ha, hb]
  obtain ⟨k, l, hL492, w039883, w750617⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      smallerPairValuationRatio w u = w (u k / u l) ∧ maxCoordinateValuation w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [hL11, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [hL11, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have hL390: ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw: w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hL0 l)), ← w750617]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (hL257 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (hL0 l))] at hv1
  have hL453: maxCoordinateValuation v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => hL390 i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have hL425: primrecSucc (smallerPairValuationRatio w u) = primrecSucc (v (u k)) - primrecSucc (v (u l)) := by
    rw [w039883, (hT _ (hL257 k l)).1, map_div₀, w319878 (hL107 (hL0 k)) (hL107 (hL0 l))]
  have hL169: primrecSucc (smallerPairValuationRatio w u) = 0 ∨ 7 ≤ primrecSucc (smallerPairValuationRatio w u) := by
    have h := hL3 v w573381 (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [hL425, ← hL453]
    exact h
  have hL51: u a / u b ≠ 0 := div_ne_zero (hL0 a) (hL0 b)
  have hL214: subringIdentity D (u a / u b) ≠ 0 := fun h => hL256 (by rw [h, map_zero])
  have hL234: D (u a / u b) ≠ 0 := fun h => hL214 (by simp [subringIdentity, h])
  have hL457: subringIdentity D (u a / u b) ∈ univImageUniv D δ q u :=
    hQ (w565538 (List.mem_append_left _ (w175319 D δ u a b)) hL214)
      (by norm_num)
  have hL532: primrecSucc (w (subringIdentity D (u a / u b))) = primrecSucc (v (D (u a / u b))) - primrecSucc (v (u a / u b)) := by
    rw [(hT _ hL457).1, show subringIdentity D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      w319878 (hL107 hL234) (hL107 hL51)]
  have hvU: primrecSucc (v (u a / u b)) = primrecSucc (v (u a)) - primrecSucc (v (u b)) := by
    rw [map_div₀, w319878 (hL107 (hL0 a)) (hL107 (hL0 b))]
  have hL148: smallerPairValuationRatio w u ≠ 0 := by rw [w039883]; exact hL373 (div_ne_zero (hL0 k) (hL0 l))
  have hL192: w (subringIdentity D (u a / u b)) ≠ 0 := hL256
  set P := smallerPairValuationRatio w u*(smallerPairValuationRatio w u*w (subringIdentity D (u a / u b))^7) with hP
  have hL262: smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u = P := by rw [hep]
  have hP0: P ≠ 0 := mul_ne_zero hL148 (mul_ne_zero hL148 (pow_ne_zero _ hL192))
  have hL529: primrecSucc P = 2*primrecSucc (smallerPairValuationRatio w u)+7*primrecSucc (w (subringIdentity D (u a / u b))) := by
    rw [hP, w028924 hL148 (mul_ne_zero hL148 (pow_ne_zero _ hL192)),
      w028924 hL148 (pow_ne_zero _ hL192), w311758 hL192]
    push_cast
    ring
  have hL258: primrecSucc P ≤ 0 := by
    by_cases hN: CondSuccCondition D w u
    · obtain ⟨hR, hjs, -, -⟩ := hL77.2.2 hN
      rw [hL262] at hR hjs
      have hL505: Arithmetic.LevelSeven.maxNonnegative D w δ u =
          w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u l^3) := by
        unfold Arithmetic.LevelSeven.maxNonnegative
        rw [if_pos hN, w750617, map_mul w _ (u l^3), map_pow w (u l)]
      rw [hL505] at hR hjs
      have hL64: w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u l^3) ≠ 0 := by
        intro h0
        apply hL497
        rw [hR, h0]
        simp
      have hL140: nonnegativeMaxNonnegative D δ u ≠ 0 := by
        intro h0
        apply hL64
        simp [h0]
      have hL473: w414941 14 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
          (Finset.univ: Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
          ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u l^3) := by
        rw [Fin.prod_univ_four]
        exact w220975 (w220975 (w220975 (w220975
          (w220975 (hL45 0) (hL45 1)) (hL45 2)) (hL45 3))
          (w976821 (w565538 (List.mem_append_left _ (w262048 D δ u))
            hL140) 7)) (w976821 (hL45 l) 3)
      have hL524: w414941 11 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
          (Finset.univ: Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
          (u k / u l*(u k / u l*subringIdentity D (u a / u b)^7)) :=
        w220975 (w749102 (hL45 k) (hL45 l)) (w220975
          (w749102 (hL45 k) (hL45 l)) (w976821 (w565538
            (List.mem_append_left _ (w175319 D δ u a b)) hL214) 7))
      have hwP: w (u k / u l*(u k / u l*subringIdentity D (u a / u b)^7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← w039883]
      have gg := hQ (w749102 hL473 hL524) (by norm_num)
      have hlt: w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u l^3 /
          (u k / u l*(u k / u l*subringIdentity D (u a / u b)^7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have hL72 := w461629 (w573381.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, w319878 hL64 hP0] at hL72
      have hL536: primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) =
          6*primrecSucc P+8*primrecSucc (w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7*u l^3)) := by
        rw [hR, w028924 (pow_ne_zero _ hP0) (pow_ne_zero _ hL64),
          w311758 hP0, w311758 hL64]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := hL77.2.1 hN
      rw [hL262] at hR
      rw [hR, w311758 hP0] at hL83
      omega
  have hL526 := (hD _ hL234).2
  have hL533: primrecSucc (smallerPairValuationRatio w u) = 0 := by omega
  have hab: primrecSucc (v (u a)) = primrecSucc (v (u b)) := by
    rcases hL492 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ hL234).1 (by omega)
  omega
theorem w619963: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (lam D (w859662 (C.S y).finsuppStrictBound u))) := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, w573381, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact w467638 hB (C.S y) (C.q y d) d hf (C.S y).finsuppStrictBound
  · rw [(w777117 hG hQ K F D u hL1 hL3 B hB C hz).1 y d]
    have hL83: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u hL1 hL3 B hB C).1.2 y).1 d
    have hL15: (C.S y).w d 2 < 1 := by
      rw [w217165.w793764]
      exact w217165.w139478 (C.S y)
    exact w636549 hG hL1 hL3 hL15 ((C.S y).ap d) (C.frob y d)
      (w217165.w819069 hG hQ K F D u hL1 hL3 B hB C y d).1 ((hz y).2 d) hL83
      v w573381 ht hD hT
theorem w513993 {α: Type} (f: α → ℤ) (hfin: {d | f d ≠ 0}.Finite)
    (h0: ∀ d, 0 ≤ f d) (hs: ∑ᶠ d, f d = 0) (d: α): f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega
theorem w650780 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    (g: C.V → F)
    (hL49: ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y: C.V) (d: (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he: C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len: ℝ, 0 < len ∧ logLeNatAbs ((C.S y').finsuppStrictBound (g y')) =
      logLeNatAbs ((C.S y).finsuppStrictBound (g y)) - len*(primrecSucc ((C.S y).w d (g y)): ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := hL49 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have hL66 := (hl h hT).2.1
  simp only at hL66
  rw [h1, h2, (C.S y').size, (C.S y).size] at hL66
  exact ⟨len, hlen, hL66⟩
theorem w100816 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    (g: C.V → F)
    (hL102: ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (hL49: ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y: C.V) (hy: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y))) (d: (C.S y).Dir) :
    0 ≤ primrecSucc ((C.S y).w d (g y)) := by
  by_cases he: ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := w650780 C g hL49 y d y' d' he
    have hz := hy y'
    have hpos: (0: ℝ) ≤ len*(primrecSucc ((C.S y).w d (g y)): ℝ) := by linarith
    have: (0: ℝ) ≤ (primrecSucc ((C.S y).w d (g y)): ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact hL102 y d he
theorem w239847 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T)
    (g: C.V → F)
    (hL102: ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (hL49: ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y: C.V) (hy: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y))) :
    (∀ d, primrecSucc ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      logLeNatAbs ((C.S y').finsuppStrictBound (g y')) = logLeNatAbs ((C.S y).finsuppStrictBound (g y)) := by
  have h0: ∀ d, primrecSucc ((C.S y).w d (g y)) = 0 := fun d =>
    w513993 (fun d => primrecSucc ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (w100816 C g hL102 hL49 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := w650780 C g hL49 y d y' d' he
  rw [hl, h0 d]
  simp
theorem w603218 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {B: Set F} {T: (F → F) → (F → F) → Set F} (C: ValuationEvalCondition D B T) (g: C.V → F)
    (hg: ∀ y, g y ≠ 0)
    (hL102: ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (hL49: ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, logLeNatAbs ((C.S y).finsuppStrictBound (g y)) = logLeNatAbs ((C.S C.root).finsuppStrictBound (g C.root)) ∧
      ∀ d, primrecSucc ((C.S y).w d (g y)) = 0 := by
  haveI: Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨hL56, w895458⟩ := Finite.exists_max (fun z => logLeNatAbs ((C.S z).finsuppStrictBound (g z)))
  have w424931: ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (logLeNatAbs ((C.S a).finsuppStrictBound (g a)) = logLeNatAbs ((C.S hL56).finsuppStrictBound (g hL56)) ↔
        logLeNatAbs ((C.S b).finsuppStrictBound (g b)) = logLeNatAbs ((C.S hL56).finsuppStrictBound (g hL56))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S a).finsuppStrictBound (g a)) := fun z => ha ▸ w895458 z
      rw [(w239847 C g hL102 hL49 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S b).finsuppStrictBound (g b)) := fun z => hb ▸ w895458 z
      rw [(w239847 C g hL102 hL49 b hmax).2 d' a d (C.symm _ _ he), hb]
  have hL298: ∀ x, (logLeNatAbs ((C.S C.root).finsuppStrictBound (g C.root)) = logLeNatAbs ((C.S hL56).finsuppStrictBound (g hL56)) ↔
      logLeNatAbs ((C.S x).finsuppStrictBound (g x)) = logLeNatAbs ((C.S hL56).finsuppStrictBound (g hL56))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (w424931 _ _ hbc)
  have hr := (hL298 hL56).mpr rfl
  intro y
  have hy := (hL298 y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax: ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y)) := fun z => hy ▸ w895458 z
  exact (w239847 C g hL102 hL49 y hmax).1
theorem w347360 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    logLeNatAbs (a*b) = logLeNatAbs a+logLeNatAbs b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [logLeNatAbs]
  rfl
theorem w292240 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) :
    primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl
theorem w038531 {a: Γ} (ha: a ≠ 0) (n: ℕ): logLeNatAbs (a^n) = n*logLeNatAbs a := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih =>
    rw [pow_succ, w347360 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w303432 {a: Γ} (ha: a ≠ 0) (n: ℕ): primrecSucc (a^n) = n*primrecSucc a := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih =>
    rw [pow_succ, w292240 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w023325 {X L: Γ} (hX: X ≠ 0) (hL: L ≠ 0) (hL68: primrecSucc X = 0)
    (hL12: primrecSucc L = 0): ∃ Θ: Γ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ X = Θ^28*L^98 ∧
      ∀ M: Γ, M ≠ 0 → primrecSucc M = 0 → X ≤ M^28*L^98 → Θ ≤ M := by
  set Θ: Γ := ((Multiplicative.ofAdd (toLex (((logLeNatAbs X - 98*logLeNatAbs L) / 28: ℝ), (0: ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)): Γ) with w064149
  have hΘ: Θ ≠ 0 := WithZero.coe_ne_zero
  have hL277: logLeNatAbs Θ = (logLeNatAbs X - 98*logLeNatAbs L) / 28 := by simp [w064149, logLeNatAbs]
  have hL4: primrecSucc Θ = 0 := by simp [w064149, primrecSucc]
  have hP: ∀ M: Γ, M ≠ 0 → M^28*L^98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl: ∀ M: Γ, M ≠ 0 → logLeNatAbs (M^28*L^98) = 28*logLeNatAbs M+98*logLeNatAbs L := fun M hM => by
    rw [w347360 (pow_ne_zero _ hM) (pow_ne_zero _ hL), w038531 hM,
      w038531 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, hL4, ?_, fun M hM hL76 w540962 => ?_⟩
  · refine w461213 _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, hL277]; ring
    · rw [w292240 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), w303432 hΘ,
        w303432 hL, hL4, hL12, hL68]
      simp
  · apply TwoAdicBounds.w901823 hΘ hM hL4 hL76
    have h := TwoAdicBounds.w591046 hX w540962
    rw [hPl M hM] at h
    rw [hL277]
    linarith
theorem w787389: placeMax → w200138 → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (w859662 (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (w859662 ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ ≤ (C.S C.root).finsuppStrictBound 2 ∧
      ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ^28*L^98 := by
  intro hG hQ K F _ _ _ _ _ D u hL1 hL3 B hB C hx hz L hL hL9 hL33
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u hL1 hL3 B hB C
  obtain ⟨X, w221785⟩ := hQ'.1.1
  have hBA := w217165.w076096 hG hQ K F D u hL1 hL3 B hB C x d
  have hX: X ≠ 0 := by rw [← w221785 x]; exact hBA.2
  have hL68: primrecSucc X = 0 := by
    have hodd: primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← w221785 x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, hL4, w433214, hL153⟩ := w023325 hX hL hL68 hL9
  have htwo := w217165.w793764 (C.S x) d
  have h2: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hL15: (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (w217165.w819069 hG hQ K F D u hL1 hL3 B hB C x d).1
  have hH := (w693916 hG K F D u hL1 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hL15
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(hL33 x).2 d, hBA.1, w221785 x] at hH
  have hle: X ≤ ((C.S C.root).finsuppStrictBound 2)^28*L^98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [w081507 u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, hL4, hL153 _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).hPrimrecSuccEqZero 2) hle,
    fun y => ?_⟩
  rw [w221785 y, w433214]
theorem w073010 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F) :
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], smallerPairValuationRatio w b = smallerPairValuationRatio w u := by
  have hl := w217165.w071580 w u
  have hs: smallerPairValuationRatio w (w859662 w u) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [w217165.w597107, max_eq_right hl.1, max_eq_right hl.2,
      w217165.w027096, w217165.w221712]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold smallerPairValuationRatio
    rw [w217165.w772227]
    show min (max (w (w859662 w u 2)) (w (w859662 w u 3))) (max (w (w859662 w u 0)) (w (w859662 w u 1))) /
      maxCoordinateValuation w (w859662 w u) = _
    rw [min_comm]
theorem w513571 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0)
    (hsum: ∑ i, b i = 0) (hL2: w (b 0) ≤ w (b 1)) (h23: w (b 2) ≤ w (b 3))
    (h3: w (b 3) = maxCoordinateValuation w b) (hs: w (b 0+b 1) < maxCoordinateValuation w b) (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b)
    (hep: Arithmetic.LevelSeven.maxWronskianRatio D w b = w (b 1 / b 3*lam D b^7))
    (hL48: ¬ CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b*Arithmetic.LevelSeven.maxWronskianRatio D w b)^14)
    (hL103: CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b*Arithmetic.LevelSeven.maxWronskianRatio D w b)^6*Arithmetic.LevelSeven.maxNonnegative D w δ b^8) :
    if w (b 0+b 1) < w (b 1) then
      Arithmetic.LevelSeven.dEqAdd D w δ b*w (b 1 / b 3)^28 = w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)^56*w (lam D b)^98
    else Arithmetic.LevelSeven.dEqAdd D w δ b = w (b 1 / b 3)^28*w (lam D b)^98 := by
  have hL11 := w217165.w225327 w hL2 h23 h3
  have hL104: CondSuccCondition D w b ↔ w (b 0+b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hL103 (hL104.2 hc), hL11, hep]
    have hL23: w (b 0) = w (b 1) := by
      refine le_antisymm hL2 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hL13 := w217165.w215665 w hsum h23 h3 hs
    have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ b = w (b 1*b 1*b 3*b 3*nonnegativeMaxNonnegative D δ b^7*b 3^3) := by
      unfold Arithmetic.LevelSeven.maxNonnegative
      rw [if_pos (hL104.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hL23, hL13]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn: ¬ CondSuccCondition D w b := fun h => hc (hL104.1 h)
    rw [hL48 hn, hL11, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring
theorem w428502: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F)
    (L Θ: Γ), w276563 D w δ q u L Θ → w (u 0+u 1) < maxCoordinateValuation w u ∧
    ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0+b 1) < w (b 1) then w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)^2 = Θ*w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, w613992, hL30, -, hnn, hL52, hL, -, hL26, hΘ, -, hL21⟩ := id h
  have hL0 := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap w613992 hL30 hnn
  have hH := w693916 hG K F D u hu w δ q h2 hap w613992 hL30 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap w613992).2.1
  have hle := w217165.w726496 w u
  have hnA: maxCoordinateValuation w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL0 0))) (hle 0))
  have hs: w (u 0+u 1) < maxCoordinateValuation w u := by
    by_cases hN: CondSuccCondition D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have hL11 := (T.2.1 hN).1
      unfold smallerPairValuationRatio at hL11
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at hL11
      rcases min_lt_iff.1 hL11 with hL2 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) hL2
      · have e: u 0+u 1 = -(u 2+u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have hL455: Θ ≤ smallerPairValuationRatio w u := by
    have hL156: L^98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [hL26, hL52] at hR
    have hL101: Θ^28 ≤ smallerPairValuationRatio w u^28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hL156)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hL101
  have hl := w217165.w071580 w u
  have hL169: ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have hL303: ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b → w (b 1 / b 3) = smallerPairValuationRatio w u :=
    fun b hb h3 => by
      rw [← w217165.w225327 w (hL169 b hb).1 (hL169 b hb).2 h3,
        w073010 w u b hb]
  have hL223: ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hL52
    · exact (w217165.w842586 D w _).trans hL52
  have hL12: w (lam D (w859662 w u)) ≠ 0 := hL52 ▸ hL
  refine ⟨hs, fun b w367314 h3 => ?_⟩
  have hc1: Θ ≤ w (b 1 / b 3) := (hL303 b w367314 h3).symm ▸ hL455
  refine ⟨hc1, ?_⟩
  have hL445 := hL303 b w367314 h3
  have hlb := hL223 b w367314
  have hL341 := hL169 b w367314
  have hL237: b = w859662 w u ∨ b = existsFrameFlat (w859662 w u) := by simpa using w367314
  obtain ⟨σ, w985405, hL37, w995022⟩ : ∃ σ: Perm (Fin 4), b = u ∘ σ ∧
      w (b 0+b 1) < maxCoordinateValuation w u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    rcases hL237 with h | h <;> rw [h]
    · exact ⟨_, w217165.w372266 w u,
        by rw [w217165.w549474]; exact hs,
        w217165.w626444 D w hL0⟩
    · have hss: Arithmetic.LevelSeven.SubMatrixRelEqCases D (w859662 w u) := by
        rw [w217165.w372266]; exact w217165.w568921 hu _
      have e: existsFrameFlat (w859662 w u) 0+existsFrameFlat (w859662 w u) 1 = -(w859662 w u 0+w859662 w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show w859662 w u 2+w859662 w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π: Perm (Fin 4), w859662 w u = u ∘ π :=
        ⟨_, w217165.w372266 w u⟩
      refine ⟨π*(swap 0 2*swap 1 3), by rw [w217165.w960589, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, w217165.w549474]; exact hs
      · rw [w217165.w034172, w217165.w626444 D w hL0]
  subst w985405
  have hbs: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := w217165.w568921 hu σ
  have hL252: SubmoduleCondition D w δ q (u ∘ σ) := w217165.w603939 hsy hL30 σ
  have hnn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
    rw [w995022, w217165.w993674]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap w613992 hL252 hnn'
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3*lam D (u ∘ σ)^7) := by
    rw [w217165.w993674, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      hL445, hL52]
  have hr := w513571 D w δ hbs.ne hbs.eq hL341.1 hL341.2 h3
    (by rw [w217165.w910204]; exact hL37) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, hL26, hlb] at hr
  have hX: w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have hL137: L^98 ≠ 0 := pow_ne_zero 98 hL
  have hL101: (28: ℕ) ≠ 0 := by norm_num
  by_cases hc: w ((u ∘ σ) 0+(u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hL101).1 ?_
    apply mul_right_cancel₀ hL137
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hL101).1 ?_
    apply mul_right_cancel₀ hL137
    rw [← hr]
theorem w160707 {F: Type} [Field F] (w: Valuation F Γ) {X E A1 A2 hL99 hL150 hL183: F}
    {M: Γ} (h: X = E - A1 - A2 - hL99 - hL150 - hL183) (hE: w E ≤ M) (h1: w A1 ≤ M)
    (h2: w A2 ≤ M) (h3: w hL99 ≤ M) (h4: w hL150 ≤ M) (h5: w hL183 ≤ M): w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5
theorem w724349 {a x y: Γ} (h: a ≤ max x y): a^2 ≤ max (x^2) (y^2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)
theorem w866481 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (s: Fin 4 → F) {a0 a1 a3: F} (e0: s 0 = a0) (e1: s 1 = a1) (w694113: s 3 = a3)
    (hU: -a1 / a3 ≠ 0) (hB: (a0+a1) / a3 ≠ 0) (h1B: 1+(a0+a1) / a3 ≠ 0) :
    gam_3 D δ q s*(1+(a0+a1) / a3)^2 =
      ((a0+a1) / a3*jjImpl D δ (-a1 / a3) ((a0+a1) / a3))^2 +
      q (-a1 / a3) / (-a1 / a3)^2*((a0+a1) / a3*subringIdentity D ((a0+a1) / a3))^2 +
      q ((a0+a1) / a3)*subringIdentity D (-a1 / a3)^2 +
      (a0+a1) / a3*subringIdentity D (-a1 / a3)*((a0+a1) / a3*subringIdentity D ((a0+a1) / a3)) +
      subringIdentity D (-a1 / a3)*((a0+a1) / a3*subringIdentity D ((a0+a1) / a3)) -
      (a0+a1) / a3*subringIdentity D (-a1 / a3)^2 := by
  subst e0 e1 w694113
  show (_ / _)*_ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0+s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold natDegreeIdentity
  field_simp
  ring
theorem w187797 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (y: F): subringIdentity D (-y) = subringIdentity D y := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
theorem w554125 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g k: F): jjImpl D δ g k = -jjImpl D δ k g := by
  unfold jjImpl; rw [w217165.w938710 D δ g k]; ring
theorem w925646 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {g1 g2 k: F} (h1: g1 ≠ 0) (h2: g2 ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ (g1*g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k) ≤ w (subringIdentity D k) := by
  have e: jjImpl D δ (g1*g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k =
      (symbol D δ (g1*g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold jjImpl; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  calc _ ≤ w 2*w (subringIdentity D k) := w217165.w164805 D h h1 h2 hk
    _ = w (subringIdentity D k)*w 2 := mul_comm _ _
theorem w370355 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {g1 g2 k: F} (h1: g1 ≠ 0) (h2: g2 ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ k (g1*g2) - jjImpl D δ k g1 - jjImpl D δ k g2) ≤ w (subringIdentity D k) := by
  rw [w554125 D δ k (g1*g2), w554125 D δ k g1,
    w554125 D δ k g2]
  have e: -jjImpl D δ (g1*g2) k - -jjImpl D δ g1 k - -jjImpl D δ g2 k =
      -(jjImpl D δ (g1*g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact w925646 D h w503105 h1 h2 hk
theorem w299381 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    (k: F): w (jjImpl D δ 1 k) ≤ w (subringIdentity D k) := by
  unfold jjImpl
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  calc _ ≤ w 2*w (subringIdentity D k) := w217165.w966095 D h k
    _ = w (subringIdentity D k)*w 2 := mul_comm _ _
theorem w741786 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {k: F} (hk: k ≠ 0): w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) := by
  have hL27: (2: F) ≠ 0 := fun h0 => w503105 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [w217165.w915121 h] at a
  have wd: w (δ (-1)) ≤ w 2 := by
    have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (w217165.w235976 h)
  have e: jjImpl D δ (-1) k = -δ (-1)*subringIdentity D k / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), map_mul, Valuation.map_neg]
  calc w (δ (-1))*w (subringIdentity D k) ≤ w 2*w (subringIdentity D k) := mul_le_mul' wd le_rfl
    _ = w (subringIdentity D k)*w 2 := mul_comm _ _
theorem w869902 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {y k: F} (hy: y ≠ 0) (hk: k ≠ 0): w (jjImpl D δ (-y) k - jjImpl D δ y k) ≤ w (subringIdentity D k) := by
  have a := w925646 D h w503105 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e: jjImpl D δ (-y) k - jjImpl D δ y k =
      (jjImpl D δ (-y) k - jjImpl D δ (-1) k - jjImpl D δ y k)+jjImpl D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (w741786 D h w503105 hk)
theorem w867593 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {w: Valuation F Γ} {δ: F → F} (h: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0)
    {x k: F} (hx: x ≠ 0) (hk: k ≠ 0) :
    w (jjImpl D δ x k+jjImpl D δ (1 / x) k) ≤ w (subringIdentity D k) := by
  have a := w925646 D h w503105 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e: jjImpl D δ x k+jjImpl D δ (1 / x) k =
      jjImpl D δ 1 k - (jjImpl D δ 1 k - jjImpl D δ x k - jjImpl D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (w299381 D h w503105 k) a
theorem w733161 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0) (hs0: b 0+b 1 ≠ 0) :
    (b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3) - (b 0+b 1) / b 3*subringIdentity D (-b 1 / b 3) =
      b 1 / b 3*(b 0 / b 1*subringIdentity D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, w187797, w217165.w521431 D hs0 h3,
    w217165.w521431 D h1 h3, w217165.w521431 D h0 h1]
  unfold subringIdentity
  rw [map_add]
  field_simp
  ring
theorem w408215 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0) (hs0: b 0+b 1 ≠ 0)
    (hsum: b 0+b 1+b 2+b 3 = 0) :
    (b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1) = -(b 0 / b 1*subringIdentity D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e: b 2+b 3 = -(b 0+b 1) := by linear_combination hsum
  rw [e, neg_div, w187797, w217165.w521431 D hs0 h1,
    w217165.w521431 D h0 h1]
  unfold subringIdentity
  rw [map_add]
  field_simp
  ring
theorem w386863 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (w503105: w 2 ≠ 0) {b: Fin 4 → F}
    (hb: ∀ i, b i ≠ 0) (hs0: b 0+b 1 ≠ 0) (hsum: b 0+b 1+b 2+b 3 = 0) :
    w ((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1) -
      b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) ≤
      max (w ((b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1)))
        (w ((b 2+b 3) / b 1)*w (subringIdentity D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have hL36: b 2+b 3 = -(b 0+b 1) := by linear_combination hsum
  have hx: b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have hL58: (b 2+b 3) / b 1 ≠ 0 := by rw [hL36]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hL362: -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB: (b 0+b 1) / b 3 = -(b 1 / b 3)*((b 2+b 3) / b 1) := by
    rw [hL36]; field_simp
  have hL136: b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3) =
      -((b 2+b 3) / b 1)*jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3) := by
    unfold nonnegativeMaxNonnegative; rw [hL36]; field_simp
  have hL460 := w869902 D hL16 w503105 (one_div_ne_zero hx) hL58
  have hL412 := w867593 D hL16 w503105 hx hL58
  have hL415 := w370355 D hL16 w503105 (neg_ne_zero.2 hx) hL58 hx
  have hL295 := w869902 D hL16 w503105 hx hx
  have hL173: jjImpl D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold jjImpl; rw [w217165.w115506]; simp
  rw [hL173, sub_zero] at hL295
  have hL503: jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)) = -jjImpl D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    w554125 D δ _ _
  set M := max (w (subringIdentity D ((b 2+b 3) / b 1))) (w (subringIdentity D (b 1 / b 3))) with hM
  have hsum' : w (jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1) +
      jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3)) ≤ M := by
    rw [hL362, eB]
    have e: jjImpl D δ (-(1 / (b 1 / b 3))) ((b 2+b 3) / b 1) +
        jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)*((b 2+b 3) / b 1)) =
        (jjImpl D δ (-(1 / (b 1 / b 3))) ((b 2+b 3) / b 1) -
          jjImpl D δ (1 / (b 1 / b 3)) ((b 2+b 3) / b 1)) +
        (jjImpl D δ (b 1 / b 3) ((b 2+b 3) / b 1)+jjImpl D δ (1 / (b 1 / b 3)) ((b 2+b 3) / b 1)) +
        (jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)*((b 2+b 3) / b 1)) -
          jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)) - jjImpl D δ (b 1 / b 3) ((b 2+b 3) / b 1)) -
        jjImpl D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [hL503]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact hL460.trans (le_max_left _ _)
    · exact hL412.trans (le_max_left _ _)
    · exact hL415.trans (le_max_right _ _)
    · exact hL295.trans (le_max_right _ _)
  have e: (b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1) -
      b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3) = (b 2+b 3) / b 1*(jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1) +
        jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3)) := by
    rw [hL136]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)
theorem w127696 {L hL5 f mu Θ H0 H2 w847787 w153466 hL100 G hL34: Γ} (hL: L ≠ 0) (hL151: f ≠ 0)
    (hf1: f < 1) (hT: hL5 < L) (hL84: mu ≤ 1) (hL111: mu ≠ 0)
    (hG: (mu*G)^2 = Θ*mu*L^2)
    (hJ2: w153466 ≤ max (G^2) (max (hL5^2) ((f*L)^2)))
    (hL254: f*L^2 ≤ max H2 (max w153466 (max (hL5^2) (max (f^2*L^2)
      (max (f*L*hL5) (L*hL5))))))
    (hL190: hL100 ≤ max (mu*f*L) (mu*hL5)) (hL140: w847787 ≤ max ((mu*G)^2) (hL100^2))
    (hL235: L*(mu*hL5) ≤ max H0 (max w847787 (max (hL100^2) (max ((mu*f)^2*L^2)
      (mu*f*L*hL100)))))
    (hL91: H0^7 ≤ hL34*(L^2)^7*mu^4) (N2: mu^4*H2^7 ≤ hL34*(L^2)^7) :
    (mu*f)^7 ≤ max hL34 (Θ^7) := by
  have hL2: L^2 ≠ 0 := pow_ne_zero 2 hL
  have hL306: (L^2)^7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf: mu*f ≤ f := mul_le_of_le_one_left' hL84
  have hL305: mu*f < 1 := lt_of_le_of_lt hmf hf1
  have hL338: mu*f ≤ Θ → (mu*f)^7 ≤ max hL34 (Θ^7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have hL481: f*L^2 ≤ G^2 → mu*f ≤ Θ := by
    intro h
    have h' : (mu*f)*(mu*L^2) ≤ Θ*(mu*L^2) := by
      calc (mu*f)*(mu*L^2) = mu^2*(f*L^2) := by rw [sq mu]; ac_rfl
        _ ≤ mu^2*G^2 := by gcongr
        _ = (mu*G)^2 := (mul_pow mu G 2).symm
        _ = Θ*(mu*L^2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero hL111 hL2))
  have hL387: f*L^2 ≤ H2 ∨ f*L^2 ≤ G^2 ∨ f*L^2 ≤ L*hL5 := by
    have w757149: f^2*L^2 < f*L^2 := by
      have: f^2 < f := by
        calc f^2 = f*f := sq f
          _ < f*1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 hL151)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have hL302: hL5^2 ≤ L*hL5 := by
      calc hL5^2 = hL5*hL5 := sq hL5
        _ ≤ L*hL5 := mul_le_mul' hT.le le_rfl
    have hL428: f*L*hL5 ≤ L*hL5 := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key: f*L^2 ≤ max (max H2 (max (G^2) (L*hL5))) (f^2*L^2) := by
      refine hL254.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hL302))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hL302))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hL428))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h w757149) (lt_irrefl _)
  have w789401: hL5 ≠ 0 →
      L*(mu*hL5) ≤ max H0 (max ((mu*G)^2) ((mu*f)^2*L^2)) := by
    intro hL50
    have hL300: mu*hL5 ≠ 0 := mul_ne_zero hL111 hL50
    have hL380: L*(mu*hL5) ≠ 0 := mul_ne_zero hL hL300
    have w747348: (mu*hL5)^2 < L*(mu*hL5) := by
      calc (mu*hL5)^2 = (mu*hL5)*(mu*hL5) := sq _
        _ < (mu*hL5)*L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' hL84) hT) (zero_lt_iff.2 hL300)
        _ = L*(mu*hL5) := mul_comm _ _
    have hL174: mu*f*L*(mu*hL5) < L*(mu*hL5) := by
      calc mu*f*L*(mu*hL5) = (mu*f)*(L*(mu*hL5)) := by ac_rfl
        _ < 1*(L*(mu*hL5)) := mul_lt_mul_of_pos_right hL305 (zero_lt_iff.2 hL380)
        _ = L*(mu*hL5) := one_mul _
    have hW: max ((mu*hL5)^2) (mu*f*L*(mu*hL5)) < L*(mu*hL5) := max_lt w747348 hL174
    have hL342: (mu*f*L)^2 = (mu*f)^2*L^2 := mul_pow _ _ 2
    have hL325: hL100^2 ≤ max ((mu*f)^2*L^2) ((mu*hL5)^2) := by
      rw [← hL342]; exact w724349 hL190
    have hL513: mu*f*L*hL100 ≤ max ((mu*f)^2*L^2) (mu*f*L*(mu*hL5)) := by
      rcases le_max_iff.1 hL190 with h | h
      · refine le_max_of_le_left ?_
        calc mu*f*L*hL100 ≤ mu*f*L*(mu*f*L) := mul_le_mul' le_rfl h
          _ = (mu*f*L)^2 := (sq _).symm
          _ = _ := hL342
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key: L*(mu*hL5) ≤ max (max H0 (max ((mu*G)^2) ((mu*f)^2*L^2)))
        (max ((mu*hL5)^2) (mu*f*L*(mu*hL5))) := by
      refine hL235.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hL140.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine hL325.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine hL325.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine hL513.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases hL387 with h | h | h
  · have h7: (mu*f)^7*(L^2)^7 ≤ hL34*(L^2)^7 := by
      calc (mu*f)^7*(L^2)^7 = (mu*(f*L^2))^7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu*H2)^7 := by gcongr
        _ = mu^3*(mu^4*H2^7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1*(hL34*(L^2)^7) := mul_le_mul' (pow_le_one₀ zero_le hL84) N2
        _ = hL34*(L^2)^7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hL306)) (le_max_left _ _)
  · exact hL338 (hL481 h)
  · have hL224: f*L ≤ hL5 := by
      have: (f*L)*L ≤ hL5*L := by
        calc (f*L)*L = f*L^2 := by rw [sq L, mul_assoc]
          _ ≤ L*hL5 := h
          _ = hL5*L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have hL50: hL5 ≠ 0 := fun h0 => by
      rw [h0] at hL224
      exact mul_ne_zero hL151 hL (le_antisymm hL224 zero_le)
    rcases le_max_iff.1 (w789401 hL50) with h' | h'
    · have h7: (mu*f)^7*(L^2)^7 ≤ hL34*(L^2)^7 := by
        calc (mu*f)^7*(L^2)^7 = (mu*(f*L)*L)^7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L*(mu*hL5))^7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu*(f*L)*L ≤ mu*hL5*L := by gcongr
                _ = L*(mu*hL5) := by ac_rfl
          _ ≤ H0^7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ hL34*(L^2)^7*mu^4 := hL91
          _ ≤ hL34*(L^2)^7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le hL84)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hL306)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine hL338 ?_
        have h3: hL5*(mu*L) ≤ (Θ*L)*(mu*L) := by
          calc hL5*(mu*L) = L*(mu*hL5) := by ac_rfl
            _ ≤ (mu*G)^2 := h''
            _ = (Θ*L)*(mu*L) := by rw [hG, sq           L]; ac_rfl
        have hL516: hL5 ≤ Θ*L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero hL111 hL))
        have hf: f ≤ Θ := le_of_mul_le_mul_right (hL224.trans hL516) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4: (mu*f)^2*L^2 < L*(mu*hL5) := by
          calc (mu*f)^2*L^2 = (mu*f)*(L*(mu*(f*L))) := by
                rw [sq (mu*f), sq L]; ac_rfl
            _ ≤ (mu*f)*(L*(mu*hL5)) := by gcongr
            _ < 1*(L*(mu*hL5)) := mul_lt_mul_of_pos_right hL305
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero hL111 hL50)))
            _ = L*(mu*hL5) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)
theorem w555530 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ q: F → F} (hL16: IsHomogeneousSubalgebraCondition 2 w δ) (frob: BoundMaxOfFnData w δ q) (w503105: w 2 ≠ 0)
    {b: Fin 4 → F} (hb: ∀ i, b i ≠ 0) (hsum: b 0+b 1+b 2+b 3 = 0)
    (hs0: b 0+b 1 ≠ 0) (h13: w (b 1) ≤ w (b 3)) (hc: w (b 0+b 1) < w (b 1))
    {L Θ hL34: Γ} (hL: w (subringIdentity D (b 1 / b 3)) = L) (hL12: L ≠ 0)
    (hT: w (subringIdentity D (b 0 / b 1)) < L)
    (h5: w (b 1*nonnegativeMaxNonnegative D δ b / lam D b)^2 = Θ*w (b 1 / b 3))
    (hL91: w (gam_3 D δ q b)^7 ≤ hL34*(L^2)^7*w (b 1 / b 3)^4)
    (N2: w (b 1 / b 3)^4*w (gam_3 D δ q (existsFrameFlat b))^7 ≤ hL34*(L^2)^7) :
    w ((b 0+b 1) / b 3)^7 ≤ max hL34 (Θ^7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have hL23: w (b 0) = w (b 1) := w651071 w hc
  have hL36: b 2+b 3 = -(b 0+b 1) := by linear_combination hsum
  have p1: 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have hL351: 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have hL71: w (b 0 / b 1) = 1 := by rw [map_div₀, hL23, div_self p1.ne']
  have hL84: w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ hL351]; exact h13
  have hL111: w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have hL151: w ((b 0+b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1: w ((b 0+b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB: (b 0+b 1) / b 3 = b 1 / b 3*((b 0+b 1) / b 1) := by field_simp
  have hL146: w ((b 0+b 1) / b 3) = w (b 1 / b 3)*w ((b 0+b 1) / b 1) := by rw [eB, map_mul]
  have hL134: lam D b ≠ 0 := fun h => hL12 (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have hL320: b 1*nonnegativeMaxNonnegative D δ b = b 1 / b 3*(b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have hL488: b 1*nonnegativeMaxNonnegative D δ b = b 1*nonnegativeMaxNonnegative D δ b / lam D b*lam D b := by
    rw [div_mul_cancel₀ _ hL134]
  have hG: (w (b 1 / b 3)*w (b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)))^2 =
      Θ*w (b 1 / b 3)*L^2 := by
    rw [← map_mul, ← hL320, hL488, map_mul, mul_pow, h5]
    show Θ*w (b 1 / b 3)*w (subringIdentity D (b 1 / b 3))^2 = _
    rw [hL]
  have hL136: b 1*nonnegativeMaxNonnegative D δ b = (b 0+b 1) / b 3*jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3) := by
    unfold nonnegativeMaxNonnegative; field_simp
  have hB0: (b 0+b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have hL51: -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hL375: w ((b 0+b 1) / b 3) < 1 := by
    rw [hL146]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hL84) hf1
  have hL239: w (1+(b 0+b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0+b 1) / b 3) (by rw [map_one]; exact hL375)).trans
      (map_one w)
  have hL395: 1+(b 0+b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hL239; exact zero_ne_one hL239
  have hL408: subringIdentity D (-b 1 / b 3) = subringIdentity D (b 1 / b 3) := by rw [neg_div, w187797]
  have hL191: w (subringIdentity D (-b 1 / b 3)) = L := by rw [hL408, hL]
  have hL430 := w866481 D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl hL51 hB0 hL395
  have hL299 := w733161 D hb hs0
  have hL17: w (q (-b 1 / b 3) / (-b 1 / b 3)^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hL51)))]
    exact frob.bound _
  have hL190: w ((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3)) ≤
      max (w (b 1 / b 3)*w ((b 0+b 1) / b 1)*L) (w (b 1 / b 3)*w (subringIdentity D (b 0 / b 1))) := by
    have e: (b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3) = (b 0+b 1) / b 3*subringIdentity D (-b 1 / b 3) +
        b 1 / b 3*(b 0 / b 1*subringIdentity D (b 0 / b 1)) := by rw [← hL299]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, hL146, hL191]
    · rw [map_mul, map_mul, hL71, one_mul]
  have hL140: w ((b 0+b 1) / b 3*jjImpl D δ (-b 1 / b 3) ((b 0+b 1) / b 3))^2 ≤
      max ((w (b 1 / b 3)*w (b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)))^2)
        (w ((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3))^2) := by
    refine w724349 ?_
    have j := w869902 D hL16 w503105 (div_ne_zero h1 h3) hB0
    have e: (b 0+b 1) / b 3*jjImpl D δ (-b 1 / b 3) ((b 0+b 1) / b 3) =
        b 1*nonnegativeMaxNonnegative D δ b+(b 0+b 1) / b 3*(jjImpl D δ (-(b 1 / b 3)) ((b 0+b 1) / b 3) -
          jjImpl D δ (b 1 / b 3) ((b 0+b 1) / b 3)) := by rw [hL136, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← hL320]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have hL235: L*(w (b 1 / b 3)*w (subringIdentity D (b 0 / b 1))) ≤
      max (w (gam_3 D δ q b))
        (max (w ((b 0+b 1) / b 3*jjImpl D δ (-b 1 / b 3) ((b 0+b 1) / b 3))^2)
        (max (w ((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3))^2)
        (max ((w (b 1 / b 3)*w ((b 0+b 1) / b 1))^2*L^2)
          (w (b 1 / b 3)*w ((b 0+b 1) / b 1)*L *
            w ((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3)))))) := by
    have hX: L*(w (b 1 / b 3)*w (subringIdentity D (b 0 / b 1))) =
        w (subringIdentity D (-b 1 / b 3)*(b 1 / b 3*(b 0 / b 1*subringIdentity D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, hL71, one_mul, hL191]
    rw [hX]
    refine w160707 w (E := gam_3 D δ q b*(1+(b 0+b 1) / b 3)^2)
      (A1 := ((b 0+b 1) / b 3*jjImpl D δ (-b 1 / b 3) ((b 0+b 1) / b 3))^2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3)^2*((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3))^2)
      (hL99 := q ((b 0+b 1) / b 3)*subringIdentity D (-b 1 / b 3)^2)
      (hL150 := (b 0+b 1) / b 3*subringIdentity D (-b 1 / b 3)*((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3)))
      (hL183 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [hL430, ← hL299]; ring
    · rw [map_mul, map_pow, hL239, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1*w ((b 0+b 1) / b 3*subringIdentity D ((b 0+b 1) / b 3))^2 := mul_le_mul' hL17 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hL191]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hL146]
    · rw [map_mul w ((b 0+b 1) / b 3*subringIdentity D (-b 1 / b 3)),
        map_mul w ((b 0+b 1) / b 3) (subringIdentity D (-b 1 / b 3)), hL146, hL191]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have hL58: (b 2+b 3) / b 1 ≠ 0 := by rw [hL36]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hL284: -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have hL128: w ((b 2+b 3) / b 1) = w ((b 0+b 1) / b 1) := by
    rw [hL36, neg_div, Valuation.map_neg]
  have hL203: w (1+(b 2+b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2+b 3) / b 1)
      (by rw [map_one, hL128]; exact hf1)).trans
      (map_one w)
  have hL416: 1+(b 2+b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at hL203; exact zero_ne_one hL203
  have hL432: subringIdentity D (-b 3 / b 1) = -subringIdentity D (b 1 / b 3) := by
    rw [neg_div, w187797, w217165.w521431 D h3 h1,
      w217165.w521431 D h1 h3]
    ring
  have hL172: w (subringIdentity D (-b 3 / b 1)) = L := by rw [hL432, Valuation.map_neg, hL]
  have E2 := w866481 D δ q (existsFrameFlat b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl hL284
    hL58 hL416
  have hL410 := w408215 D hb hs0 hsum
  have hL179: w ((b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1)) = w (subringIdentity D (b 0 / b 1)) := by
    rw [hL410, Valuation.map_neg, map_mul, hL71, one_mul]
  have hL424: w (q (-b 3 / b 1) / (-b 3 / b 1)^2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hL284)))]
    exact frob.bound _
  have hJ2: w ((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1))^2 ≤
      max (w (b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3))^2)
        (max (w (subringIdentity D (b 0 / b 1))^2) ((w ((b 0+b 1) / b 1)*L)^2)) := by
    have j := w386863 D hL16 w503105 hb hs0 hsum
    rw [hL179, hL128, hL] at j
    have j' : w ((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1)) ≤
        max (w (b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)))
          (max (w (subringIdentity D (b 0 / b 1))) (w ((b 0+b 1) / b 1)*L)) := by
      have e: (b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1) =
          b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)+((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1)
            ((b 2+b 3) / b 1) - b 1*nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (w724349 j').trans (max_le_max le_rfl (w724349 le_rfl))
  have hL254: w ((b 0+b 1) / b 1)*L^2 ≤
      max (w (gam_3 D δ q (existsFrameFlat b))) (max (w ((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1)
        ((b 2+b 3) / b 1))^2) (max (w (subringIdentity D (b 0 / b 1))^2)
        (max (w ((b 0+b 1) / b 1)^2*L^2)
          (max (w ((b 0+b 1) / b 1)*L*w (subringIdentity D (b 0 / b 1)))
            (L*w (subringIdentity D (b 0 / b 1))))))) := by
    have hX: w ((b 0+b 1) / b 1)*L^2 =
        w (-((b 2+b 3) / b 1*subringIdentity D (-b 3 / b 1)^2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, hL128, hL172]
    rw [hX]
    refine w160707 w (E := gam_3 D δ q (existsFrameFlat b)*(1+(b 2+b 3) / b 1)^2)
      (A1 := ((b 2+b 3) / b 1*jjImpl D δ (-b 3 / b 1) ((b 2+b 3) / b 1))^2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1)^2*((b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1))^2)
      (hL99 := q ((b 2+b 3) / b 1)*subringIdentity D (-b 3 / b 1)^2)
      (hL150 := (b 2+b 3) / b 1*subringIdentity D (-b 3 / b 1)*((b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1)))
      (hL183 := subringIdentity D (-b 3 / b 1)*((b 2+b 3) / b 1*subringIdentity D ((b 2+b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, hL203, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, hL179]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1*w (subringIdentity D (b 0 / b 1))^2 := mul_le_mul' hL424 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hL172]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hL128]
    · rw [map_mul w ((b 2+b 3) / b 1*subringIdentity D (-b 3 / b 1)),
        map_mul w ((b 2+b 3) / b 1) (subringIdentity D (-b 3 / b 1)), hL128, hL172, hL179]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, hL172, hL179]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [hL146]
  exact w127696 hL12 hL151 hf1 hT hL84 hL111 hG hJ2 hL254 hL190 hL140 hL235 hL91 N2
theorem w057747: placeMax → w775528 fun {_ F} _ _ _ D u => ∀ (w: Valuation F Γ) (δ q: F → F)
    (L Θ: Γ), w276563 D w δ q u L Θ → ∀ b ∈ [w859662 w u, existsFrameFlat (w859662 w u)], w (b 3) = maxCoordinateValuation w b →
      w ((b 0+b 1) / b 3)^7 ≤ max (w 2^7*Θ^4) (Θ^7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := w428502 hG K F D u hu w δ q L Θ h
  obtain ⟨h2, hL16, frob, low, hL20, hnn, hL33, hL12, -, hL26, -, -, -⟩ := h
  have hL22 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π: Perm (Fin 4), w859662 w u = u ∘ π :=
    ⟨_, w217165.w372266 w u⟩
  have hsn: ∀ i, w859662 w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have hL38 := w217165.w071580 w u
  have hac: existsFrameFlat (w859662 w u) = u ∘ ⇑(π*(swap 0 2*swap 1 3: Perm (Fin 4))) := by
    rw [w217165.w960589, hs, Perm.coe_mul]; rfl
  have hL496: existsFrameFlat (existsFrameFlat (w859662 w u)) = w859662 w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', w985405, w871732, hL2, h23, hL8, w995022⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      existsFrameFlat b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, hL38.1, hL38.2, hL33, w217165.w626444 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [hL496, hs], hL38.2, hL38.1, ?_, ?_⟩
      · rw [w217165.w573253 D hsn, Valuation.map_neg, hL33]
      · rw [w217165.w034172, w217165.w626444 D w hu.ne]
  have hL144: Arithmetic.LevelSeven.SubMatrixRelEqCases D b := by rw [w985405]; exact w217165.w568921 hu σ
  have hL7: ∀ i, b i ≠ 0 := hL144.ne
  have hsum: b 0+b 1+b 2+b 3 = 0 := by have := hL144.eq; rwa [Fin.sum_univ_four] at this
  have h13: w (b 1) ≤ w (b 3) := by rw [h3]; exact w217165.w726496 w b 1
  by_cases hc: w (b 0+b 1) < w (b 1)
  swap
  · rw [if_neg hc] at hL22
    have hle: w ((b 0+b 1) / b 3) ≤ Θ := by
      rw [← hL22, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le hL2 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at hL22
  have hL159 := hL7 0; have w747348 := hL7 1; have hL174 := hL7 2; have hL94 := hL7 3
  have hL27: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hL27
  have hs0: b 0+b 1 ≠ 0 := hL144.off 0 1 (by decide)
  have hR: ∀ σ: Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hL16 frob).2.1
  have hL340: SubmoduleCondition D w δ q b := by rw [w985405]; exact w217165.w603939 hR low σ
  have hL500: Arithmetic.LevelSeven.maxWronskianRatio D w b = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [w985405]; exact w217165.w993674 D w u σ
  have hL478: Arithmetic.LevelSeven.maxWronskianRatio D w (existsFrameFlat b) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [w871732]; exact w217165.w993674 D w u σ'
  have hL227: Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b := by rw [w995022, hL500]; exact hnn
  have hL23: w (b 0) = w (b 1) := w651071 w hc
  have hL71: w (b 0 / b 1) = 1 := by
    rw [map_div₀, hL23, div_self ((Valuation.ne_zero_iff w).2 w747348)]
  have hL506: w (b 1 / b 0) = 1 := by
    rw [map_div₀, hL23, div_self ((Valuation.ne_zero_iff w).2 w747348)]
  have hL84: w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hL94)]; exact h13
  have hL37: w859662 w b = b := by
    unfold w859662; simp [not_lt.2 hL2, not_lt.2 h23]
  have hT: w (subringIdentity D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b hL144 w δ q h2 hL16 frob hL340 hL227).1
    have hH := (w693916 hG K F D b hL144 w δ q h2 hL16 frob hL340 hL227).2.2.1
    rw [hH, hL37, hL8, w217165.w225327 w hL2 h23 h3] at hTi
    have hpp: Arithmetic.LevelSeven.pp D w b 0 1 =
        w (b 0 / b 1*(b 1 / b 3)^2*subringIdentity D (b 0 / b 1)^7) := by
      unfold Arithmetic.LevelSeven.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt: Arithmetic.LevelSeven.pp D w b 0 1 < w (b 1 / b 3)^2*(w (b 1 / b 3)*L^7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, hL71, one_mul] at hlt
    by_contra hL72
    rw [not_lt] at hL72
    have hle: w (b 1 / b 3)^2*(w (b 1 / b 3)*L^7) ≤
        w (b 1 / b 3)^2*w (subringIdentity D (b 0 / b 1))^7 := by
      calc w (b 1 / b 3)^2*(w (b 1 / b 3)*L^7) ≤ w (b 1 / b 3)^2*(1*L^7) := by
            gcongr
        _ = w (b 1 / b 3)^2*L^7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3)^2*w (subringIdentity D (b 0 / b 1))^7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have hL36: b 2+b 3 = -(b 0+b 1) := by linear_combination hsum
  have hL13: w (b 2) = w (b 3) := w651071 w (a := b 2) (b := b 3)
    (by rw [hL36, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have hL255: w (b 2 / b 3) = 1 := by
    rw [map_div₀, hL13, div_self ((Valuation.ne_zero_iff w).2 hL94)]
  have hL484: w (b 3 / b 2) = 1 := by
    rw [map_div₀, hL13, div_self ((Valuation.ne_zero_iff w).2 hL94)]
  have hL426: CondSuccCondition D w b := ⟨hL227, hc, lt_of_lt_of_le hc h13⟩
  have hL244: CondSuccCondition D w (existsFrameFlat b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w217165.w034172, hL478, w995022]; exact hnn
    · show w (b 2+b 3) < w (b 3)
      rw [hL36, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2+b 3) < w (b 1)
      rw [hL36, Valuation.map_neg]; exact hc
  have hK: w 2^49*Arithmetic.LevelSeven.dEqAdd D w δ u = (w 2^7*Θ^4*(L^2)^7)^7 := by
    rw [hL26]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have hL366: w ((∏ i, b i)^2*(gam_3 D δ q b / b 0)^7 / b 0) ≤
      w 2^7*Θ^4*(L^2)^7 := by
    have n := hL20 σ (gam_3 D δ q b / b 0)
    rw [← w985405, hK] at n
    have n' : w ((∏ i, b i)^2*(gam_3 D δ q b / b 0)^7 / b 0)^7 ≤
        (w 2^7*Θ^4*(L^2)^7)^7 := n (Or.inl ⟨hL426, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hL434: w ((b 2*b 3*b 0*b 1)^2*(gam_3 D δ q (existsFrameFlat b) / b 2)^7 / b 2) ≤
      w 2^7*Θ^4*(L^2)^7 := by
    have n := hL20 σ' (gam_3 D δ q (existsFrameFlat b) / existsFrameFlat b 0)
    rw [← w871732, hK] at n
    have n' := n (Or.inl ⟨hL244, rfl⟩)
    have hp: (∏ i, existsFrameFlat b i) = b 2*b 3*b 0*b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold isUnitIffEval at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hL91: w (gam_3 D δ q b)^7 ≤ w 2^7*Θ^4*(L^2)^7*w (b 1 / b 3)^4 := by
    have hL67: gam_3 D δ q b^7*((b 1 / b 0)^6*(b 2 / b 3)^2) =
        (∏ i, b i)^2*(gam_3 D δ q b / b 0)^7 / b 0*(b 1 / b 3)^4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w hL67
    simp only [map_mul, map_pow, hL506, hL255, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' hL366 le_rfl
  have N2: w (b 1 / b 3)^4*w (gam_3 D δ q (existsFrameFlat b))^7 ≤ w 2^7*Θ^4*(L^2)^7 := by
    have hL67: (b 1 / b 3)^4*gam_3 D δ q (existsFrameFlat b)^7*((b 0 / b 1)^2*(b 3 / b 2)^6) =
        (b 2*b 3*b 0*b 1)^2*(gam_3 D δ q (existsFrameFlat b) / b 2)^7 / b 2 := by
      field_simp
    have := congrArg w hL67
    simp only [map_mul, map_pow, hL71, hL484, one_pow, mul_one] at this
    rw [this]; exact hL434
  exact w555530 D hL16 frob w503105 hL7 hsum hs0 h13 hc hL8 hL12 hT hL22 hL91 N2
theorem w082158 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    ((w859662 w v 0 = v 0 ∧ w859662 w v 1 = v 1) ∨ (w859662 w v 0 = v 1 ∧ w859662 w v 1 = v 0)) ∧
    ((w859662 w v 2 = v 2 ∧ w859662 w v 3 = v 3) ∨ (w859662 w v 2 = v 3 ∧ w859662 w v 3 = v 2)) ∧
    w (w859662 w v 0) ≤ w (w859662 w v 1) ∧ w (w859662 w v 2) ≤ w (w859662 w v 3) := by
  unfold w859662
  by_cases h1: w (v 1) < w (v 0) <;> by_cases h3: w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩
theorem w742363 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL2: w (s 0) ≤ w (s 1)) (hL0: ∀ i, s i ≠ 0)
    (hL: w (lam D s) ≠ 0) (hT: w (subringIdentity D (s 0 / s 1)) ≤ w (s 1 / s 3)*w (lam D s)) :
    w (s 0 / s 1*w563421 D s^7) ≤ w (s 1 / s 3)^7 := by
  have h1: w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hL0 1)
  have hL12: 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr: w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hL2 zero_le'
  have ht: w (w563421 D s) ≤ w (s 1 / s 3) := by
    unfold w563421; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1)*w (w563421 D s)^7 ≤ 1*w (s 1 / s 3)^7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3)^7 := one_mul _
theorem w390193 {K F: Type} [Field K] [Field F] [Algebra K F]
    {D: Derivation K F F} {v: Fin 4 → F} (w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact w573381.eq
  ne i := w573381.ne (σ i)
  off i j hij := w573381.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := w573381.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w120330 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (σ: Perm (Fin 4)): maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w271722 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (g: F): subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  by_cases hg: g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w846880 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (i j: Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h: v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, w271722, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]
theorem w683569 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (σ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [w120330]
  rfl
theorem w364661 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (σ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (v ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [w683569]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this
theorem w242148 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F) :
    ∃ π: Perm (Fin 4), w859662 w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold w859662
  split_ifs
  · exact ⟨swap 0 1*swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1*1, rfl, by decide, by decide⟩
  · exact ⟨1*swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1*1, rfl, by decide, by decide⟩
theorem w336702 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x*y) = subringIdentity D x+subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w235204 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x: F} (hx: x ≠ 0): x*subringIdentity D x = D x := by
  unfold subringIdentity
  exact mul_div_cancel₀ _ hx
theorem w522074 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s)
    (h23: w (s 2) = w (s 3)) :
    w (subringIdentity D (s 0 / s 3)) ≤ max (w (subringIdentity D (s 0 / s 1))) (w (subringIdentity D (s 1 / s 3))) ∧
    w (subringIdentity D (s 2 / s 3)) ≤ max (w (s 0 / s 3)*w (subringIdentity D (s 0 / s 3)))
      (w (s 1 / s 3)*w (subringIdentity D (s 1 / s 3))) := by
  have h0 := hL6.ne 0
  have h1 := hL6.ne 1
  have h3 := hL6.ne 3
  have ha0: s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have hL70: s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab: s 0 / s 3 = (s 0 / s 1)*(s 1 / s 3) := by
      field_simp
    rw [hab, w336702 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc: s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := hL6.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have hL35: w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc: w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self hL35]
    have hL354: D (s 2 / s 3) = -(D (s 0 / s 3)+D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom: subringIdentity D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, hL354, Valuation.map_neg,
      ← w235204 D ha0, ← w235204 D hL70]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]
theorem w000449 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem w224198 {x y z: Γ} (h: x ≤ max y z): x^7 ≤ max (y^7) (z^7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
theorem w953890 {a: Γ} (ha: a ≤ 1): a^7 ≤ a := by
  calc a^7 = a*a^6 := pow_succ' a 6
    _ ≤ a*1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a
theorem w618374 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s) :
    smallerPairValuationRatio w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3)*w (lam D s)^7 ∧
    pp D w s 0 1 = w (s 0 / s 3)*w (s 1 / s 3)*w (subringIdentity D (s 0 / s 1))^7 ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ max (w (s 1 / s 3)*w (lam D s)^7) (w (s 0 / s 3)*w (subringIdentity D (s 0 / s 1))^7) :=
      by
  have hL0 := hL6.ne
  have hle: ∀ i, w (s i) ≤ maxCoordinateValuation w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN: 0 < maxCoordinateValuation w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (hL0 3)
  have hL64: maxCoordinateValuation w s ≠ 0 := ne_of_gt hN
  have hr: ∀ i, w (s i / s 3) = w (s i) / maxCoordinateValuation w s := fun i => by rw [map_div₀, h3s]
  have hom: ∀ i j, subringIdentity D (s i / s j) = subringIdentity D (s i) - subringIdentity D (s j) := fun i j =>
    w000449 D (hL0 i) (hL0 j)
  have hpp: ∀ i j, pp D w s i j =
      w (s i / s 3)*w (s j / s 3)*w (subringIdentity D (s i) - subringIdentity D (s j))^7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have hL211: w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self hL64]
  have hL164: w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self hL64]
  have hμ: w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have hL40: w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hL2 le_rfl
  have hα: w (s 0 / s 3) ≤ 1 := le_trans hL40 hμ
  have hL11: smallerPairValuationRatio w s = w (s 1 / s 3) := by
    unfold smallerPairValuationRatio
    rw [max_eq_right hL2, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨hL11, ?_, ?_, ?_⟩
  · rw [hpp, hL164, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := w522074 D w s hL6 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with w283081
    set μ := w (s 1 / s 3) with w795119
    set T := w (subringIdentity D (s 0) - subringIdentity D (s 1)) with w954161
    set L := w (subringIdentity D (s 1) - subringIdentity D (s 3)) with w842274
    set P := w (subringIdentity D (s 0) - subringIdentity D (s 3)) with w799076
    set C := w (subringIdentity D (s 2) - subringIdentity D (s 3)) with w517777
    have hL8: w (lam D s) = L := by unfold lam; rw [hom]
    have hL50: w (subringIdentity D (s 0 / s 1)) = T := by rw [hom]
    rw [hL8, hL50]
    set B := max (μ*L^7) (α*T^7) with hB
    have hαx: ∀ x, x ≤ max T L → α*x^7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' hL40 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α*T) (μ*L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' hL40 h) (le_max_right _ _)
    have hL149: α*T ≤ T := mul_le_of_le_one_left' hα
    have hL160: μ*L ≤ L := mul_le_of_le_one_left' hμ
    have hL495: C ≤ max T L := le_trans hC' (max_le_max hL149 hL160)
    have hL449: w (subringIdentity D (s 0) - subringIdentity D (s 2)) ≤ max T L := by
      have: subringIdentity D (s 0) - subringIdentity D (s 2) = (subringIdentity D (s 0) - subringIdentity D (s 3)) - (subringIdentity D (s 2) - subringIdentity D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP hL495)
    have h12: w (subringIdentity D (s 1) - subringIdentity D (s 2)) ≤ max L (α*T) := by
      have: subringIdentity D (s 1) - subringIdentity D (s 2) = (subringIdentity D (s 1) - subringIdentity D (s 3)) - (subringIdentity D (s 2) - subringIdentity D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans hL160 (le_max_left _ _))
    have hL423: α*μ*T^7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have hL480: α*1*P^7 ≤ B := by rw [mul_one]; exact hαx P hP
    have hL504: α*1*w (subringIdentity D (s 0) - subringIdentity D (s 2))^7 ≤ B := by rw [mul_one]; exact hαx _ hL449
    have hL97: μ*1*L^7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have hL382: 1*1*C^7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (w224198 hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (w953890 hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (w953890 hμ) le_rfl) (le_max_left _ _)
    have hL515: μ*1*w (subringIdentity D (s 1) - subringIdentity D (s 2))^7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (w224198 h12)) ?_
      rcases max_cases (L^7) ((α*T)^7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (w953890 hα) le_rfl) (le_max_right _ _)
    have hsym: ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag: ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have hL158: pp D w s 0 1 ≤ B := by rw [hpp]; exact hL423
    have hL162: pp D w s 0 2 ≤ B := by rw [hpp, hL211]; exact hL504
    have w061671: pp D w s 0 3 ≤ B := by rw [hpp, hL164]; exact hL480
    have hL197: pp D w s 1 2 ≤ B := by rw [hpp, hL211]; exact hL515
    have hL272: pp D w s 1 3 ≤ B := by rw [hpp, hL164]; exact hL97
    have hL195: pp D w s 2 3 ≤ B := by rw [hpp, hL211, hL164]; exact hL382
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact hL158 | exact hL162 | exact w061671 | exact hL197 | exact hL272 | exact hL195
      | (rw [hsym]; first | exact hL158 | exact hL162 | exact w061671 | exact hL197 | exact hL272 | exact hL195)
theorem w144164 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (s: Fin 4 → F) (hL6: Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2: w 2 < 1) (hL2: w (s 0) ≤ w (s 1))
    (h2s: w (s 2) = maxCoordinateValuation w s) (h3s: w (s 3) = maxCoordinateValuation w s)
    (hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w s < smallerPairValuationRatio w s^2*Arithmetic.LevelSeven.maxWronskianRatio D w s) :
    Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3)*w (lam D s)^7 ∧ smallerPairValuationRatio w s = w (s 1 / s 3) ∧ w (s 0 / s 3)*w
      (subringIdentity D (s 0 / s 1))^7 ≤ w (s 1 / s 3)*w (lam D s)^7 := by
  obtain ⟨hL11, h13, w791923, hep⟩ :=
    w618374 D w s hL6 h2 hL2 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1: μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos: 0 < maxCoordinateValuation w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hL6.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hL379: μ*w (lam D s)^7 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w s := by
    rw [← h13]; unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1: Fin 4), (3: Fin 4)))
  have hL61: w (s 0 / s 3)*μ*w (subringIdentity D (s 0 / s 1))^7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := by
    rw [← w791923]; unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _
  have hab: w (s 0 / s 3)*w (subringIdentity D (s 0 / s 1))^7 ≤ μ*w (lam D s)^7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have hL398: Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ w (s 0 / s 3)*w (subringIdentity D (s 0 / s 1))^7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc: smallerPairValuationRatio w s^2*Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := by
      rw [hL11]
      calc μ^2*Arithmetic.LevelSeven.maxWronskianRatio D w s = μ*(μ*Arithmetic.LevelSeven.maxWronskianRatio D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1*(μ*Arithmetic.LevelSeven.maxWronskianRatio D w s) := mul_le_mul_left hμ1 _
        _ = μ*Arithmetic.LevelSeven.maxWronskianRatio D w s := one_mul _
        _ ≤ μ*(w (s 0 / s 3)*w (subringIdentity D (s 0 / s 1))^7) := mul_le_mul_right               hL398 _
        _ = w (s 0 / s 3)*μ*w (subringIdentity D (s 0 / s 1))^7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := hL61
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) hL379, hL11, hab⟩
end TwoAdicBounds
end Arithmetic.FourTermFunctionFields
end
end
