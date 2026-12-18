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

/- P.M50023 · DirectionalValuations.RatFuncAlgebraMap -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w234427
theorem w214285 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h1: logLeNatAbs a = logLeNatAbs b)
    (h2: primrecSucc a = primrecSucc b): a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, neg_inj] at h1 h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2
theorem w295601 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  change -(ofLex (Multiplicative.toAdd x)+ofLex (Multiplicative.toAdd y)).2 = _
  simp only [Prod.snd_add]
  ring
theorem normRightCongrRight: primrecSucc (1: Γ) = 0 := by
  have h := w295601 (a := 1) (b := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega
theorem w234412 {a: Γ} (ha: a ≠ 0): primrecSucc a⁻¹ = -primrecSucc a := by
  have h := w295601 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, normRightCongrRight] at h
  omega
theorem w128126 {K: Type} [Field K] [IsAlgClosed K] (P: RatFunc K → Prop)
    (hc: ∀ c: K, c ≠ 0 → P (algebraMap K (RatFunc K) c))
    (hX: ∀ c: K, P (RatFunc.X - algebraMap K (RatFunc K) c))
    (hm: ∀ g h, g ≠ 0 → h ≠ 0 → P g → P h → P (g*h)) (hi: ∀ g, g ≠ 0 → P g → P g⁻¹) :
    ∀ g, g ≠ 0 → P g := by
  have hm' : ∀ g h, (g ≠ 0 ∧ P g) → (h ≠ 0 ∧ P h) → (g*h ≠ 0 ∧ P (g*h)) :=
    fun g h hg hh => ⟨mul_ne_zero hg.1 hh.1, hm g h hg.1 hh.1 hg.2 hh.2⟩
  have hp: ∀ p: K[X], p ≠ 0 → (algebraMap K[X] (RatFunc K) p ≠ 0 ∧
      P (algebraMap K[X] (RatFunc K) p)) := by
    intro p hp
    refine ⟨RatFunc.algebraMap_ne_zero hp, ?_⟩
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
      IsAlgClosed.card_roots_eq_natDegree, map_mul, map_multiset_prod, Multiset.map_map]
    have hl: Polynomial.leadingCoeff p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    refine (hm' _ _ ?_ ?_).2
    · rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact ⟨(map_ne_zero _).mpr hl, hc _ hl⟩
    · refine Multiset.prod_induction _ _ hm' ?_ ?_
      · simpa using hc 1 one_ne_zero
      · intro a ha
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
        have := hX c
        rw [RatFunc.algebraMap_eq_C] at this
        refine ⟨?_, by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using this⟩
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
  intro g hg
  rw [← RatFunc.num_div_denom g, div_eq_mul_inv]
  have hd := hp _ g.denom_ne_zero
  have hn := hp _ (RatFunc.num_ne_zero hg)
  exact hm _ _ hn.1 (inv_ne_zero hd.1) hn.2 (hi _ hd.1 hd.2)
theorem w897628 {K: Type} [Field K] [IsAlgClosed K] (c0: K) (g: RatFunc K) :
    ∃ a b, g = a^2+(RatFunc.X - algebraMap K (RatFunc K) c0)*b^2 := by
  set t := RatFunc.X - algebraMap K (RatFunc K) c0
  by_cases hg: g = 0
  · exact ⟨0, 0, by simp [hg]⟩
  refine w128126 (fun g => ∃ a b, g = a^2+t*b^2) ?_ ?_ ?_ ?_ g hg
  · intro c _
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    exact ⟨algebraMap K _ z, 0, by simp [← map_pow, hz]⟩
  · intro c
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c0 - c) two_pos
    refine ⟨algebraMap K _ z, 1, ?_⟩
    rw [← map_pow, hz, map_sub]
    ring
  · rintro g h - - ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a*a' - t*b*b', a*b' + a' * b, by ring⟩
  · rintro g hg ⟨a, b, rfl⟩
    refine ⟨a / (a^2+t*b^2), b / (a^2+t*b^2), ?_⟩
    field_simp
variable {K: Type} [Field K] [IsAlgClosed K] {D: Derivation K (RatFunc K) (RatFunc K)}
theorem v989340 (w: Valuation (RatFunc K) Γ) (c0: K) (g: RatFunc K) :
    ∃ a b, w (g - a^2 - (RatFunc.X - algebraMap K (RatFunc K) c0)*b^2) ≤ w 2*w g := by
  obtain ⟨a, b, hab⟩ := w897628 c0 g
  refine ⟨a, b, ?_⟩
  rw [show g - a^2 - (RatFunc.X - algebraMap K (RatFunc K) c0)*b^2 = 0 by rw [hab]; ring,
    map_zero]
  exact zero_le
omit [IsAlgClosed K] in
theorem w404632 (w: Valuation (RatFunc K) Γ) (t: RatFunc K) (e: ℤ) (he: e ≠ 0)
    (ht: primrecSucc (w t) = e) (hd: ∀ g, g ≠ 0 → e ∣ primrecSucc (w g)) (A B: RatFunc K) :
    w (A^2+t*B^2) = max (w A^2) (w t*w B^2) := by
  have hL3: primrecSucc (w 0) = 0 := by simp [primrecSucc]
  have hL8: t ≠ 0 := by
    rintro rfl
    exact he (ht.symm.trans hL3)
  by_cases hA: A = 0
  · simp [hA]
  by_cases hB: B = 0
  · simp [hB]
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB
  have ht' : w t ≠ 0 := (Valuation.ne_zero_iff w).mpr hL8
  have e1: w (A^2) = w A^2 := map_pow w A 2
  have e2: w (t*B^2) = w t*w B^2 := by rw [map_mul, map_pow]
  rw [← e1, ← e2]
  apply Valuation.map_add_of_distinct_val
  intro h
  have h' := congrArg primrecSucc h
  rw [e1, e2, pow_two, pow_two, w295601 hA' hA', w295601 ht' (mul_ne_zero hB' hB'),
    w295601 hB' hB', ht] at h'
  obtain ⟨k, hk⟩ := hd A hA
  obtain ⟨l, hl⟩ := hd B hB
  rw [hk, hl] at h'
  have h3: e*(2*k - 2*l - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact he h4
  · omega
omit [IsAlgClosed K] in
theorem w515331 (S: DualNumberInProof 2 K (RatFunc K) D) (hR: S.AlgOfSizeQuotOfSizeCondition) :
    ∃ s: RatFunc K, S.finsuppStrictBound s ≤ 1 ∧ ∀ c: K, 1 ≤ S.finsuppStrictBound (s - algebraMap K (RatFunc K) c) := by
  obtain ⟨s, hs, -⟩ := hR
  refine ⟨s, ?_, fun c => ?_⟩
  · have h := hs X
    rw [aeval_X] at h
    rw [h]
    refine Finset.sup_le fun n _ => ?_
    rw [coeff_X]
    split_ifs <;> simp
  · have h := hs (X - C c)
    rw [map_sub, aeval_X, aeval_C] at h
    rw [h]
    have h1: (1: ℕ) ∈ (X - C c: K[X]).support := by
      rw [mem_support_iff]
      simp [coeff_X]
    refine le_trans ?_ (Finset.le_sup h1)
    simp [coeff_X]
theorem v413367 (S: DualNumberInProof 2 K (RatFunc K) D) (hR: S.AlgOfSizeQuotOfSizeCondition) :
    ∃ a: K, ∀ c: K, S.finsuppStrictBound (RatFunc.X - algebraMap K (RatFunc K) a) ≤
      S.finsuppStrictBound (RatFunc.X - algebraMap K (RatFunc K) c) := by
  obtain ⟨s, hs1, hL2⟩ := w515331 S hR
  by_contra hL0
  push Not at hL0
  set w := S.finsuppStrictBound
  have hA: ∀ g: RatFunc K, g ≠ 0 → ∃ c: K, w (g - algebraMap K (RatFunc K) c) < w g := by
    refine w128126 _ ?_ ?_ ?_ ?_
    · intro c hc
      refine ⟨c, ?_⟩
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((map_ne_zero _).mpr hc))
    · intro b
      obtain ⟨c, hc⟩ := hL0 b
      refine ⟨c - b, ?_⟩
      rw [RingHom.map_sub, sub_sub_sub_cancel_right]
      exact hc
    · rintro g h hg0 w767044 ⟨c1, h1⟩ ⟨c2, h2⟩
      have hg: w g ≠ 0 := (Valuation.ne_zero_iff w).mpr hg0
      have hh: w h ≠ 0 := (Valuation.ne_zero_iff w).mpr w767044
      have e2: w (algebraMap K (RatFunc K) c2) = w h :=
        Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact h2)
      refine ⟨c1*c2, ?_⟩
      have hx: g*h - algebraMap K (RatFunc K) (c1*c2) =
          g*(h - algebraMap K (RatFunc K) c2) +
            algebraMap K (RatFunc K) c2*(g - algebraMap K (RatFunc K) c1) := by
        rw [map_mul]; ring
      rw [hx, map_mul w g h]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [map_mul]
        exact mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hg)
      · rw [map_mul, e2, mul_comm (w g)]
        exact mul_lt_mul_of_pos_left h1 (zero_lt_iff.mpr hh)
    · rintro g hg0 ⟨c, hc⟩
      have hg: w g ≠ 0 := (Valuation.ne_zero_iff w).mpr hg0
      have e: w (algebraMap K (RatFunc K) c) = w g :=
        Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hc)
      have hc0: algebraMap K (RatFunc K) c ≠ 0 := by
        intro h0
        rw [h0, map_zero] at e
        exact hg e.symm
      refine ⟨c⁻¹, ?_⟩
      have hx: g⁻¹ - algebraMap K (RatFunc K) c⁻¹ =
          (algebraMap K (RatFunc K) c - g)*(g⁻¹*(algebraMap K (RatFunc K) c)⁻¹) := by
        rw [map_inv₀]
        field_simp
      calc w (g⁻¹ - algebraMap K (RatFunc K) c⁻¹)
          = w (g - algebraMap K (RatFunc K) c)*((w g)⁻¹*(w g)⁻¹) := by
            rw [hx, map_mul, map_mul, map_inv₀, map_inv₀, e, Valuation.map_sub_swap]
        _ < w g*((w g)⁻¹*(w g)⁻¹) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr (mul_ne_zero (inv_ne_zero hg)
              (inv_ne_zero hg)))
        _ = w g⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul, map_inv₀]
  have hs0: s ≠ 0 := by
    rintro rfl
    have h := hL2 0
    simp at h
  obtain ⟨c, hc⟩ := hA s hs0
  exact absurd (lt_of_lt_of_le hc hs1) (not_lt.mpr (hL2 c))
theorem w565031 (w: Valuation (RatFunc K) Γ) (hD: D RatFunc.X = 1) (a: K)
    (ha: ∀ c: K, w (RatFunc.X - algebraMap K (RatFunc K) a) ≤
      w (RatFunc.X - algebraMap K (RatFunc K) c))
    (g: RatFunc K): w (D g*(RatFunc.X - algebraMap K (RatFunc K) a)) ≤ w g := by
  set t := RatFunc.X - algebraMap K (RatFunc K) a
  by_cases hg: g = 0
  · simp [hg]
  refine w128126 (fun g => w (D g*t) ≤ w g) ?_ ?_ ?_ ?_ g hg
  · intro c _
    rw [D.map_algebraMap, zero_mul, map_zero]
    exact zero_le
  · intro c
    simp only [map_sub, D.map_algebraMap, hD, sub_zero, one_mul]
    exact ha c
  · intro g h _ _ hg hh
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_mul, map_mul w g h]
    refine Valuation.map_add_le w ?_ ?_
    · rw [mul_assoc, map_mul]
      exact mul_le_mul_right hh _
    · rw [mul_assoc, map_mul, mul_comm (w g)]
      exact mul_le_mul_right hg _
  · intro g hg0 hg
    have hx: D g⁻¹*t = -((g⁻¹)^2*(D g*t)) := by
      rw [D.leibniz_inv, smul_eq_mul]
      ring
    rw [hx, Valuation.map_neg, map_mul, map_pow, map_inv₀]
    calc (w g)⁻¹^2*w (D g*t) ≤ (w g)⁻¹^2*w g := mul_le_mul_right hg _
      _ = (w g)⁻¹ := by
        rw [pow_two, mul_assoc, inv_mul_cancel₀ ((Valuation.ne_zero_iff w).mpr hg0), mul_one]
omit [IsAlgClosed K] in
theorem w887823 (w: Valuation (RatFunc K) Γ) (h2: w 2 < 1) (t: RatFunc K)
    (hL1: D t = 1) (hb: ∀ g, w (D g*t) ≤ w g) (A B: RatFunc K) :
    w (A^2+t*B^2) = max (w A^2) (w t*w B^2) := by
  have e1: w (A^2) = w A^2 := map_pow w A 2
  have e2: w (t*B^2) = w t*w B^2 := by rw [map_mul, map_pow]
  by_cases hL0: w A^2 = w t*w B^2
  · refine le_antisymm ?_ ?_
    · rw [← e1, ← e2]
      exact Valuation.map_add w _ _
    set M := max (w A^2) (w t*w B^2) with w357003
    have hM1: w A^2 = M := by rw [w357003, hL0, max_self]
    have hM2: w t*w B^2 = M := by rw [w357003, hL0, max_self]
    by_cases hL4: M = 0
    · rw [hL4]
      exact zero_le
    set e := A^2+t*B^2 with he
    have hL5: D e = 2*A*D A+B^2+2*t*B*D B := by
      simp only [he, pow_two, map_add, Derivation.leibniz, smul_eq_mul, hL1]
      ring
    have key: t*B^2 = D e*t - 2*(A*(D A*t)+t*B*(D B*t)) := by
      rw [hL5]
      ring
    have hL6: w (A*(D A*t)+t*B*(D B*t)) ≤ M := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul, ← hM1, pow_two]
        exact mul_le_mul_right (hb A) _
      · rw [map_mul, map_mul, ← hM2, pow_two, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hb B) _) _
    have hlt: w 2*M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr hL4) h2
    have hle: M ≤ max (w e) (w 2*M) := by
      calc M = w (t*B^2) := by rw [e2, hM2]
        _ ≤ max (w (D e*t)) (w (2*(A*(D A*t)+t*B*(D B*t)))) := by
          rw [key]
          exact Valuation.map_sub w _ _
        _ ≤ max (w e) (w 2*M) := by
          refine max_le_max (hb e) ?_
          rw [map_mul]
          exact mul_le_mul_right hL6 _
    rcases le_max_iff.mp hle with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)
  · rw [Valuation.map_add_of_distinct_val w (by rwa [e1, e2]), e1, e2]
theorem w377075 (S: DualNumberInProof 2 K (RatFunc K) D) (hR: S.AlgOfSizeQuotOfSizeCondition) (d: S.Dir) :
    ∃ t, MaxCondition_4 (S.w d) t := by
  obtain ⟨s, hs1, hL2⟩ := w515331 S hR
  set w := S.w d
  have hL3: primrecSucc (w 0) = 0 := by simp [primrecSucc]
  obtain ⟨c0, hc0⟩ : ∃ c0: K, primrecSucc (w (RatFunc.X - algebraMap K (RatFunc K) c0)) ≠ 0 := by
    by_contra hL0
    push Not at hL0
    have hz: ∀ g, g ≠ 0 → primrecSucc (w g) = 0 := by
      refine w128126 _ (fun c _ => S.const d c) hL0 ?_ ?_
      · intro g h hg hh e1 e2
        rw [map_mul, w295601 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff w).mpr hh),
          e1, e2, add_zero]
      · intro g hg e1
        rw [map_inv₀, w234412 ((Valuation.ne_zero_iff w).mpr hg), e1, neg_zero]
    have hw: ∀ g, w g = S.finsuppStrictBound g := by
      intro g
      by_cases hg: g = 0
      · simp [hg]
      exact w214285 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff _).mpr hg)
        (S.size d g) (by rw [hz g hg, S.hPrimrecSuccEqZero g])
    obtain ⟨c, hc⟩ := S.value d s (by rw [hw]; exact hs1)
    rw [hw] at hc
    exact absurd (hL2 c) (not_le.mpr hc)
  set e := primrecSucc (w (RatFunc.X - algebraMap K (RatFunc K) c0)) with he
  have hL7: ∀ c: K, e ∣ primrecSucc (w (RatFunc.X - algebraMap K (RatFunc K) c)) := by
    intro c
    have hx: RatFunc.X - algebraMap K (RatFunc K) c =
        (RatFunc.X - algebraMap K (RatFunc K) c0)+algebraMap K (RatFunc K) (c0 - c) := by
      rw [map_sub]; ring
    have hL0: w (RatFunc.X - algebraMap K (RatFunc K) c0) ≠
        w (algebraMap K (RatFunc K) (c0 - c)) := by
      intro h
      apply hc0
      rw [he, h]
      exact S.const d _
    rw [hx, Valuation.map_add_of_distinct_val w hL0]
    rcases max_choice (w (RatFunc.X - algebraMap K (RatFunc K) c0))
      (w (algebraMap K (RatFunc K) (c0 - c))) with h | h
    · rw [h]
    · rw [h, S.const d]
      exact dvd_zero _
  have hdvd: ∀ g, g ≠ 0 → e ∣ primrecSucc (w g) := by
    refine w128126 _ (fun c _ => by rw [S.const d c]; exact dvd_zero _) hL7 ?_ ?_
    · intro g h hg hh e1 e2
      rw [map_mul, w295601 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff w).mpr hh)]
      exact dvd_add e1 e2
    · intro g hg e1
      rw [map_inv₀, w234412 ((Valuation.ne_zero_iff w).mpr hg)]
      exact (dvd_neg).mpr e1
  refine ⟨RatFunc.X - algebraMap K (RatFunc K) c0, ?_, w404632 w _ e hc0 rfl hdvd,
    v989340 w c0⟩
  intro h
  apply hc0
  rw [he, h]
  exact hL3
end w234427
theorem w234427: w589376 := by
  intro K _ _ _ D S hD hR
  refine ⟨?_, fun d => w234427.w377075 S hR d⟩
  obtain ⟨a, ha⟩ := w234427.v413367 S hR
  have hL1: D (RatFunc.X - algebraMap K (RatFunc K) a) = 1 := by
    rw [map_sub, D.map_algebraMap, hD, sub_zero]
  have hb := w234427.w565031 S.finsuppStrictBound hD a ha
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  refine ⟨RatFunc.X - algebraMap K (RatFunc K) a,
    ⟨?_, w234427.w887823 S.finsuppStrictBound h2 _ hL1 hb, w234427.v989340 S.finsuppStrictBound a⟩, fun g => ?_⟩
  · intro h
    rw [h, map_zero] at hL1
    exact zero_ne_one hL1
  · rw [hL1, map_one, mul_one]
    exact hb g
end Arithmetic.LevelSeven
end
end

/- P.M63899 · DirectionalValuations.MapAddLeAcRfl -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w624800
theorem w246497 {x y: Γ} (h: x^2 ≤ y^2): x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h
theorem w084810 {x y M: Γ} (hx: x^2 ≤ M) (hy: y^2 ≤ M): x*y ≤ M := by
  refine w246497 ?_
  calc (x*y)^2 = x^2*y^2 := mul_pow x y 2
    _ ≤ M*M := mul_le_mul' hx hy
    _ = M^2 := (sq M).symm
theorem w345195 {c x y M: Γ} (hx: c*x^2 ≤ M) (hy: c*y^2 ≤ M) :
    c*x*y ≤ M := by
  refine w246497 ?_
  calc (c*x*y)^2 = (c*x^2)*(c*y^2) := by simp only [sq]; ac_rfl
    _ ≤ M*M := mul_le_mul' hx hy
    _ = M^2 := (sq M).symm
theorem w548029 {c x M: Γ} (hc: c ≤ 1) (hx: x ≤ M): c*x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
theorem w514313 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) :
    w (δ (g+h) - δ g - δ h) ≤ w 2*max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h
theorem w887742 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) :
    w (δ (g*h) - g*δ h - h*δ g) ≤ w 2*(w g*w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h
theorem w480173 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g: F) :
    w (δ (g^2) - g*δ g - g*δ g) ≤ w 2*w g^2 := by
  simpa only [sq] using w887742 hδ g g
theorem w485924 (hδ: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 2 - 2) ≤ w 2*w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime
def v231836 (δ: F → F) (t g a b r: F): F :=
  δ g - 2*a*δ a - 2*t*b*δ b - b^2*δ t - 2*δ r - 2*r
def val (δ: F → F) (t g a b r: F): F := a^2*t*b^2+(v231836 δ t g a b r / 2)^2
theorem w651501 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) {t g a b r: F} {M: Γ}
    (ha: w a^2 ≤ M) (hb: w t*w b^2 ≤ M) (hr: w r ≤ M)
    (hg: g = a^2+t*b^2+2*r): w (v231836 δ t g a b r) ≤ w 2*M := by
  subst hg
  have h21: w 2 ≤ 1 := h2.le
  have ha' : w (a^2) ≤ M := by rwa [map_pow]
  have hb' : w (t*b^2) ≤ M := by rwa [map_mul, map_pow]
  have hs: w (a^2+t*b^2) ≤ M := Valuation.map_add_le w ha' hb'
  have hL37: w (2*r) ≤ M := by rw [map_mul]; exact w548029 h21 hr
  have e: v231836 δ t (a^2+t*b^2+2*r) a b r =
      (δ (a^2+t*b^2+2*r) - δ (a^2+t*b^2) - δ (2*r)) +
      (δ (a^2+t*b^2) - δ (a^2) - δ (t*b^2)) +
      (δ (a^2) - a*δ a - a*δ a)+(δ (t*b^2) - t*δ (b^2) - b^2*δ t) +
      t*(δ (b^2) - b*δ b - b*δ b)+(δ (2*r) - 2*δ r - r*δ 2) +
      r*(δ 2 - 2) := by
    unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (w514313 hδ _ _).trans (by gcongr; exact max_le hs hL37)
  · exact (w514313 hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (w480173 hδ a).trans (by gcongr)
  · exact (w887742 hδ t (b^2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t*w (δ (b^2) - b*δ b - b*δ b) ≤ w t*(w 2*w b^2) := by
          gcongr; exact w480173 hδ b
      _ = w 2*(w t*w b^2) := mul_left_comm _ _ _
      _ ≤ w 2*M := by gcongr
  · exact (w887742 hδ 2 r).trans (by gcongr; exact w548029 h21 hr)
  · rw [map_mul]
    calc w r*w (δ 2 - 2) ≤ M*(w 2*w 2) := mul_le_mul' hr (w485924 hδ)
      _ = w 2*(w 2*M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2*M := by gcongr; exact w548029 h21 le_rfl
theorem w248529 (h2: w 2 < 1) (hL2: (2: F) ≠ 0) {t: F} (ht: MaxCondition_4 w t) (g: F) :
    ∃ a b r: F, g = a^2+t*b^2+2*r ∧ w a^2 ≤ w g ∧ w t*w b^2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp: 0 < w 2 := (Valuation.pos_iff w).2 hL2
  have hab: w (a^2+t*b^2) ≤ w g := by
    have: a^2+t*b^2 = g - (g - a^2 - t*b^2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (w548029 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a^2 - t*b^2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h
theorem w246147 {x y M: Γ} (hx: x^2 ≤ M) (hy: y^2 ≤ M): max x y^2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem w972178 {c x y M: Γ} (hx: c*x^2 ≤ M) (hy: c*y^2 ≤ M) :
    c*max x y^2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem v325187 {c E: F} {X M: Γ} (h: w E ≤ w 2*X) (hc: w c*X ≤ M) :
    w (c*E) ≤ w 2*M := by
  rw [map_mul]
  calc w c*w E ≤ w c*(w 2*X) := by gcongr
    _ = w 2*(w c*X) := mul_left_comm _ _ _
    _ ≤ w 2*M := by gcongr
theorem w757464 (h2: w 2 < 1) (hL2: (2: F) ≠ 0) {t: F} (ht: MaxCondition_4 w t) {a' b' r x y s: F}
    {M: Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t*w b' ^ 2 ≤ M) (hr: w r ≤ M)
    (hr' : w (r+s+a' * x+t*b' * y) ≤ M) (hxy: x^2+t*y^2 = 2*s) :
    w x^2 ≤ w 2*M ∧ w t*w y^2 ≤ w 2*M ∧ w s ≤ M := by
  have hp: 0 < w 2 := (Valuation.pos_iff w).2 hL2
  have hN2: max (w x^2) (w t*w y^2) = w 2*w s := by
    rw [← ht.2.1, hxy, map_mul]
  have hL25: w s ≤ max M (max (w a' * w x) (w t*w b' * w y)) := by
    have: s = (r+s+a' * x+t*b' * y) - r - a' * x - t*b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hL27: max (w a' * w x) (w t*w b' * w y)^2 ≤ M*(w 2*w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t*w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t*w b' * w y)^2 = (w t*w b' ^ 2)*(w t*w y^2) := by
            simp only [sq]; ac_rfl
        _ ≤ M*_ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x)^2 = w a' ^ 2*w x^2 := mul_pow _ _ _
        _ ≤ M*_ := mul_le_mul' ha' (le_max_left _ _)
  have hNM: w 2*w s ≤ w 2*M := by
    set c := max (w a' * w x) (w t*w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact hL25.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := hL25.trans (max_le h le_rfl)
      have key: c*c ≤ c*(w 2*M) := by
        calc c*c = c^2 := (sq c).symm
          _ ≤ M*(w 2*w s) := hL27
          _ ≤ M*(w 2*c) := by gcongr
          _ = c*(w 2*M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2*w s ≤ w 2*c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc: c ≤ w 2*M := le_of_mul_le_mul_left key h0
        calc w 2*w s ≤ w 2*c := by gcongr
          _ ≤ w 2*(w 2*M) := by gcongr
          _ ≤ w 2*M := by gcongr; exact w548029 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩
theorem w141970 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) {t g a' b' r x y s: F} {M: Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t*w b' ^ 2 ≤ M) (hr: w r ≤ M)
    (hx: w x^2 ≤ w 2*M) (hy: w t*w y^2 ≤ w 2*M) (hs: w s ≤ M)
    (hxy: x^2+t*y^2 = 2*s) :
    w (v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r+s+a' * x+t*b' * y)
      - 2*(a' * x+t*b' * y)) ≤ w 2*(w 2*M) := by
  have h21: w 2 ≤ 1 := h2.le
  have hM: w 2*M ≤ M := w548029 h21 le_rfl
  have hL15: w x^2 ≤ M := hx.trans hM
  have hL14: w t*w y^2 ≤ M := hy.trans hM
  have hax: w a' * w x ≤ M := w084810 ha' hL15
  have hby: w t*w b' * w y ≤ M := w345195 hb' hL14
  have hm: max (w a') (w x)^2 ≤ M := w246147 ha' hL15
  have hm' : w t*max (w b') (w y)^2 ≤ M := w972178 hb' hL14
  have hL28: δ (x^2+t*y^2) = δ (2*s) := congrArg δ hxy
  have e: v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r+s+a' * x+t*b' * y)
      - 2*(a' * x+t*b' * y) =
      (δ (x^2) - x*δ x - x*δ x)+t*(δ (y^2) - y*δ y - y*δ y) +
      (δ (t*y^2) - t*δ (y^2) - y^2*δ t) +
      (δ (x^2+t*y^2) - δ (x^2) - δ (t*y^2))+(-s)*(δ 2 - 2) +
      (-1)*(δ (2*s) - 2*δ s - s*δ 2) +
      (-(2*(a' + x)))*(δ (a' + x) - δ a' - δ x) +
      (-(2*t*(b' + y)))*(δ (b' + y) - δ b' - δ y) +
      2*(δ (r+s+a' * x+t*b' * y) - δ (r+s+a' * x) - δ (t*b' * y)) +
      2*(δ (r+s+a' * x) - δ (r+s) - δ (a' * x))+2*(δ (r+s) - δ r - δ s) +
      2*(δ (a' * x) - a' * δ x - x*δ a') +
      2*(δ (t*b' * y) - t*b' * δ y - y*δ (t*b')) +
      (2*y)*(δ (t*b') - t*δ b' - b' * δ t) := by
    unfold v231836; linear_combination (-1: F)*hL28
  rw [e]
  have hrs: w (r+s) ≤ M := Valuation.map_add_le w hr hs
  have hL21: w (a' * x) ≤ M := by rwa [map_mul]
  have hL34: w (r+s+a' * x) ≤ M := Valuation.map_add_le w hrs hL21
  have hL39: w (t*b' * y) ≤ M := by rwa [map_mul, map_mul]
  have w503105: ∀ {X: Γ}, X ≤ M → w 2*X ≤ w 2*M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (w480173 hδ x).trans (by gcongr)
  · exact v325187 (w480173 hδ y) hy
  · exact (w887742 hδ t (y^2)).trans (by rw [map_pow]; gcongr)
  · exact (w514313 hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine v325187 (w485924 hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine v325187 (w887742 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact w084810 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine w345195 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hL34 hL39))
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hrs hL21))
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hr hs))
  · exact v325187 (w887742 hδ _ _) (w503105 hax)
  · refine v325187 (w887742 hδ _ _) (w503105 ?_)
    rwa [map_mul]
  · refine v325187 (w887742 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y*(w t*w b') = w t*w b' * w y := mul_comm _ _
      _ ≤ M := hby
section sizes
variable {X Y M c: Γ}
theorem w456038 (hX: X ≤ M) (hY: Y ≤ M): c*X*Y ≤ c*M^2 := by
  rw [sq, ← mul_assoc]; gcongr
theorem w475049 (hX: X ≤ M) (hY: Y ≤ c*M): X*Y ≤ c*M^2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)
theorem w303567 (hX: X ≤ c*M) (hY: Y ≤ M): X*Y ≤ c*M^2 := by
  rw [mul_comm]; exact w475049 hY hX
theorem w824431 (hc: c ≤ 1) (hX: X ≤ M) (hY: Y ≤ c*M): c*X*Y ≤ c*M^2 :=
  w456038 hX (hY.trans (w548029 hc le_rfl))
theorem w353047 (hc: c ≤ 1) (hX: X ≤ c*M) (hY: Y ≤ c*M): X*Y ≤ c*M^2 :=
  w475049 (hX.trans (w548029 hc le_rfl)) hY
end sizes
theorem w524889 (hL2: (2: F) ≠ 0) {z: F} {M: Γ} (h: w z ≤ w 2*M): w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hL2), mul_comm]; exact h
theorem v584265 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) (hL2: (2: F) ≠ 0) {t: F} (ht: MaxCondition_4 w t)
    {g a b r a' b' r' : F} {M: Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t*w b' ^ 2 ≤ M) (hr: w r ≤ M) (hr' : w r' ≤ M)
    (hg: g = a^2+t*b^2+2*r) (hg' : g = a' ^ 2+t*b' ^ 2+2*r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2*M^2 := by
  have h21: w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r+s+a' * x+t*b' * y := ⟨r' - r - a' * x - t*b' * y, by ring⟩
  have hxy: x^2+t*y^2 = 2*s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := w757464 h2 hL2 ht ha' hb' hr hr' hxy
  have hε0 := w141970 hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := w651501 hδ h2 ha' hb' hr' hg'
  have hM: w 2*M ≤ M := w548029 h21 le_rfl
  have hL15: w x^2 ≤ M := hx.trans hM
  have hL14: w t*w y^2 ≤ M := hy.trans hM
  have hax: w a' * w x ≤ M := w084810 ha' hL15
  have hby: w t*w b' * w y ≤ M := w345195 hb' hL14
  have hu: w (a' * x+t*b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t g (a' + x) (b' + y) r =
      v231836 δ t g a' b' (r+s+a' * x+t*b' * y)+2*(a' * x+t*b' * y)+ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε: w (ε / 2) ≤ w 2*M := by
    refine w524889 hL2 ?_
    have: v231836 δ t g (a' + x) (b' + y) r - v231836 δ t g a' b' (r+s+a' * x+t*b' * y)
      - 2*(a' * x+t*b' * y) = ε := by rw [w359727]; ring
    rwa [this] at hε0
  rw [w359727]
  generalize v231836 δ t g a' b' (r+s+a' * x+t*b' * y) = D at hD0 ⊢
  have hD: w (D / 2) ≤ M := w524889 hL2 hD0
  have key: w (2*(D / 2)*(a' * x+t*b' * y)+2*(D / 2)*(ε / 2)+a' ^ 2*x^2 +
      2*(a' * x)*(t*b' * y)+(t*b' ^ 2)*(t*y^2) +
      2*(a' * x+t*b' * y)*(ε / 2)+(ε / 2)^2 +
      2*a' ^ 2*(t*b' * y)+2*(a' * x)*(t*b' ^ 2)+2*(a' * x)*(t*b' * y) +
      a' ^ 2*(t*y^2)+x^2*(t*b' ^ 2)+x^2*(t*y^2) +
      2*(a' * x)*(t*b' * y)+2*(a' * x)*(t*y^2)+2*(t*b' * y)*x^2)
      ≤ w 2*M^2 := by
    have hb2: w t*w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hD hu
    · rw [map_mul, map_mul]; exact w824431 h21 hD hε
    · simp only [map_mul, map_pow]; exact w475049 ha' hx
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w475049 hb2 hy
    · rw [map_mul, map_mul]; exact w824431 h21 hu hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
    · simp only [map_mul, map_pow]; exact w456038 ha' hby
    · simp only [map_mul, map_pow]; exact w456038 hax hb2
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w475049 ha' hy
    · simp only [map_mul, map_pow]; exact w303567 hx hb2
    · simp only [map_mul, map_pow]; exact w353047 h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact w456038 hax hby
    · simp only [map_mul, map_pow]; exact w824431 h21 hax hy
    · simp only [map_mul, map_pow]; exact w824431 h21 hby hx
  convert key using 2
  field_simp
  ring
theorem w140935 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (x: F): w (δ (-x)+δ x) ≤ w 2*w x := by
  have h0: δ 0 = 0 := by
    have := w887742 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := w514313 hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring
theorem ad (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) {t g h a1 w747348 r1 a2 hL0 r2: F} {M: Γ}
    (hL4: w a1^2 ≤ M) (hb1: w t*w w747348^2 ≤ M) (hr1: w r1 ≤ M)
    (hL3: w a2^2 ≤ M) (hb2: w t*w hL0^2 ≤ M) (hL1: w r2 ≤ M) :
    w (v231836 δ t (g+h) (a1+a2) (w747348+hL0) (r1+r2 + -(a1*a2+t*w747348*hL0)) -
      (δ (g+h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 hL0 r2 -
      2*(a1*a2+t*w747348*hL0)) ≤ w 2*(w 2*M) := by
  have h21: w 2 ≤ 1 := h2.le
  have hm: max (w a1) (w a2)^2 ≤ M := w246147 hL4 hL3
  have hm' : w t*max (w w747348) (w hL0)^2 ≤ M := w972178 hb1 hb2
  have hL9: w a1*w a2 ≤ M := w084810 hL4 hL3
  have hL10: w t*w w747348*w hL0 ≤ M := w345195 hb1 hb2
  have hL26: w (a1*a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t*w747348*hL0) ≤ M := by rwa [map_mul, map_mul]
  have hp: w (a1*a2+t*w747348*hL0) ≤ M := Valuation.map_add_le w hL26 hbb'
  have hL6: w (r1+r2) ≤ M := Valuation.map_add_le w hr1 hL1
  have w503105: ∀ {X: Γ}, X ≤ M → w 2*X ≤ w 2*M := fun h => by gcongr
  have e: v231836 δ t (g+h) (a1+a2) (w747348+hL0) (r1+r2 + -(a1*a2+t*w747348*hL0)) -
      (δ (g+h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 hL0 r2 -
      2*(a1*a2+t*w747348*hL0) =
      (-(2*(a1+a2)))*(δ (a1+a2) - δ a1 - δ a2) +
      (-(2*t*(w747348+hL0)))*(δ (w747348+hL0) - δ w747348 - δ hL0) +
      (-2)*(δ (r1+r2) - δ r1 - δ r2)+2*(δ (a1*a2) - a1*δ a2 - a2*δ a1) +
      (2*hL0)*(δ (t*w747348) - t*δ w747348 - w747348*δ t) +
      2*(δ (t*w747348*hL0) - t*w747348*δ hL0 - hL0*δ (t*w747348)) +
      2*(δ (a1*a2+t*w747348*hL0) - δ (a1*a2) - δ (t*w747348*hL0)) +
      (-2)*(δ (-(a1*a2+t*w747348*hL0))+δ (a1*a2+t*w747348*hL0)) +
      (-2)*(δ (r1+r2 + -(a1*a2+t*w747348*hL0)) - δ (r1+r2) -
        δ (-(a1*a2+t*w747348*hL0))) := by
    unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact w084810 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine w345195 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg]; exact w503105 (max_le hr1 hL1)
  · exact v325187 (w887742 hδ _ _) (w503105 hL9)
  · refine v325187 (w887742 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w hL0*(w t*w w747348) = w t*w w747348*w hL0 := mul_comm _ _
      _ ≤ M := hL10
  · refine v325187 (w887742 hδ _ _) (w503105 ?_)
    rwa [map_mul]
  · exact v325187 (w514313 hδ _ _) (w503105 (max_le hL26 hbb'))
  · refine v325187 (w140935 hδ _) ?_
    rw [Valuation.map_neg]; exact w503105 hp
  · refine v325187 (w514313 hδ _ _) ?_
    rw [Valuation.map_neg]; exact w503105 (max_le hL6 (by rwa [Valuation.map_neg]))
theorem w420974 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) (hL2: (2: F) ≠ 0) {t g h a1 w747348 r1 a2 hL0 r2: F}
    {M: Γ} (hL4: w a1^2 ≤ M) (hb1: w t*w w747348^2 ≤ M) (hr1: w r1 ≤ M)
    (hL3: w a2^2 ≤ M) (hb2: w t*w hL0^2 ≤ M) (hL1: w r2 ≤ M)
    (hg: g = a1^2+t*w747348^2+2*r1) (hh: h = a2^2+t*hL0^2+2*r2) :
    w (val δ t (g+h) (a1+a2) (w747348+hL0) (r1+r2 + -(a1*a2+t*w747348*hL0)) -
      val δ t g a1 w747348 r1 - val δ t h a2 hL0 r2 - g*h - ((δ (g+h) - δ g - δ h) / 2)^2) ≤
      w 2*M^2 := by
  have h21: w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 hL4 hb1 hr1 hL3 hb2 hL1
  have hD1 := w651501 hδ h2 hL4 hb1 hr1 hg
  have hL13 := w651501 hδ h2 hL3 hb2 hL1 hh
  have hL5: ∀ {a b r: F}, w a^2 ≤ M → w t*w b^2 ≤ M → w r ≤ M →
      w (a^2+t*b^2+2*r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact w548029 h21 hr)
  have hL12: w (δ (g+h) - δ g - δ h) ≤ w 2*M := (w514313 hδ g h).trans (by
    gcongr; exact max_le (hg ▸ hL5 hL4 hb1 hr1) (hh ▸ hL5 hL3 hb2 hL1))
  have hL9: w a1*w a2 ≤ M := w084810 hL4 hL3
  have hL10: w t*w w747348*w hL0 ≤ M := w345195 hb1 hb2
  have hp: w (a1*a2+t*w747348*hL0) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t (g+h) (a1+a2) (w747348+hL0) (r1+r2 + -(a1*a2+t*w747348*hL0)) =
      (δ (g+h) - δ g - δ h)+v231836 δ t g a1 w747348 r1+v231836 δ t h a2 hL0 r2 +
      2*(a1*a2+t*w747348*hL0)+ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε: w (ε / 2) ≤ w 2*M := by
    refine w524889 hL2 ?_
    have: v231836 δ t (g+h) (a1+a2) (w747348+hL0) (r1+r2 + -(a1*a2+t*w747348*hL0)) -
      (δ (g+h) - δ g - δ h) - v231836 δ t g a1 w747348 r1 - v231836 δ t h a2 hL0 r2 -
      2*(a1*a2+t*w747348*hL0) = ε := by rw [w359727]; ring
    rwa [this] at hE
  rw [w359727]
  generalize v231836 δ t g a1 w747348 r1 = D1 at hD1 ⊢
  generalize v231836 δ t h a2 hL0 r2 = D2 at hL13 ⊢
  generalize δ (g+h) - δ g - δ h = Z at hL12 ⊢
  subst hg hh
  have hα := w524889 hL2 hL12
  have he1 := w524889 hL2 hD1
  have hL11 := w524889 hL2 hL13
  have key: w (2*(Z / 2)*(D1 / 2)+2*(Z / 2)*(D2 / 2) +
      2*(Z / 2)*(a1*a2+t*w747348*hL0)+2*(Z / 2)*(ε / 2)+2*(D1 / 2)*(D2 / 2) +
      2*(D1 / 2)*(a1*a2+t*w747348*hL0)+2*(D1 / 2)*(ε / 2) +
      2*(D2 / 2)*(a1*a2+t*w747348*hL0)+2*(D2 / 2)*(ε / 2) +
      2*(a1*a2+t*w747348*hL0)*(ε / 2)+(ε / 2)^2 +
      2*a1^2*(t*w747348*hL0)+2*a2^2*(t*w747348*hL0)+2*(a1*a2)*(t*w747348^2) +
      2*(a1*a2)*(t*hL0^2)+2*(a1*a2)*(t*w747348*hL0) +
      2*(a1*a2)*(t*w747348*hL0)+2*(a1*a2)*(t*w747348*hL0) +
      2*(-r2)*a1^2+2*(-r2)*(t*w747348^2)+2*(-r1)*a2^2 +
      2*(-r1)*(t*hL0^2)+2*(-(2*r1))*r2) ≤ w 2*M^2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hα he1
    · rw [map_mul, map_mul]; exact w456038 hα hL11
    · rw [map_mul, map_mul]; exact w456038 hα hp
    · rw [map_mul, map_mul]; exact w824431 h21 hα hε
    · rw [map_mul, map_mul]; exact w456038 he1 hL11
    · rw [map_mul, map_mul]; exact w456038 he1 hp
    · rw [map_mul, map_mul]; exact w824431 h21 he1 hε
    · rw [map_mul, map_mul]; exact w456038 hL11 hp
    · rw [map_mul, map_mul]; exact w824431 h21 hL11 hε
    · rw [map_mul, map_mul]; exact w824431 h21 hp hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
    · simp only [map_mul, map_pow]; exact w456038 hL4 hL10
    · simp only [map_mul, map_pow]; exact w456038 hL3 hL10
    · simp only [map_mul, map_pow]; exact w456038 hL9 hb1
    · simp only [map_mul, map_pow]; exact w456038 hL9 hb2
    · simp only [map_mul]; exact w456038 hL9 hL10
    · simp only [map_mul]; exact w456038 hL9 hL10
    · simp only [map_mul]; exact w456038 hL9 hL10
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hL1 hL4
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hL1 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hr1 hL3
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact w456038 hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact w456038 (w548029 h21 hr1) hL1
  convert key using 2
  field_simp
  ring
theorem w563822 {t a1 w747348 r1 a2 hL0 r2: F} {w064955 M2: Γ}
    (hL4: w a1^2 ≤ w064955) (hb1: w t*w w747348^2 ≤ w064955) (hr1: w r1 ≤ w064955)
    (hL3: w a2^2 ≤ M2) (hb2: w t*w hL0^2 ≤ M2) (hL1: w r2 ≤ M2) :
    w (a1*a2)^2 ≤ w064955*M2 ∧ w (t*w747348*hL0)^2 ≤ w064955*M2 ∧
    w (a1*a2+t*w747348*hL0)^2 ≤ w064955*M2 ∧ w t*w (a1*hL0)^2 ≤ w064955*M2 ∧
    w t*w (a2*w747348)^2 ≤ w064955*M2 ∧ w t*w (a1*hL0+a2*w747348)^2 ≤ w064955*M2 ∧
    w (a1^2+t*w747348^2) ≤ w064955 ∧ w (a2^2+t*hL0^2) ≤ M2 ∧
    w (a1*a2*(t*w747348*hL0)) ≤ w064955*M2 ∧
    w (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
      -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) ≤ w064955*M2 := by
  have hu2: w (a1*a2)^2 ≤ w064955*M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' hL4 hL3
  have hL7: w (t*w747348*hL0)^2 ≤ w064955*M2 := by
    rw [map_mul, map_mul]
    calc (w t*w w747348*w hL0)^2 = (w t*w w747348^2)*(w t*w hL0^2) := by
          simp only [sq]; ac_rfl
      _ ≤ w064955*M2 := mul_le_mul' hb1 hb2
  have hL8: w t*w (a1*hL0)^2 ≤ w064955*M2 := by
    rw [map_mul, mul_pow]
    calc w t*(w a1^2*w hL0^2) = w a1^2*(w t*w hL0^2) := mul_left_comm _ _ _
      _ ≤ w064955*M2 := mul_le_mul' hL4 hb2
  have hn2: w t*w (a2*w747348)^2 ≤ w064955*M2 := by
    rw [map_mul, mul_pow, mul_comm w064955]
    calc w t*(w a2^2*w w747348^2) = w a2^2*(w t*w w747348^2) := mul_left_comm _ _ _
      _ ≤ M2*w064955 := mul_le_mul' hL3 hb1
  have hS: ∀ {a b: F} {N: Γ}, w a^2 ≤ N → w t*w b^2 ≤ N → w (a^2+t*b^2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY: w (a1*a2*(t*w747348*hL0)) ≤ w064955*M2 := by rw [map_mul]; exact w084810 hu2 hL7
  have hL6: w (r1*r2) ≤ w064955*M2 := by rw [map_mul]; exact mul_le_mul' hr1 hL1
  refine ⟨hu2, hL7, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (w246147 hu2 hL7), hL8, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (w972178 hL8 hn2), hS hL4 hb1, hS hL3 hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w hL6 hL6)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS hL3 hb2)
  · rw [map_mul, mul_comm w064955]; exact mul_le_mul' hL1 (hS hL4 hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY
theorem w330328 {A B M: Γ} (e: A = w 2*B) (h: B ≤ M): A ≤ w 2*M := by
  rw [e]; gcongr
theorem w457948 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) {t g h a1 w747348 r1 a2 hL0 r2: F} {w064955 M2: Γ}
    (hL4: w a1^2 ≤ w064955) (hb1: w t*w w747348^2 ≤ w064955) (hr1: w r1 ≤ w064955)
    (hL3: w a2^2 ≤ M2) (hb2: w t*w hL0^2 ≤ M2) (hL1: w r2 ≤ M2)
    (hg: g = a1^2+t*w747348^2+2*r1) (hh: h = a2^2+t*hL0^2+2*r2) :
    w (v231836 δ t (g*h) (a1*a2+t*w747348*hL0) (a1*hL0+a2*w747348)
      (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) -
      (δ (g*h) - g*δ h - h*δ g) - g*v231836 δ t h a2 hL0 r2 - h*v231836 δ t g a1 w747348 r1) ≤
      w 2*(w 2*(w064955*M2)) := by
  have h21: w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hL7, w773225, hL8, hn2, w924906, hS1, hS2, hY, -⟩ := w563822 hL4 hb1 hr1 hL3 hb2 hL1
  have huv: w (a1*a2)*w (t*w747348*hL0) ≤ w064955*M2 := w084810 hu2 hL7
  have hL6: w (r1*r2) ≤ w064955*M2 := by rw [map_mul]; exact mul_le_mul' hr1 hL1
  have hX1: w (r1*(a2^2+t*hL0^2)) ≤ w064955*M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2: w (r2*(a1^2+t*w747348^2)) ≤ w064955*M2 := by
    rw [map_mul, mul_comm w064955]; exact mul_le_mul' hL1 hS1
  have hL23: w (r1*r2+r1*r2) ≤ w064955*M2 := Valuation.map_add_le w hL6 hL6
  have hL32: w (a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0)) ≤ w064955*M2 :=
    Valuation.map_add_le w hY hY
  have hL24 := Valuation.map_add_le w hX1 hX2
  have hL40 := Valuation.map_add_le w hL24 hL23
  have hL30: w (-(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) ≤ w064955*M2 := by
    rwa [Valuation.map_neg]
  have w503105: ∀ {X: Γ}, X ≤ w064955*M2 → w 2*X ≤ w 2*(w064955*M2) := fun h => by gcongr
  have hL41: w (t*w747348)*w hL0 = w (t*w747348*hL0) := (map_mul w _ _).symm
  have e: v231836 δ t (g*h) (a1*a2+t*w747348*hL0) (a1*hL0+a2*w747348)
      (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) -
      (δ (g*h) - g*δ h - h*δ g) - g*v231836 δ t h a2 hL0 r2 - h*v231836 δ t g a1 w747348 r1 =
      2*(2*(r1*r2))+2*(2*(a1*a2*(t*w747348*hL0))) +
      (-(2*(a1*a2+t*w747348*hL0))) *
        (δ (a1*a2+t*w747348*hL0) - δ (a1*a2) - δ (t*w747348*hL0)) +
      (-(2*(a1*a2+t*w747348*hL0)))*(δ (a1*a2) - a1*δ a2 - a2*δ a1) +
      (-(2*(a1*a2+t*w747348*hL0)))*(δ (t*w747348*hL0) - t*w747348*δ hL0 - hL0*δ (t*w747348)) +
      (-(2*(a1*a2+t*w747348*hL0)*hL0))*(δ (t*w747348) - t*δ w747348 - w747348*δ t) +
      (-(2*t*(a1*hL0+a2*w747348)))*(δ (a1*hL0+a2*w747348) - δ (a1*hL0) - δ (a2*w747348)) +
      (-(2*t*(a1*hL0+a2*w747348)))*(δ (a1*hL0) - a1*δ hL0 - hL0*δ a1) +
      (-(2*t*(a1*hL0+a2*w747348)))*(δ (a2*w747348) - a2*δ w747348 - w747348*δ a2) +
      (-2)*(δ (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) -
        δ (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2)) -
        δ (-(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0)))) +
      (-2)*(δ (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2)) -
        δ (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)) - δ (r1*r2+r1*r2)) +
      (-2)*(δ (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)) -
        δ (r1*(a2^2+t*hL0^2)) - δ (r2*(a1^2+t*w747348^2))) +
      (-2)*(δ (r1*(a2^2+t*hL0^2)) - r1*δ (a2^2+t*hL0^2) -
        (a2^2+t*hL0^2)*δ r1) +
      (-(2*r1))*(δ (a2^2+t*hL0^2) - δ (a2^2) - δ (t*hL0^2)) +
      (-(2*r1))*(δ (a2^2) - a2*δ a2 - a2*δ a2) +
      (-(2*r1))*(δ (t*hL0^2) - t*δ (hL0^2) - hL0^2*δ t) +
      (-(2*r1*t))*(δ (hL0^2) - hL0*δ hL0 - hL0*δ hL0) +
      (-2)*(δ (r2*(a1^2+t*w747348^2)) - r2*δ (a1^2+t*w747348^2) -
        (a1^2+t*w747348^2)*δ r2) +
      (-(2*r2))*(δ (a1^2+t*w747348^2) - δ (a1^2) - δ (t*w747348^2)) +
      (-(2*r2))*(δ (a1^2) - a1*δ a1 - a1*δ a1) +
      (-(2*r2))*(δ (t*w747348^2) - t*δ (w747348^2) - w747348^2*δ t) +
      (-(2*r2*t))*(δ (w747348^2) - w747348*δ w747348 - w747348*δ w747348) +
      (-2)*(δ (r1*r2+r1*r2) - δ (r1*r2) - δ (r1*r2)) +
      (-(2*2))*(δ (r1*r2) - r1*δ r2 - r2*δ r1) +
      (-2)*(δ (-(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) +
        δ (a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) +
      2*(δ (a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0)) - δ (a1*a2*(t*w747348*hL0)) -
        δ (a1*a2*(t*w747348*hL0))) +
      (2*2)*(δ (a1*a2*(t*w747348*hL0)) - a1*a2*δ (t*w747348*hL0) -
        t*w747348*hL0*δ (a1*a2)) +
      (2*2*(a1*a2))*(δ (t*w747348*hL0) - t*w747348*δ hL0 - hL0*δ (t*w747348)) +
      (2*2*(a1*a2)*hL0)*(δ (t*w747348) - t*δ w747348 - w747348*δ t) +
      (2*2*(t*w747348*hL0))*(δ (a1*a2) - a1*δ a2 - a2*δ a1) := by
    subst hg hh; unfold v231836; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 (w246147 hu2 hL7)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 hu2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 hL7))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w084810 w773225 hL7))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 (w972178 hL8 hn2)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 hL8))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w345195 w924906 hn2))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hL40 hL30))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hL24 hL23))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow]: w (a2^2) ≤ M2) (by rwa [map_mul,
    map_pow]: w (t*hL0^2) ≤ M2))))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hL3))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hL1 hS1).trans_eq (mul_comm _ _)))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hL1 (max_le (by rwa [map_pow]: w (a1^2) ≤ w064955) (by rwa [map_mul,
    map_pow]: w (t*w747348^2) ≤ w064955))).trans_eq (mul_comm _ _)))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hL1 hL4).trans_eq (mul_comm _ _)))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hL1 hb1).trans_eq (mul_comm _ _)))
  · exact v325187 (w480173 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hL1 hb1).trans_eq (mul_comm _ _)))
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hL6 hL6))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 (mul_le_mul' hr1 hL1)))
  · exact v325187 (w140935 hδ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) hL32)
  · exact v325187 (w514313 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
  · exact v325187 (w887742 hδ _ _) (w330328 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (w548029 h21 huv))
theorem w708584 (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (h2: w 2 < 1) (hL2: (2: F) ≠ 0) {t g h a1 w747348 r1 a2 hL0 r2: F}
    {w064955 M2: Γ} (hL4: w a1^2 ≤ w064955) (hb1: w t*w w747348^2 ≤ w064955) (hr1: w r1 ≤ w064955)
    (hL3: w a2^2 ≤ M2) (hb2: w t*w hL0^2 ≤ M2) (hL1: w r2 ≤ M2)
    (hg: g = a1^2+t*w747348^2+2*r1) (hh: h = a2^2+t*hL0^2+2*r2) :
    w (val δ t (g*h) (a1*a2+t*w747348*hL0) (a1*hL0+a2*w747348)
      (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) -
      g^2*val δ t h a2 hL0 r2 - h^2*val δ t g a1 w747348 r1 -
      ((δ (g*h) - g*δ h - h*δ g) / 2)^2) ≤ w 2*(w064955*M2)^2 := by
  have h21: w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hL7, -, hL8, hn2, -, hS1, hS2, hY, -⟩ := w563822 hL4 hb1 hr1 hL3 hb2 hL1
  have hE := w457948 (g := g) (h := h) hδ h2 hL4 hb1 hr1 hL3 hb2 hL1 hg hh
  have hD1 := w651501 hδ h2 hL4 hb1 hr1 hg
  have hL13 := w651501 hδ h2 hL3 hb2 hL1 hh
  have hL5: ∀ {a b r: F} {N: Γ}, w a^2 ≤ N → w t*w b^2 ≤ N → w r ≤ N →
      w (a^2+t*b^2+2*r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact w548029 h21 hr)
  have hL33: w g ≤ w064955 := hg ▸ hL5 hL4 hb1 hr1
  have hL31: w h ≤ M2 := hh ▸ hL5 hL3 hb2 hL1
  have hL12: w (δ (g*h) - g*δ h - h*δ g) ≤ w 2*(w064955*M2) :=
    (w887742 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, w359727⟩ : ∃ ε, v231836 δ t (g*h) (a1*a2+t*w747348*hL0) (a1*hL0+a2*w747348)
      (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) =
      (δ (g*h) - g*δ h - h*δ g)+g*v231836 δ t h a2 hL0 r2+h*v231836 δ t g a1 w747348 r1+ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε: w (ε / 2) ≤ w 2*(w064955*M2) := by
    refine w524889 hL2 ?_
    have: v231836 δ t (g*h) (a1*a2+t*w747348*hL0) (a1*hL0+a2*w747348)
      (r1*(a2^2+t*hL0^2)+r2*(a1^2+t*w747348^2)+(r1*r2+r1*r2) +
        -(a1*a2*(t*w747348*hL0)+a1*a2*(t*w747348*hL0))) -
      (δ (g*h) - g*δ h - h*δ g) - g*v231836 δ t h a2 hL0 r2 - h*v231836 δ t g a1 w747348 r1 = ε := by
      rw [w359727]; ring
    rwa [this] at hE
  rw [w359727]
  generalize v231836 δ t g a1 w747348 r1 = D1 at hD1 ⊢
  generalize v231836 δ t h a2 hL0 r2 = D2 at hL13 ⊢
  generalize δ (g*h) - g*δ h - h*δ g = Z at hL12 ⊢
  have hα := w524889 hL2 hL12
  have he1 := w524889 hL2 hD1
  have hL11 := w524889 hL2 hL13
  have hg2: w (g*(D2 / 2)) ≤ w064955*M2 := by rw [map_mul]; exact mul_le_mul' hL33 hL11
  have hL18: w (h*(D1 / 2)) ≤ w064955*M2 := by
    rw [map_mul, mul_comm w064955]; exact mul_le_mul' hL31 he1
  have hL38: w (t*(a1*hL0)^2) ≤ w064955*M2 := by rwa [map_mul, map_pow]
  have hL35: w (t*(a2*w747348)^2) ≤ w064955*M2 := by rwa [map_mul, map_pow]
  have hmn: w (t*(a1*hL0)*(a2*w747348)) ≤ w064955*M2 := by
    rw [map_mul, map_mul]; exact w345195 hL8 hn2
  have hL36: w ((a1*a2)^2) ≤ w064955*M2 := by rwa [map_pow]
  have hL29: w ((t*w747348*hL0)^2) ≤ w064955*M2 := by rwa [map_pow]
  have key: w (2*(a1*a2*(t*w747348*hL0))*(t*(a1*hL0)^2) +
      2*(a1*a2*(t*w747348*hL0))*(t*(a2*w747348)^2) +
      2*(a1*a2)^2*(t*(a1*hL0)*(a2*w747348)) +
      2*(t*w747348*hL0)^2*(t*(a1*hL0)*(a2*w747348)) +
      2*(-(r1*a2^2))*(2*(a1^2+t*w747348^2)*(t*hL0^2)) +
      2*(-(r1*a2^2))*(2*r1*(t*hL0^2)) +
      2*(-(r2*a1^2))*(2*(a2^2+t*hL0^2)*(t*w747348^2)) +
      2*(-(r2*a1^2))*(2*r2*(t*w747348^2)) +
      2*(Z / 2)*(g*(D2 / 2))+2*(Z / 2)*(h*(D1 / 2))+2*(Z / 2)*(ε / 2) +
      2*(g*(D2 / 2))*(h*(D1 / 2))+2*(g*(D2 / 2))*(ε / 2) +
      2*(h*(D1 / 2))*(ε / 2)+(ε / 2)^2) ≤ w 2*(w064955*M2)^2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact w456038 hY hL38
    · rw [map_mul, map_mul]; exact w456038 hY hL35
    · rw [map_mul, map_mul]; exact w456038 hL36 hmn
    · rw [map_mul, map_mul]; exact w456038 hL29 hmn
    · rw [map_mul, map_mul]
      refine w824431 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 hL3) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 hL3) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm w064955]; exact mul_le_mul' hL1 hL4) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm w064955]; gcongr
    · rw [map_mul, map_mul]
      refine w824431 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm w064955]; exact mul_le_mul' hL1 hL4) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm w064955]; gcongr
    · rw [map_mul, map_mul]; exact w456038 hα hg2
    · rw [map_mul, map_mul]; exact w456038 hα hL18
    · rw [map_mul, map_mul]; exact w824431 h21 hα hε
    · rw [map_mul, map_mul]; exact w456038 hg2 hL18
    · rw [map_mul, map_mul]; exact w824431 h21 hg2 hε
    · rw [map_mul, map_mul]; exact w824431 h21 hL18 hε
    · rw [map_pow, sq]; exact w353047 h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring
theorem v044035: w546351 := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have hL2: (2: F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21: w 2 ≤ 1 := h2.le
  choose A B R hL5 hA hB hR using w248529 h2 hL2 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (w524889 hL2 (w651501 hδ h2 (hA g) (hB g) (hR g) (hL5 g))) 2
  · intro g h
    set M := max (w g) (w h)
    have hL17 := (hA g).trans (le_max_left (w g) (w h))
    have hL19 := (hB g).trans (le_max_left (w g) (w h))
    have w510753 := (hR g).trans (le_max_left (w g) (w h))
    have hL20 := (hA h).trans (le_max_right (w g) (w h))
    have w956954 := (hB h).trans (le_max_right (w g) (w h))
    have hL22 := (hR h).trans (le_max_right (w g) (w h))
    have hs: g+h = (A g+A h)^2+t*(B g+B h)^2 +
        2*(R g+R h + -(A g*A h+t*B g*B h)) := by
      linear_combination hL5 g+hL5 h
    have hL16: w (R g+R h + -(A g*A h+t*B g*B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w w510753 hL22) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact w084810 hL17 hL20)
        (by rw [map_mul, map_mul]; exact w345195 hL19 w956954)
    have hu := v584265 hδ h2 hL2 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (w246147 hL17 hL20))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (w972178 hL19 w956954))
      ((hR (g+h)).trans (Valuation.map_add w g h)) hL16 (hL5 (g+h)) hs
    have w573381 := w420974 hδ h2 hL2 hL17 hL19 w510753 hL20 w956954 hL22 (hL5 g) (hL5 h)
    have := Valuation.map_add_le w hu w573381
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, w773225, -, -, w924906, -, -, -, hL16⟩ := w563822 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs: g*h = (A g*A h+t*B g*B h)^2+t*(A g*B h+A h*B g)^2 +
        2*(R g*(A h^2+t*B h^2)+R h*(A g^2+t*B g^2) +
          (R g*R h+R g*R h) +
          -(A g*A h*(t*B g*B h)+A g*A h*(t*B g*B h))) := by
      linear_combination h*hL5 g+(A g^2+t*B g^2+2*R g)*hL5 h
    have hu := v584265 hδ h2 hL2 ht w773225 w924906 ((hR (g*h)).trans_eq (map_mul w g h)) hL16
      (hL5 (g*h)) hs
    have w573381 := w708584 hδ h2 hL2 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (hL5 g) (hL5 h)
    have := Valuation.map_add_le w hu w573381
    convert this using 2
    ring
end w624800
theorem w624800: w546351 := by
  exact Arithmetic.LevelSeven.w624800.v044035
end Arithmetic.LevelSeven
end
end

/- P.M62932 · DirectionalValuations.SmoothHypersurfacesEffectiveForm -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w042869
variable {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
  (w: Valuation F Γ) (δ q: F → F)
theorem w253926 {x y: F} {A: Γ} (e: x = y) (h: w y ≤ A): w x ≤ A := e ▸ h
theorem w534775 {x y: F} {A B: Γ} (hx: w x ≤ A) (hy: w y ≤ B): w (x*y) ≤ A*B := by
  rw [map_mul]; exact mul_le_mul' hx hy
theorem w498201 {x y: F} (h2: (2: F) ≠ 0) (hx: w x ≤ w 2) (hy: w y ≤ w 2) :
    w (x*y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy
theorem w972854 (hF: BoundMaxOfFnData w δ q) {h: F} (hh: h ≠ 0): w (q h / h^2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h
theorem w936615 (hmul: ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact w253926 w (by ring) ((Valuation.map_neg w _).trans_le this)
theorem w617146 (hF: BoundMaxOfFnData w δ q): w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2)^2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this
theorem w031934 (h2: (2: F) ≠ 0)
    (hmul: ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b))
    (hF: BoundMaxOfFnData w δ q) {g h g' : F} (hg: g ≠ 0) (hh: h ≠ 0) (hg' : g' ≠ 0) :
    w (natDegreeIdentity D δ q (g*g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
      w 2*max (size D w δ g h) (size D w δ g' h)^2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1: max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) ≤ S := le_max_left _ _
  have hL5: max (w (jjImpl D δ g' h)) (max (w (subringIdentity D g')) (w (subringIdentity D h))) ≤ S := le_max_right _ _
  have hL6: w (jjImpl D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (jjImpl D δ g' h) ≤ S := (le_max_left _ _).trans hL5
  have ha: w (subringIdentity D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (subringIdentity D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hL5
  have hb: w (subringIdentity D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g*g') - g*δ g' - g' * δ g) / (g*g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g*g') - g^2*q g' - g' ^ 2*q g -
      ((δ (g*g') - g*δ g' - g' * δ g) / 2)^2) / (g*g')^2 := ⟨_, rfl⟩
  have key: natDegreeIdentity D δ q (g*g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h =
      2*(jjImpl D δ g h*jjImpl D δ g' h)+ε*ε / 2*(subringIdentity D h*subringIdentity D h) +
      ε*((jjImpl D δ g h+jjImpl D δ g' h)*subringIdentity D h)+R*(subringIdentity D h*subringIdentity D h) +
      2*(q h / h^2*(subringIdentity D g*subringIdentity D g')) := by
    subst hε hR
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have hL3: w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1: w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact w534775 w le_rfl (w534775 w hL6 hJ')
  · exact w534775 w (w498201 w h2 hL3 hL3) (w534775 w hb hb)
  · exact w534775 w hL3 (w534775 w (w.map_add_le hL6 hJ') hb)
  · exact w534775 w hR1 (w534775 w hb hb)
  · simpa only [one_mul] using w534775 w le_rfl (w534775 w (w972854 w δ q hF hh) (w534775 w ha ha'))
theorem w714149 (h2: (2: F) ≠ 0)
    (hL0: ∀ a b, w (δ (a+b) - δ a - δ b) ≤ w 2*max (w a) (w b))
    (hmul: ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b))
    (hF: BoundMaxOfFnData w δ q) {h: F} (hh: h ≠ 0) :
    w (natDegreeIdentity D δ q (-1) h - subringIdentity D h^2) ≤ w 2*w (subringIdentity D h)^2 := by
  have hL8: δ 0 = 0 := by
    have := hL0 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have hL11: q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have hL1 := w936615 w δ hmul
  have hdm: w (δ (-1)) ≤ w 2 := by
    have := hL0 1 (-1)
    simp only [add_neg_cancel, hL8, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact w253926 w (by ring: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) hL1)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, hL8, hL11, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE: w ((δ (-1) / 2)^2+q (-1) - 1) ≤ w 2 :=
    w253926 w (by field_simp; ring: (δ (-1) / 2)^2+q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2)^2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2)^2) - δ 1*δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (w617146 w δ q hF))
        (w498201 w h2 hL1 hdm))
  have key: natDegreeIdentity D δ q (-1) h - subringIdentity D h^2 =
      ((δ (-1) / 2)^2+q (-1) - 1)*subringIdentity D h^2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl
theorem w499746 (hF: BoundMaxOfFnData w δ q) {h: F} (hh: h ≠ 0) :
    w (natDegreeIdentity D δ q h h - subringIdentity D h^2) ≤ w 2*w (subringIdentity D h)^2 := by
  have key: natDegreeIdentity D δ q h h - subringIdentity D h^2 = 2*(q h / h^2)*subringIdentity D h^2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (w972854 w δ q hF hh)) le_rfl
theorem w628837 (h2: (2: F) ≠ 0)
    (hL0: ∀ a b, w (δ (a+b) - δ a - δ b) ≤ w 2*max (w a) (w b))
    (hmul: ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b))
    (hF: BoundMaxOfFnData w δ q) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) (hL2: w h ≤ 1)
    (hH: w (1+h) = 1) :
    w ((1+h)^2*natDegreeIdentity D δ q g (1+h) - h^2*natDegreeIdentity D δ q g h -
      h*subringIdentity D g*(subringIdentity D h - subringIdentity D g)) ≤
      w 2*max (w (jjImpl D δ g (1+h))) (w (subringIdentity D g))*w (subringIdentity D g) := by
  have hL12: (1+h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have hL1 := w936615 w δ hmul
  have hmax: max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left hL2
  have he: w (δ (1+h) - δ 1 - δ h) ≤ w 2 := by
    have := hL0 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, hL9⟩ : ∃ e, e = δ (1+h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, hL10⟩ : ∃ A, A = q (1+h) - q 1 - q h - h - ((δ (1+h) - δ 1 - δ h) / 2)^2 :=
    ⟨_, rfl⟩
  obtain ⟨B, hL7⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2)^2 := ⟨_, rfl⟩
  have key: (1+h)^2*natDegreeIdentity D δ q g (1+h) - h^2*natDegreeIdentity D δ q g h -
      h*subringIdentity D g*(subringIdentity D h - subringIdentity D g) =
      -((1+h)*jjImpl D δ g (1+h)*(δ 1+e)*subringIdentity D g) +
        (A - B+2*h - δ 1*(δ 1+e) / 2)*subringIdentity D g^2 := by
    subst hL9 hL10 hL7
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde: w (δ 1+e) ≤ w 2 := w.map_add_le hL1 (hL9 ▸ he)
  have h2h: w (2*h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' hL2
  have hc: w (A - B+2*h - δ 1*(δ 1+e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (hL10 ▸ hA) (hL7 ▸ w617146 w δ q hF)) h2h)
      (w498201 w h2 hL1 hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1*max (w (jjImpl D δ g (1+h))) (w (subringIdentity D g))*w 2*w (subringIdentity D g) :=
          w534775 w (w534775 w (w534775 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B+2*h - δ 1*(δ 1+e) / 2)*(w (subringIdentity D g)*w (subringIdentity D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2*(max (w (jjImpl D δ g (1+h))) (w (subringIdentity D g))*w (subringIdentity D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm
end w042869
theorem w042869: v602443 := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have hL4: (2: F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have hL0: ∀ a b, w (δ (a+b) - δ a - δ b) ≤ w 2*max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul: ∀ a b, w (δ (a*b) - a*δ b - b*δ a) ≤ w 2*(w a*w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨w042869.w031934 D w δ q hL4 hmul hF hg hh hg',
    w042869.w714149 D w δ q hL4 hL0 hmul hF hh, w042869.w499746 D w δ q hF hh,
    fun hL2 hH => w042869.w628837 D w δ q hL4 hL0 hmul hF hg hh hL2 hH⟩
end Arithmetic.LevelSeven
end
end

/- P.M37825 · DirectionalValuations.MapAddLeMapSubLe -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w265259
def w825404 {F: Type} [Field F] (δ hL0: F → F) (g h: F): F :=
  (δ g*hL0 h - δ h*hL0 g) / (g*h) / 2
def w357546 {F: Type} [Field F] (δ q hL0: F → F) (g h: F): F :=
  w825404 δ hL0 g h^2+q g / g^2*(hL0 h / h)^2+q h / h^2*(hL0 g / g)^2 +
    hL0 g / g*(hL0 h / h)
lemma w326862 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = w357546 δ q D g h := rfl
lemma w638516 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = w825404 δ D g h := rfl
lemma v867707 {F: Type} [Field F] (δ q hL0: F → F) (x0 x1 z: F) (h2: (2: F) ≠ 0)
    (h0: x0 ≠ 0) (h1: x1 ≠ 0) (hz: z ≠ 0) (hs: x0+x1+z = 1)
    (hD: hL0 z = -(hL0 x0+hL0 x1)) (hL3: hL0 (-1) = 0) (hq: q (x0+x1+z + -1) = 0)
    (hδ: δ (x0+x1+z + -1) = 0) :
    x0^2*w357546 δ q hL0 x0 z+x1^2*w357546 δ q hL0 x1 z -
        x0*x1*(hL0 z / z)*((hL0 x0 / x0 - hL0 x1 / x1)+hL0 z / z) =
      -((hL0 z / z)^2*(q (x0+x1) - q x0 - q x1 - x0*x1 -
          ((δ (x0+x1) - δ x0 - δ x1) / 2)^2))
      - (hL0 z / z)^2*(q (x0+x1+z) - q (x0+x1) - q z - (x0+x1)*z -
          ((δ (x0+x1+z) - δ (x0+x1) - δ z) / 2)^2)
      - (hL0 z / z)^2*(q (x0+x1+z + -1) - q (x0+x1+z) - q (-1) -
          (x0+x1+z) * -1 - ((δ (x0+x1+z + -1) - δ (x0+x1+z) - δ (-1)) / 2)^2)
      - (w357546 δ q hL0 (-1) z - (hL0 z / z)^2)
      - 2*(x0*w825404 δ hL0 x0 z*(x1*w825404 δ hL0 x1 z)+x0*w825404 δ hL0 x0 z*(-1*w825404 δ hL0 (-1) z)
          + x1*w825404 δ hL0 x1 z*(-1*w825404 δ hL0 (-1) z)
          - (hL0 z / z)^2*((δ (x0+x1) - δ x0 - δ x1) / 2 *
              ((δ (x0+x1+z) - δ (x0+x1) - δ z) / 2)
            + (δ (x0+x1) - δ x0 - δ x1) / 2 *
              ((δ (x0+x1+z + -1) - δ (x0+x1+z) - δ (-1)) / 2)
            + (δ (x0+x1+z) - δ (x0+x1) - δ z) / 2 *
              ((δ (x0+x1+z + -1) - δ (x0+x1+z) - δ (-1)) / 2))
          + q z / z^2*hL0 x0*hL0 x1+(hL0 z / z)^2*(x0*x1+z*(x0+x1))
          + hL0 z / z*x1*hL0 x0) := by
  rw [hq, hδ]
  simp only [w357546, w825404, hD, hL3]
  obtain rfl: x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring
lemma w279000 {F: Type} [Field F] (δ hL0: F → F) (a b c: F) (h2: (2: F) ≠ 0)
    (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hD: hL0 c = -(hL0 a+hL0 b)) :
    b*w825404 δ hL0 b c+a*w825404 δ hL0 a c = hL0 c / c*((δ a+δ b+δ c) / 2) := by
  simp only [w825404]
  rw [hD]
  field_simp
  ring
lemma conv {F: Type} [Field F] (δ hL0: F → F) (U a c: F) (h2: (2: F) ≠ 0)
    (ha: a ≠ 0) (hc: c ≠ 0) (hL33: hL0 (-a) = -hL0 a) (hL5: hL0 (-c) = -hL0 c) :
    U*(-a*w825404 δ hL0 (-a) (-c)) = -(U*a*w825404 δ hL0 a c
      - (δ (-a)+δ a) / 2*(U*(hL0 c / c))+(δ (-c)+δ c) / 2 / c*(U*a*(hL0 a / a))) := by
  simp only [w825404, hL33, hL5]
  field_simp
  ring
lemma w351873 {F: Type} [Field F] (δ hL0: F → F) (U c: F) (h2: (2: F) ≠ 0)
    (hc: c ≠ 0) (hL3: hL0 (-1) = 0) (hL5: hL0 (-c) = -hL0 c) :
    U*(-1*w825404 δ hL0 (-1) (-c)) = δ (-1) / 2*(U*(hL0 c / c)) := by
  simp only [w825404, hL3, hL5]
  field_simp
  ring
section
variable {F: Type} [Field F] (w: Valuation F Γ)
lemma w178411 {X Y: F} {r: Γ} (hY: Y ≠ 0) (h: w X ≤ w Y*r): w (X / Y) ≤ r := by
  have hw: w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X*(w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y*r*(w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]
lemma w632640 {A B: F} {R: Γ} (hA: w A ≤ 1) (hB: w B ≤ R): w (A*B) ≤ R := by
  rw [map_mul]
  calc w A*w B ≤ 1*R := mul_le_mul' hA hB
    _ = R := one_mul R
lemma v042171 {P Q C: F} {R: Γ} (hP: w P ≤ R) (hQ: w Q ≤ R) (hC: w C ≤ 1) :
    w (P*Q*C) ≤ R^2 := by
  rw [map_mul, map_mul, sq]
  calc w P*w Q*w C ≤ R*R*1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R*R := mul_one _
lemma v760076 (U ω A1 A2 w800264 E2 hL2 w223984 w501625 e1 e2 w694113 w196408 d0 d1 x0 x1 z: F) (R: Γ)
    (hω: w (U*ω) ≤ R) (hy0: w (U*hL2) ≤ R) (hy1: w (U*w223984) ≤ R) (hL18: w (U*w501625) ≤ R)
    (hL16: w (U*d0) ≤ R) (hL22: w (U*d1) ≤ R) (he1: w e1 ≤ 1) (hL14: w e2 ≤ 1)
    (hL11: w w694113 ≤ 1) (hQ: w w196408 ≤ 1) (hx0: w x0 ≤ 1) (hx1: w x1 ≤ 1) (hz: w z ≤ 1)
    (hA1: w A1 ≤ w 2) (hA2: w A2 ≤ w 2) (hL28: w w800264 ≤ w 2) (hE: w E2 ≤ w 2*w ω^2) :
    w (U^2*(-(ω^2*A1) - ω^2*A2 - ω^2*w800264 - E2 -
      2*(hL2*w223984+hL2*w501625+w223984*w501625 - ω^2*(e1*e2+e1*w694113+e2*w694113)+w196408*d0*d1 +
        ω^2*(x0*x1+z*(x0+x1))+ω*x1*d0))) ≤ w 2*R^2 := by
  have key: U^2*(-(ω^2*A1) - ω^2*A2 - ω^2*w800264 - E2 -
      2*(hL2*w223984+hL2*w501625+w223984*w501625 - ω^2*(e1*e2+e1*w694113+e2*w694113)+w196408*d0*d1 +
        ω^2*(x0*x1+z*(x0+x1))+ω*x1*d0)) =
      -((U*ω)^2*A1) - (U*ω)^2*A2 - (U*ω)^2*w800264 - U^2*E2 -
      2*((U*hL2)*(U*w223984)*1+(U*hL2)*(U*w501625)*1+(U*w223984)*(U*w501625)*1
        - (U*ω)*(U*ω)*(e1*e2+e1*w694113+e2*w694113)+(U*d0)*(U*d1)*w196408
        + (U*ω)*(U*ω)*(x0*x1+z*(x0+x1))+(U*ω)*(U*d0)*x1) := by ring
  rw [key]
  have hA: ∀ A: F, w A ≤ w 2 → w ((U*ω)^2*A) ≤ w 2*R^2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U*ω)^2*w A ≤ R^2*w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2*R^2 := mul_comm _ _
  have hL32: w (U^2*E2) ≤ w 2*R^2 := by
    rw [map_mul, map_pow]
    calc w U^2*w E2 ≤ w U^2*(w 2*w ω^2) := mul_le_mul_right hE _
      _ = w 2*w (U*ω)^2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2*R^2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1: w (1: F) ≤ 1 := by rw [map_one]
  have hee: w (e1*e2+e1*w694113+e2*w694113) ≤ 1 :=
    w.map_add_le (w.map_add_le (w632640 w he1 hL14) (w632640 w he1 hL11)) (w632640 w hL14 hL11)
  have hxx: w (x0*x1+z*(x0+x1)) ≤ 1 :=
    w.map_add_le (w632640 w hx0 hx1) (w632640 w hz (w.map_add_le hx0 hx1))
  have hS: w ((U*hL2)*(U*w223984)*1+(U*hL2)*(U*w501625)*1+(U*w223984)*(U*w501625)*1
        - (U*ω)*(U*ω)*(e1*e2+e1*w694113+e2*w694113)+(U*d0)*(U*d1)*w196408
        + (U*ω)*(U*ω)*(x0*x1+z*(x0+x1))+(U*ω)*(U*d0)*x1) ≤ R^2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (v042171 w hy0 hy1 h1) (v042171 w hy0 hL18 h1)) (v042171 w hy1 hL18 h1)) (v042171 w hω hω hee))
      (v042171 w hL16 hL22 hQ)) (v042171 w hω hω hxx)) (v042171 w hω hL16 hx1)
  have hL21: w (2*((U*hL2)*(U*w223984)*1+(U*hL2)*(U*w501625)*1+(U*w223984)*(U*w501625)*1
        - (U*ω)*(U*ω)*(e1*e2+e1*w694113+e2*w694113)+(U*d0)*(U*d1)*w196408
        + (U*ω)*(U*ω)*(x0*x1+z*(x0+x1))+(U*ω)*(U*d0)*x1)) ≤
      w 2*R^2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA w800264 hL28)) hL32) hL21
end
end w265259
theorem w265259: w052174 := by
  intro hL K F _ _ _ _ _ D u hs w δ q w503105 hA hF hmax
  have hL2: ∀ h: F, h ≠ 0 → w (natDegreeIdentity D δ q (-1) h - subringIdentity D h^2) ≤ w 2*w (subringIdentity D h)^2 :=
    fun h hh => (hL K F D u hs w δ q w503105 hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2: (2: F) ≠ 0 := two_ne_zero
  have hU: u 3 ≠ 0 := hs.ne 3
  have hle: ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have hL13: ∀ g h: F, w (δ (g+h) - δ g - δ h) ≤ w 2*max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have hL6: ∀ g h: F, w (δ (g*h) - g*δ h - h*δ g) ≤ w 2*(w g*w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have hL15: δ 0 = 0 := by
    have h := hL6 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1: w (δ 1) ≤ w 2 := by
    have h := hL6 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have hL8: w (δ (-1)) ≤ w 2 := by
    have h := hL13 1 (-1)
    rw [add_neg_cancel, hL15, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have hL25: q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ: ∀ g, w (δ (-g)+δ g) ≤ w 2*w g := fun g => by
    have h := hL6 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e: δ (-g)+δ g = (δ (-g) - -1*δ g - g*δ (-1))+g*δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g*w (δ (-1)) ≤ w g*w 2 := mul_le_mul_right hL8 _
      _ = w 2*w g := mul_comm _ _
  have hL7: ∀ g h: F, w g ≤ 1 → w h ≤ 1 → w (δ (g+h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2*max (w g) (w h) := hL13 g h
      _ ≤ w 2*1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he: ∀ g h: F, w g ≤ 1 → w h ≤ 1 → w ((δ (g+h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => w265259.w178411 w h2 (by rw [mul_one]; exact hL7 g h hg hh)
  have hFa: ∀ g h: F, w g ≤ 1 → w h ≤ 1 →
      w (q (g+h) - q g - q h - g*h - ((δ (g+h) - δ g - δ h) / 2)^2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2*max (w g) (w h)^2 := hF.add g h
      _ ≤ w 2*1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have hL3: D (-1: F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hL1: ∀ g: F, D (-g) = -D g := fun g => map_neg D g
  have hL26: prodMemF D δ q u = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [prodMemF, neg_div]
  have s2: (swap (0: Fin 4) 1) 2 = 2 := by decide
  have hL31: (swap (0: Fin 4) 1) 3 = 3 := by decide
  have hL23: prodMemF D δ q (u ∘ swap 0 1) = natDegreeIdentity D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [prodMemF, Function.comp_apply, swap_apply_right, s2, hL31, neg_div]
  have hL30: u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [hL26, hL23, show gam D u = subringIdentity D (u 0 / u 1)+subringIdentity D (u 2 / u 3) from rfl, hL30]
  have hu0: u 0 = u 3*(u 0 / u 3) := by field_simp
  have hu1: u 1 = u 3*(u 1 / u 3) := by field_simp
  have hu2: u 2 = u 3*(u 2 / u 3) := by field_simp
  have hwa: w (u 0 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 0)
  have hwb: w (u 1 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 1)
  have hwc: w (u 2 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 2)
  have ha: u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb: u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc: u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc: a+b+c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3*(a+b+c+1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have hL10: D c = -(D a+D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, hL3] at h
    linear_combination h
  have hwn: ∀ g: F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1: w (-1: F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have hL29: w (u 3*a*w265259.w825404 δ D a c) ≤ max (max (w (u 3*b)*size D w δ b c)
      (w (u 3*a)*size D w δ a c)) (w (u 3*subringIdentity D c)) := by
    calc w (u 3*a*w265259.w825404 δ D a c) = w (u 3*a)*w (jjImpl D δ a c) := map_mul _ _ _
      _ ≤ w (u 3*a)*size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb: w (u 3*b*w265259.w825404 δ D b c) ≤ max (max (w (u 3*b)*size D w δ b c)
      (w (u 3*a)*size D w δ a c)) (w (u 3*subringIdentity D c)) := by
    calc w (u 3*b*w265259.w825404 δ D b c) = w (u 3*b)*w (jjImpl D δ b c) := map_mul _ _ _
      _ ≤ w (u 3*b)*size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hL9: w (u 3*a*(D a / a)) ≤ max (max (w (u 3*b)*size D w δ b c)
      (w (u 3*a)*size D w δ a c)) (w (u 3*subringIdentity D c)) := by
    calc w (u 3*a*(D a / a)) = w (u 3*a)*w (subringIdentity D a) := map_mul _ _ _
      _ ≤ w (u 3*a)*size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hL19: w (u 3*b*(D b / b)) ≤ max (max (w (u 3*b)*size D w δ b c)
      (w (u 3*a)*size D w δ a c)) (w (u 3*subringIdentity D c)) := by
    calc w (u 3*b*(D b / b)) = w (u 3*b)*w (subringIdentity D b) := map_mul _ _ _
      _ ≤ w (u 3*b)*size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hL4: w (u 3*(D c / c)) ≤ max (max (w (u 3*b)*size D w δ b c)
      (w (u 3*a)*size D w δ a c)) (w (u 3*subringIdentity D c)) := le_max_right _ _
  have hL20: ∀ g, w g ≤ 1 → w ((δ (-g)+δ g) / 2) ≤ 1 := fun g hg =>
    w265259.w178411 w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have hL17: ∀ g, g ≠ 0 → w ((δ (-g)+δ g) / 2 / g) ≤ 1 := fun g hg =>
    w265259.w178411 w hg (by rw [mul_one]; exact w265259.w178411 w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have w456038: u 3*b*jjImpl D δ b c+u 3*a*jjImpl D δ a c =
        u 3*subringIdentity D c*((δ a+δ b+δ c) / 2) := by
      rw [w265259.w638516, w265259.w638516, mul_assoc, mul_assoc, ← mul_add,
        w265259.w279000 δ D a b c h2 ha hb hc hL10]
      simp only [subringIdentity]; ring
    have e: δ a+δ b+δ c = -(δ (a+b) - δ a - δ b) - (δ (a+b+c) - δ (a+b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS: w ((δ a+δ b+δ c) / 2) ≤ 1 := by
      refine w265259.w178411 w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (hL7 _ _ (w.map_add_le hwa hwb) hwc)) hL8
      rw [Valuation.map_neg]; exact hL7 _ _ hwa hwb
    rw [w456038, map_mul]
    calc w (u 3*subringIdentity D c)*w ((δ a+δ b+δ c) / 2) ≤ w (u 3*subringIdentity D c)*1 :=
        mul_le_mul_right hS _
      _ = w (u 3*subringIdentity D c) := mul_one _
  ·
    have hL27: subringIdentity D (a / b) = D a / a - D b / b := by
      simp only [subringIdentity]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have hL24: (u 3*b)^2*natDegreeIdentity D δ q (-b) (-c)+(u 3*a)^2*natDegreeIdentity D δ q (-a) (-c) -
        u 3*a*(u 3*b)*subringIdentity D c*(subringIdentity D (a / b)+subringIdentity D c) =
        u 3^2*((-a)^2*w265259.w357546 δ q D (-a) (-c) +
          (-b)^2*w265259.w357546 δ q D (-b) (-c) -
          -a * -b*(D (-c) / -c)*((D (-a) / -a - D (-b) / -b)+D (-c) / -c)) := by
      rw [w265259.w326862, w265259.w326862, hL27]; simp only [subringIdentity, hL1, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have hL12: -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [hL24, w265259.v867707 δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [hL1, hL1, hL1, hL10]; ring) hL3 (by rw [hL12, hL25])
      (by rw [hL12, hL15])]
    have hωc: D (-c) / -c = D c / c := by rw [hL1, neg_div_neg_eq]
    refine w265259.v760076 w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact hL4) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [w265259.conv δ D (u 3) a c h2 ha hc (hL1 a) (hL1 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hL29 (w265259.w632640 w (hL20 a hwa) hL4))
        (w265259.w632640 w (hL17 c hc) hL9)
    · rw [w265259.conv δ D (u 3) b c h2 hb hc (hL1 b) (hL1 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (w265259.w632640 w (hL20 b hwb) hL4))
        (w265259.w632640 w (hL17 c hc) hL19)
    · rw [w265259.w351873 δ D (u 3) c h2 hc hL3 (hL1 c)]
      exact w265259.w632640 w (w265259.w178411 w h2 (by rw [mul_one]; exact hL8)) hL4
    · have e: u 3*D (-a) = -(u 3*a*(D a / a)) := by rw [hL1]; field_simp
      rw [e, Valuation.map_neg]; exact hL9
    · have e: u 3*D (-b) = -(u 3*b*(D b / b)) := by rw [hL1]; field_simp
      rw [e, Valuation.map_neg]; exact hL19
    · exact w265259.w178411 w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))
end Arithmetic.LevelSeven
end
end

/- P.M27361 · DirectionalValuations.CenterInvariant -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical
namespace w674163
theorem w459166 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (h: a ≤ b): logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [logLeNatAbs, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le
theorem w513800 {a b: Γ} (ha: a ≠ 0) (hb: b ≠ 0) (ha' : primrecSucc a = 0) (hb' : primrecSucc b = 0)
    (h: logLeNatAbs a ≤ logLeNatAbs b): a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [logLeNatAbs, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [primrecSucc, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [primrecSucc, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩
section Dir
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
  (S: DualNumberInProof 2 K F D) (d: S.Dir)
theorem w187004 {x y: F} (h: S.w d x ≤ S.w d y): S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  by_cases hx: x = 0
  · simp [hx]
  have hy: y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := w459166 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact w513800 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h1
theorem w364385 {x c a b: F} {n: ℕ}
    (h: S.w d x ≤ S.w d c*max (S.w d a) (S.w d b)^n) :
    S.finsuppStrictBound x ≤ S.finsuppStrictBound c*max (S.finsuppStrictBound a) (S.finsuppStrictBound b)^n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e: S.w d c*S.w d b^n = S.w d (c*b^n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := w187004 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e: S.w d c*S.w d a^n = S.w d (c*a^n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := w187004 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))
theorem w736199 {δ q: F → F} (h: BoundMaxOfFnData (S.w d) δ q): BoundMaxOfFnData S.finsuppStrictBound δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact w187004 S d h1
  add g g' := w364385 S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e: S.w d 2*(S.w d g*S.w d g')^2 = S.w d (2*(g*g')^2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := w187004 S d h1
    rwa [map_mul, map_pow, map_mul] at h2
end Dir
end w674163
namespace w674163
section Core
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D: Derivation K F F)
  (v: Valuation F Γ) (δ0 hL0 q0 hL1: F → F) (φ: F)
omit [CharZero F] in
theorem v847862: v (2: F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)
theorem v143928: 0 < v (2: F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)
def r (g: F): F := (hL0 g - δ0 g - φ*D g) / 2
def w456816 (g: F): F := hL1 g - q0 g - r D δ0 hL0 φ g^2
theorem w189959 (g: F): hL0 g = δ0 g+φ*D g+2*r D δ0 hL0 φ g := by
  unfold r; ring
variable {D v δ0 hL0 q0 hL1 φ}
variable (hc: ∀ g, v (hL0 g - δ0 g - φ*D g) ≤ v 2*v g) (hL2: BoundMaxOfFnData v δ0 q0)
  (f1: BoundMaxOfFnData v hL0 hL1) (a0: IsHomogeneousSubalgebraCondition 2 v δ0)
include hc
theorem v250108 (g: F): v (r D δ0 hL0 φ g) ≤ v g := by
  have e: hL0 g - δ0 g - φ*D g = 2*r D δ0 hL0 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (v143928 v)).mp h
include hL2 f1
theorem w437745 (x: F): v (w456816 D δ0 hL0 q0 hL1 φ x) ≤ v x^2 := by
  unfold w456816
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (hL2.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (v250108 hc x) 2
include a0
theorem w679687 (x y: F) :
    v (w456816 D δ0 hL0 q0 hL1 φ (x+y) - w456816 D δ0 hL0 q0 hL1 φ x - w456816 D δ0 hL0 q0 hL1 φ y) ≤
      v 2*max (v x) (v y)^2 := by
  have hA1 := f1.add x y
  have hL15 := hL2.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e: w456816 D δ0 hL0 q0 hL1 φ (x+y) - w456816 D δ0 hL0 q0 hL1 φ x - w456816 D δ0 hL0 q0 hL1 φ y =
      (hL1 (x+y) - hL1 x - hL1 y - x*y - ((hL0 (x+y) - hL0 x - hL0 y) / 2)^2) -
      (q0 (x+y) - q0 x - q0 y - x*y - ((δ0 (x+y) - δ0 x - δ0 y) / 2)^2) +
      (δ0 (x+y) - δ0 x - δ0 y) *
        (r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y) -
      2*(r D δ0 hL0 φ x*r D δ0 hL0 φ y) -
      2*((r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y)*r D δ0 hL0 φ x) -
      2*((r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y)*r D δ0 hL0 φ y) := by
    rw [w189959 D δ0 hL0 φ (x+y), w189959 D δ0 hL0 φ x, w189959 D δ0 hL0 φ y, map_add D x y]
    unfold w456816; ring
  rw [e]
  have hx: v x ≤ max (v x) (v y) := le_max_left _ _
  have hy: v y ≤ max (v x) (v y) := le_max_right _ _
  have hL4 := (v250108 hc x).trans hx
  have hL3 := (v250108 hc y).trans hy
  have hRs := (v250108 hc (x+y)).trans (v.map_add x y)
  have hX: v (r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs hL4) hL3
  have sq' : max (v x) (v y)^2 = max (v x) (v y)*max (v x) (v y) := sq _
  have h3: v ((δ0 (x+y) - δ0 x - δ0 y) *
      (r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y)) ≤ v 2*max (v x) (v y)^2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4: v (2*(r D δ0 hL0 φ x*r D δ0 hL0 φ y)) ≤ v 2*max (v x) (v y)^2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hL4 hL3)
  have h5: v (2*((r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y)*r D δ0 hL0 φ x)) ≤
      v 2*max (v x) (v y)^2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX hL4)
  have hL17: v (2*((r D δ0 hL0 φ (x+y) - r D δ0 hL0 φ x - r D δ0 hL0 φ y)*r D δ0 hL0 φ y)) ≤
      v 2*max (v x) (v y)^2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX hL3)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hL15) h3) h4) h5) hL17
theorem w668482 (x y: F) :
    v (w456816 D δ0 hL0 q0 hL1 φ (x*y) - x^2*w456816 D δ0 hL0 q0 hL1 φ y -
      y^2*w456816 D δ0 hL0 q0 hL1 φ x) ≤ v 2*(v x*v y)^2 := by
  have hA1 := f1.mul x y
  have hL15 := hL2.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e: w456816 D δ0 hL0 q0 hL1 φ (x*y) - x^2*w456816 D δ0 hL0 q0 hL1 φ y -
      y^2*w456816 D δ0 hL0 q0 hL1 φ x =
      (hL1 (x*y) - x^2*hL1 y - y^2*hL1 x - ((hL0 (x*y) - x*hL0 y - y*hL0 x) / 2)^2) -
      (q0 (x*y) - x^2*q0 y - y^2*q0 x - ((δ0 (x*y) - x*δ0 y - y*δ0 x) / 2)^2) +
      (δ0 (x*y) - x*δ0 y - y*δ0 x) *
        (r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) -
      2*((x*y)*(r D δ0 hL0 φ x*r D δ0 hL0 φ y)) -
      2*((r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) *
        (x*r D δ0 hL0 φ y)) -
      2*((r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) *
        (y*r D δ0 hL0 φ x)) := by
    rw [w189959 D δ0 hL0 φ (x*y), w189959 D δ0 hL0 φ x, w189959 D δ0 hL0 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold w456816; ring
  rw [e]
  have hL4 := v250108 hc x
  have hL3 := v250108 hc y
  have hxy: v (x*r D δ0 hL0 φ y) ≤ v x*v y := by rw [map_mul]; exact mul_le_mul' le_rfl hL3
  have hyx: v (y*r D δ0 hL0 φ x) ≤ v x*v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl hL4
  have hRs: v (r D δ0 hL0 φ (x*y)) ≤ v x*v y := (v250108 hc (x*y)).trans (map_mul v x y).le
  have hY: v (r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) ≤ v x*v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x*v y)^2 = (v x*v y)*(v x*v y) := sq _
  have h3: v ((δ0 (x*y) - x*δ0 y - y*δ0 x) *
      (r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x)) ≤
        v 2*(v x*v y)^2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4: v (2*((x*y)*(r D δ0 hL0 φ x*r D δ0 hL0 φ y))) ≤ v 2*(v x*v y)^2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hL4 hL3))
  have h5: v (2*((r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) *
      (x*r D δ0 hL0 φ y))) ≤ v 2*(v x*v y)^2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have hL17: v (2*((r D δ0 hL0 φ (x*y) - x*r D δ0 hL0 φ y - y*r D δ0 hL0 φ x) *
      (y*r D δ0 hL0 φ x))) ≤ v 2*(v x*v y)^2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hL15) h3) h4) h5) hL17
end Core
end w674163
namespace w674163
section Key
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
  {v: Valuation F Γ}
omit [Algebra K F] in
theorem w534775 {x y x' y' : F} (hx: v x ≤ v x') (hy: v y ≤ v y'): v (x*y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy
omit [Algebra K F] in
theorem w289024 {x y: F} (n: ℕ) (h: v x ≤ v y): v (x^n) ≤ v (y^n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n
omit [Algebra K F] in
theorem w957357 (x: F): v (2*x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)
omit [Algebra K F] in
theorem w375114 (c: Γ) {P Q: F} (hP: v P ≤ c) (hQ: v Q ≤ c): v (2*(P*Q)) ≤ v 2*c^2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)
variable (T: F → F)
  (hL11: ∀ x y, v (T (x+y) - T x - T y) ≤ v 2*max (v x) (v y)^2)
  (hmul: ∀ x y, v (T (x*y) - x^2*T y - y^2*T x) ≤ v 2*(v x*v y)^2)
  (hle: ∀ x, v (T x) ≤ v x^2) {t: F} (ht: MaxCondition_4 v t)
  (hB: ∀ g, v (D g*t) ≤ v g*v (D t))
include hL11 hmul hle ht hB
theorem v233583 (g: F): v (D t^2*T g - D g^2*T t) ≤ v (2*g^2*D t^2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, w878028⟩ : ∃ e, e = g - a^2 - t*b^2 := ⟨_, rfl⟩
  have hg: g = a^2+t*b^2+e := by rw [w878028]; ring
  rw [← w878028] at he
  have h2: v (2: F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have hL14: v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS: v (a^2+t*b^2) ≤ v g := by
    rw [show a^2+t*b^2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl hL14)
  have w573381 := ht.2.1 a b
  rw [w573381] at hS
  have ha: v a^2 ≤ v g := (le_max_left _ _).trans hS
  have hL10: v t*v b^2 ≤ v g := (le_max_right _ _).trans hS
  have hL13: v (a^2) ≤ v g := by rw [map_pow]; exact ha
  have hL5: v (t*b^2) ≤ v g := by rw [map_mul, map_pow]; exact hL10
  have hS2: v (a^2+t*b^2) ≤ v g := by rw [w573381]; exact max_le ha hL10
  have hL30: v (T e) ≤ v 2*v g^2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he hL14
  have E2 := (hL11 (a^2+t*b^2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 hL14) 2))
  have w209888 := (hL11 (a^2) (t*b^2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hL13 hL5) 2))
  have hL29: v (2*(a^2*T a)) ≤ v 2*v g^2 :=
    w375114 _ hL13 ((hle a).trans ha)
  have hL18 := hmul a a
  rw [← sq a, ← sq (v a)] at hL18
  have hL27 := hL18.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6: v (2*((t*b^2)*(t*T b))) ≤ v 2*v g^2 := by
    refine w375114 _ hL5 ((w534775 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans hL5)
  have E7: v (t^2*(T (b^2) - b^2*T b - b^2*T b)) ≤ v 2*v g^2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t^2*v (T (b^2) - b^2*T b - b^2*T b)
        ≤ v t^2*(v 2*(v b^2)^2) := mul_le_mul' le_rfl h7
      _ = v 2*(v t*v b^2)^2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2*v g^2 := mul_le_mul' le_rfl (pow_le_pow_left' hL10 2)
  have E8 := hmul t (b^2)
  rw [map_pow] at E8
  have hL25 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL10 2))
  have hA: v (T g - (b^2)^2*T t) ≤ v (2*g^2) := by
    rw [map_mul, map_pow]
    have eq: T g - (b^2)^2*T t =
        T e+(T (a^2+t*b^2+e) - T (a^2+t*b^2) - T e) +
        (T (a^2+t*b^2) - T (a^2) - T (t*b^2))+2*(a^2*T a) +
        (T (a^2) - a^2*T a - a^2*T a)+2*((t*b^2)*(t*T b)) +
        t^2*(T (b^2) - b^2*T b - b^2*T b) +
        (T (t*b^2) - t^2*T (b^2) - (b^2)^2*T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le hL30 E2) w209888) hL29) hL27) E6) E7) hL25
  obtain ⟨Z, w634240⟩ : ∃ Z, Z = 2*a*D a+2*t*b*D b+D e := ⟨_, rfl⟩
  have hL24: D g = b^2*D t+Z := by
    rw [w634240, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have hL16: ∀ x, v (D x*t) ≤ v (x*D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have hL22: v (t*Z) ≤ v (2*(g*D t)) := by
    rw [show t*Z = 2*(a*(D a*t))+2*((t*b)*(D b*t))+D e*t by
      rw [w634240]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (w534775 le_rfl (w534775 le_rfl (hL16 a))).trans ?_
      rw [show a*(a*D t) = a^2*D t by ring]
      exact w534775 le_rfl (w534775 hL13 le_rfl)
    · refine (w534775 le_rfl (w534775 le_rfl (hL16 b))).trans ?_
      rw [show t*b*(b*D t) = (t*b^2)*D t by ring]
      exact w534775 le_rfl (w534775 hL5 le_rfl)
    · refine (hL16 e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have hL21: v (T t) ≤ v (t^2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [hL24]
  rw [show D t^2*T g - (b^2*D t+Z)^2*T t =
      D t^2*(T g - (b^2)^2*T t) - T t*(2*(b^2*D t*Z)) - T t*Z^2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (w534775 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (w534775 hL21 le_rfl).trans ?_
    rw [show t^2*(2*(b^2*D t*Z)) = (t*b^2)*(t*Z)*(2*D t) by ring]
    refine (w534775 (w534775 hL5 hL22) le_rfl).trans ?_
    rw [show g*(2*(g*D t))*(2*D t) = 2*(2*(g^2*D t^2)) by ring]
    refine (w957357 _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (w534775 hL21 le_rfl).trans ?_
    rw [show t^2*Z^2 = (t*Z)^2 by ring]
    refine (w289024 2 hL22).trans ?_
    rw [show (2*(g*D t))^2 = 2*(2*(g^2*D t^2)) by ring]
    refine (w957357 _).trans (le_of_eq ?_)
    congr 1; ring
end Key
end w674163
namespace w674163
section w042895
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D: Derivation K F F}
  {v: Valuation F Γ} {δ0 hL0 q0 hL1: F → F} {φ: F}
  (hc: ∀ g, v (hL0 g - δ0 g - φ*D g) ≤ v 2*v g) (hL2: BoundMaxOfFnData v δ0 q0)
  (f1: BoundMaxOfFnData v hL0 hL1) (a0: IsHomogeneousSubalgebraCondition 2 v δ0) {t: F} (ht: MaxCondition_4 v t)
  (hB: ∀ g, v (D g*t) ≤ v g*v (D t)) (hL6: D t ≠ 0)
include hc hL2 f1 a0 ht hB hL6
theorem w474098 {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    v (natDegreeIdentity D hL0 hL1 g h - natDegreeIdentity D δ0 q0 g h) ≤ v 2*size D v δ0 g h^2 := by
  have hL20 := v233583 (w456816 D δ0 hL0 q0 hL1 φ) (w679687 hc hL2 f1 a0) (w668482 hc hL2 f1 a0)
    (w437745 hc hL2 f1) ht hB
  have hL8: ∀ z, hL1 z = q0 z+w456816 D δ0 hL0 q0 hL1 φ z+r D δ0 hL0 φ z^2 := fun z => by
    unfold w456816; ring
  have hL12: ∀ z, hL0 z = δ0 z+φ*D z+2*r D δ0 hL0 φ z := w189959 D δ0 hL0 φ
  have hL19 := w437745 hc hL2 f1
  have hR := v250108 hc
  generalize w456816 D δ0 hL0 q0 hL1 φ = T at hL20 hL8 hL19
  generalize r D δ0 hL0 φ = R at hL8 hL12 hR
  have hκ: ∀ z, v (T z - D z^2*(T t / D t^2)) ≤ v (2*z^2) := by
    intro z
    have hpos: 0 < v (D t^2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hL6))
    have e: D t^2*(T z - D z^2*(T t / D t^2)) = D t^2*T z - D z^2*T t := by
      field_simp
    have k := hL20 z
    rw [← e, show 2*z^2*D t^2 = D t^2*(2*z^2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj: v (jjImpl D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have hL7: v (subringIdentity D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have hL9: v (subringIdentity D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ: ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq: natDegreeIdentity D hL0 hL1 g h - natDegreeIdentity D δ0 q0 g h =
      2*(jjImpl D δ0 g h*(R g / g*subringIdentity D h - R h / h*subringIdentity D g)) +
      2*((R g / g)^2*subringIdentity D h^2+(R h / h)^2*subringIdentity D g^2 -
        (R g / g*(R h / h))*(subringIdentity D g*subringIdentity D h)) +
      2*((T t / D t^2*subringIdentity D h^2)*subringIdentity D g^2) +
      (T g - D g^2*(T t / D t^2)) / g^2*subringIdentity D h^2 +
      (T h - D h^2*(T t / D t^2)) / h^2*subringIdentity D g^2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity]
    rw [hL12 g, hL12 h, hL8 g, hL8 h]
    ring
  rw [eq]
  have hL: v (R g / g*subringIdentity D h - R h / h*subringIdentity D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans hL9)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans hL7)
  have T1 := w375114 _ hj hL
  have hL23: v (2*((R g / g)^2*subringIdentity D h^2+(R h / h)^2*subringIdentity D g^2 -
      (R g / g*(R h / h))*(subringIdentity D g*subringIdentity D h))) ≤ v 2*size D v δ0 g h^2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' hL9 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' hL7 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' hL7 hL9
  have hC: v (T t / D t^2*subringIdentity D h^2) ≤ 1 := by
    rw [subringIdentity, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 hL6) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t*D h^2) ≤ v (t^2*D h^2) :=
          w534775 ((hL19 t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h*t)^2) := by rw [show t^2*D h^2 = (D h*t)^2 by ring]
      _ ≤ v ((h*D t)^2) := w289024 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t^2*h^2) := by rw [show (h*D t)^2 = D t^2*h^2 by ring]
  have hL28: v (2*((T t / D t^2*subringIdentity D h^2)*subringIdentity D g^2)) ≤ v 2*size D v δ0 g h^2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' hL7 2
  have hk: ∀ z, z ≠ 0 → v ((T z - D z^2*(T t / D t^2)) / z^2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z^2))
  have hL26: v ((T g - D g^2*(T t / D t^2)) / g^2*subringIdentity D h^2) ≤
      v 2*size D v δ0 g h^2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' hL9 2)
  have T5: v ((T h - D h^2*(T t / D t^2)) / h^2*subringIdentity D g^2) ≤
      v 2*size D v δ0 g h^2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' hL7 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 hL23) hL28) hL26) T5
end w042895
end w674163
theorem w674163: w648018 := by
  intro K F _ _ _ _ _ D u hu S q0 q hb w029106 hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hL6: D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2: D (u i / u j)*t = 0 := (S.finsuppStrictBound).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact Arithmetic.LevelSeven.w674163.w474098 hφ w029106 (Arithmetic.LevelSeven.w674163.w736199 S d (hf d)) S.subgroupEquivIdentity
    ht.1 ht.2 hL6 hg hh
end Arithmetic.LevelSeven
end
end
